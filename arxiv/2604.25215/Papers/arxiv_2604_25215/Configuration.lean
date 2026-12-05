module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Sheng, "A density-functional
   perspective on force fields", arXiv:2604.25215 (v3), https://arxiv.org/abs/2604.25215.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Nuclear Configuration Space, Coulomb Potential Map, and Born–Oppenheimer Pullback

Formalizes Sections 2–4 (nuclear configuration space, force field definition, point-nuclear
Coulomb potential map $\Phi : \mathcal{R} \to \mathcal{V}$, injectivity modulo permutation of
identical nuclei, nuclear–nuclear repulsion $V_{\mathrm{nn}}$, and the Born–Oppenheimer pullback
$E_{\mathrm{BO}} = \Phi^* E + V_{\mathrm{nn}}$) of `arXiv:2604.25215v3`.

## Main declarations

* `NuclearConfig`, `IsCollisionFree`: nuclear configuration space $(\mathbb{R}^3)^M$ and
  collision-free open domain.
* `ForceField`, `nuclearForce`, `nuclearHessian`, `nuclearHessian_symm`: scalar force field
  on nuclear configuration space and its first- and second-order nuclear derivatives.
* `coulombPotential`, `nuclearPotentialMap`, `coulombPotential_injective_up_to_perm`:
  point-nuclear Coulomb potential $v_R(\mathbf{r})$ and its uniqueness up to charge-preserving
  nuclear permutation on collision-free configurations.
* `nuclearRepulsion`, `bornOppenheimerEnergy`, `bornOppenheimerEnergy_eq_pullback_add`:
  nuclear–nuclear repulsion $V_{\mathrm{nn}}(R)$ and Born–Oppenheimer energy surface
  $E_{\mathrm{BO}}(R) = E[v_R] + V_{\mathrm{nn}}(R)$.
* `hasFDerivAt_coulombPotential_point`, `partial_coulombPotential_eq`,
  `hasFDerivAt_nuclearRepulsion`, `partial_nuclearRepulsion_eq`: Fréchet and coordinate
  derivatives of $v_R(\mathbf{r})$ and $V_{\mathrm{nn}}(R)$ away from singularities.

## Source correspondence

Corresponds to `main.tex` (v3):
* Section 2: Definition 1 (`main.tex:128-134`), Eq. `(3)` (`eq:force_hessian_def`), Eq. `(4)`.
* Section 3: Eq. `(5)` (`eq:vR`), Eq. `(6)` (`eq:Phi_map`), and injectivity modulo permutation
  of identical nuclei (`main.tex:174-179`).
* Section 4: Eqs. `(13)`–`(15)` (`eq:EBO_pullback`, `eq:Vnn`, `eq:pullback`).
-/

public section

namespace Papers.arxiv_2604_25215

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-- Position vector in three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Position3 := EuclideanSpace ℝ (Fin 3)

/-- Nuclear configuration space $\mathcal{R} = (\mathbb{R}^3)^M$ for $M$ nuclei. -/
abbrev NuclearConfig (M : ℕ) := Fin M → Position3

/-- A nuclear configuration $R \in \mathcal{R}$ is collision-free if distinct nuclei occupy
distinct positions in $\mathbb{R}^3$. -/
@[expose] def IsCollisionFree {M : ℕ} (R : NuclearConfig M) : Prop :=
  Function.Injective R

/-- Unfolding characterization of `IsCollisionFree`. -/
theorem isCollisionFree_iff {M : ℕ} (R : NuclearConfig M) :
    IsCollisionFree R ↔ ∀ I J : Fin M, I ≠ J → R I ≠ R J :=
  ⟨fun h _ _ hIJ hEq ↦ hIJ (h hEq), fun h I J hEq ↦ by_contra fun hIJ ↦ h I J hIJ hEq⟩

/-- The collision-free configuration locus
$\{R \in (\mathbb{R}^3)^M : \forall I \ne J,\, R_I \ne R_J\}$ is open in $(\mathbb{R}^3)^M$. -/
theorem isOpen_isCollisionFree (M : ℕ) :
    IsOpen {R : NuclearConfig M | IsCollisionFree R} := by
  have hEq : {R : NuclearConfig M | IsCollisionFree R} =
      ⋂ (I : Fin M) (J : Fin M) (_ : I ≠ J), {R : NuclearConfig M | R I ≠ R J} := by
    ext R
    simp [isCollisionFree_iff]
  rw [hEq]
  refine isOpen_iInter_of_finite fun I ↦ isOpen_iInter_of_finite fun J ↦ ?_
  by_cases hIJ : I = J
  · subst hIJ
    simp [isOpen_univ]
  · simp only [hIJ, ne_eq, not_false_eq_true, iInter_true]
    exact isOpen_ne_fun (continuous_apply I) (continuous_apply J)

/-- Coordinate unit displacement $e_{I,\alpha} \in (\mathbb{R}^3)^M$ shifting nucleus $I$ along
Cartesian axis $\alpha \in \{0, 1, 2\}$. -/
@[expose] noncomputable def nuclearBasisVec {M : ℕ} (I : Fin M) (α : Fin 3) : NuclearConfig M :=
  Pi.single I (EuclideanSpace.single α 1)

@[simp]
theorem nuclearBasisVec_apply_same {M : ℕ} (I : Fin M) (α : Fin 3) :
    nuclearBasisVec I α I = EuclideanSpace.single α 1 :=
  Pi.single_eq_same I _

@[simp]
theorem nuclearBasisVec_apply_of_ne {M : ℕ} {I J : Fin M} (h : J ≠ I) (α : Fin 3) :
    nuclearBasisVec I α J = 0 :=
  Pi.single_eq_of_ne h _

/-- Definition 1 (`main.tex:128-134`): a force field on a nuclear configuration space $\mathcal{R}$
is a scalar-valued function $\mathcal{F} : \mathcal{R} \to \mathbb{R}$. -/
abbrev ForceField (Config : Type*) := Config → ℝ

/-- First-order nuclear force component
$F_{I,\alpha}(R) = -\partial \mathcal{F}(R) / \partial R_{I,\alpha}$ (`eq:force_hessian_def`). -/
@[expose] noncomputable def nuclearForce {M : ℕ} (ℱ : ForceField (NuclearConfig M))
    (R : NuclearConfig M) (I : Fin M) (α : Fin 3) : ℝ :=
  -(fderiv ℝ ℱ R (nuclearBasisVec I α))

/-- Unfolding lemma for `nuclearForce`. -/
theorem nuclearForce_def {M : ℕ} (ℱ : ForceField (NuclearConfig M))
    (R : NuclearConfig M) (I : Fin M) (α : Fin 3) :
    nuclearForce ℱ R I α = -(fderiv ℝ ℱ R (nuclearBasisVec I α)) :=
  rfl

/-- Second-order nuclear Hessian entry
$H_{(I,\alpha),(J,\beta)}(R) =
\partial^2 \mathcal{F}(R) / (\partial R_{I,\alpha}\partial R_{J,\beta})$
(`eq:force_hessian_def`). -/
@[expose] noncomputable def nuclearHessian {M : ℕ} (ℱ : ForceField (NuclearConfig M))
    (R : NuclearConfig M) (I J : Fin M) (α β : Fin 3) : ℝ :=
  iteratedFDeriv ℝ 2 ℱ R ![nuclearBasisVec I α, nuclearBasisVec J β]

/-- Unfolding lemma for `nuclearHessian`. -/
theorem nuclearHessian_def {M : ℕ} (ℱ : ForceField (NuclearConfig M))
    (R : NuclearConfig M) (I J : Fin M) (α β : Fin 3) :
    nuclearHessian ℱ R I J α β =
      iteratedFDeriv ℝ 2 ℱ R ![nuclearBasisVec I α, nuclearBasisVec J β] :=
  rfl

/-- Symmetry of the nuclear Hessian $H_{(I,\alpha),(J,\beta)}(R) = H_{(J,\beta),(I,\alpha)}(R)$
when $\mathcal{F}$ is twice Fréchet differentiable (`ContDiffAt ℝ 2 ℱ R`). -/
theorem nuclearHessian_symm {M : ℕ} {ℱ : ForceField (NuclearConfig M)}
    {R : NuclearConfig M} (hℱ : ContDiffAt ℝ 2 ℱ R) (I J : Fin M) (α β : Fin 3) :
    nuclearHessian ℱ R I J α β = nuclearHessian ℱ R J I β α :=
  (hℱ.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons

/-- Point-nuclear Coulomb potential (`eq:vR`):
$v_R(\mathbf{r}) = -\sum_{I=1}^M \frac{Z_I}{\|\mathbf{r} - R_I\|}$. -/
@[expose] noncomputable def coulombPotential {M : ℕ} (Z : Fin M → ℝ) (R : NuclearConfig M)
    (r : Position3) : ℝ :=
  -∑ I : Fin M, Z I / ‖r - R I‖

/-- Unfolding lemma for `coulombPotential`. -/
theorem coulombPotential_def {M : ℕ} (Z : Fin M → ℝ) (R : NuclearConfig M) (r : Position3) :
    coulombPotential Z R r = -∑ I : Fin M, Z I / ‖r - R I‖ :=
  rfl

/-- The map $\Phi : \mathcal{R} \to (\mathbb{R}^3 \to \mathbb{R})$ sending a nuclear configuration
$R$ to its point-nuclear Coulomb external potential $v_R$ (`eq:Phi_map`). -/
@[expose] noncomputable def nuclearPotentialMap {M : ℕ} (Z : Fin M → ℝ) :
    NuclearConfig M → (Position3 → ℝ) :=
  fun R ↦ coulombPotential Z R

@[simp]
theorem nuclearPotentialMap_apply {M : ℕ} (Z : Fin M → ℝ) (R : NuclearConfig M) :
    nuclearPotentialMap Z R = coulombPotential Z R :=
  rfl

/-- Nuclear–nuclear Coulomb repulsion energy (`eq:Vnn`):
$V_{\mathrm{nn}}(R) = \sum_{I < J} \frac{Z_I Z_J}{\|R_I - R_J\|}$. -/
@[expose] noncomputable def nuclearRepulsion {M : ℕ} (Z : Fin M → ℝ) (R : NuclearConfig M) : ℝ :=
  ∑ I : Fin M, ∑ J ∈ Finset.Ioi I, Z I * Z J / ‖R I - R J‖

/-- Unfolding lemma for `nuclearRepulsion`. -/
theorem nuclearRepulsion_def {M : ℕ} (Z : Fin M → ℝ) (R : NuclearConfig M) :
    nuclearRepulsion Z R = ∑ I : Fin M, ∑ J ∈ Finset.Ioi I, Z I * Z J / ‖R I - R J‖ :=
  rfl

/-- Born–Oppenheimer potential-energy surface (`eq:intro_main`, `eq:EBO_pullback`, `eq:pullback`):
$E_{\mathrm{BO}}(R) = E[\Phi(R)] + V_{\mathrm{nn}}(R)$. -/
@[expose] def bornOppenheimerEnergy {Config V : Type*} (E : V → ℝ) (Φ : Config → V)
    (Vnn : Config → ℝ) (R : Config) : ℝ :=
  E (Φ R) + Vnn R

/-- Pullback identity $E_{\mathrm{BO}} = \Phi^* E + V_{\mathrm{nn}}$ (`eq:pullback`). -/
theorem bornOppenheimerEnergy_eq_pullback_add {Config V : Type*} (E : V → ℝ) (Φ : Config → V)
    (Vnn : Config → ℝ) :
    bornOppenheimerEnergy E Φ Vnn = (E ∘ Φ) + Vnn :=
  rfl

@[simp]
theorem bornOppenheimerEnergy_apply {Config V : Type*} (E : V → ℝ) (Φ : Config → V)
    (Vnn : Config → ℝ) (R : Config) :
    bornOppenheimerEnergy E Φ Vnn R = E (Φ R) + Vnn R :=
  rfl

/-! ### Singularity recovery and uniqueness modulo nuclear permutation -/

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_sub_mul_coulombPotential_tendsto {M : ℕ} (Z : Fin M → ℝ)
    {R : NuclearConfig M} (hR : IsCollisionFree R) (I₀ : Fin M) :
    Tendsto (fun r : Position3 ↦ ‖r - R I₀‖ * coulombPotential Z R r)
      (𝓝[≠] R I₀) (𝓝 (-Z I₀)) := by
  have hEq : (fun r : Position3 ↦ ‖r - R I₀‖ * coulombPotential Z R r) =ᶠ[𝓝[≠] R I₀]
      (fun r : Position3 ↦ -Z I₀ -
        ∑ I ∈ Finset.univ.erase I₀, ‖r - R I₀‖ * (Z I / ‖r - R I‖)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrne : ‖r - R I₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hr)
    rw [coulombPotential_def, mul_neg, Finset.mul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ I₀), mul_div_cancel₀ _ hrne]
    ring
  rw [tendsto_congr' hEq]
  have hSum : Tendsto (fun r : Position3 ↦
      ∑ I ∈ Finset.univ.erase I₀, ‖r - R I₀‖ * (Z I / ‖r - R I‖)) (𝓝[≠] R I₀) (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.univ.erase I₀)]
    refine tendsto_sum_finset _ fun I hI ↦ ?_
    have hIne : I ≠ I₀ := Finset.ne_of_mem_erase hI
    have hdist : ‖R I₀ - R I‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hR.ne hIne.symm))
    have h1 : Tendsto (fun r : Position3 ↦ ‖r - R I₀‖) (𝓝[≠] R I₀) (𝓝 0) := by
      have h0 : Tendsto (fun r : Position3 ↦ ‖r - R I₀‖) (𝓝 (R I₀)) (𝓝 ‖R I₀ - R I₀‖) :=
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto
      rw [sub_self, norm_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : Position3 ↦ Z I / ‖r - R I‖) (𝓝[≠] R I₀)
        (𝓝 (Z I / ‖R I₀ - R I‖)) := by
      refine (tendsto_const_nhds.div ?_ hdist).mono_left nhdsWithin_le_nhds
      exact (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto
    simpa using h1.mul h2
  simpa using tendsto_const_nhds.sub hSum

private lemma coulombPotential_tendsto_at_of_not_mem_range {M : ℕ} (Z : Fin M → ℝ)
    (R : NuclearConfig M) {x : Position3} (hx : ∀ I : Fin M, x ≠ R I) :
    Tendsto (coulombPotential Z R) (𝓝 x) (𝓝 (coulombPotential Z R x)) := by
  unfold coulombPotential
  refine Tendsto.neg (tendsto_sum_finset _ fun I _ ↦ ?_)
  refine tendsto_const_nhds.div ?_ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx I)))
  exact (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto

/-- Uniqueness modulo permutation of identical nuclei (`main.tex:174-179`): if two
collision-free configurations $R, R' \in (\mathbb{R}^3)^M$ with positive nuclear charges
$Z_I > 0$ induce the same point-nuclear Coulomb potential away from the nuclear positions, then
there exists a permutation $\sigma \in S_M$ such that $R'_I = R_{\sigma(I)}$ and
$Z_{\sigma(I)} = Z_I$ for all $I$. -/
theorem coulombPotential_injective_up_to_perm {M : ℕ} {Z : Fin M → ℝ}
    (hZ : ∀ I : Fin M, 0 < Z I) {R R' : NuclearConfig M}
    (hR : IsCollisionFree R) (hR' : IsCollisionFree R')
    (hPot : ∀ r : Position3, (∀ I, r ≠ R I) → (∀ I, r ≠ R' I) →
      coulombPotential Z R r = coulombPotential Z R' r) :
    ∃ σ : Equiv.Perm (Fin M), ∀ I : Fin M, R' I = R (σ I) ∧ Z (σ I) = Z I := by
  have hSubset : ∀ I₀ : Fin M, ∃ J₀ : Fin M, R I₀ = R' J₀ := by
    intro I₀
    by_contra hNot
    push Not at hNot
    have hOpenR' : {r : Position3 | ∀ J : Fin M, r ≠ R' J} ∈ 𝓝 (R I₀) := by
      have hSetEq : {r : Position3 | ∀ J : Fin M, r ≠ R' J} =
          ⋂ J : Fin M, {r : Position3 | r ≠ R' J} := by ext r; simp
      rw [hSetEq]
      refine IsOpen.mem_nhds (isOpen_iInter_of_finite fun _ ↦ isOpen_ne) ?_
      simpa only [mem_iInter, mem_ofPred_eq] using hNot
    have hOpenR : {r : Position3 | ∀ I : Fin M, I ≠ I₀ → r ≠ R I} ∈ 𝓝 (R I₀) := by
      have hSetEq : {r : Position3 | ∀ I : Fin M, I ≠ I₀ → r ≠ R I} =
          ⋂ I : Fin M, ⋂ (_ : I ≠ I₀), {r : Position3 | r ≠ R I} := by ext r; simp
      rw [hSetEq]
      refine IsOpen.mem_nhds (isOpen_iInter_of_finite fun I ↦ ?_) ?_
      · by_cases hI : I = I₀
        · subst hI; simp [isOpen_univ]
        · simp only [hI, ne_eq, not_false_eq_true, iInter_true]; exact isOpen_ne
      · simp only [mem_iInter, mem_ofPred_eq]
        intro I hI
        exact hR.ne hI.symm
    have hFinite : ∀ᶠ r in 𝓝[≠] R I₀,
        ‖r - R I₀‖ * coulombPotential Z R r = ‖r - R I₀‖ * coulombPotential Z R' r := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hOpenR',
        nhdsWithin_le_nhds hOpenR] with r hr0 hrR' hrR
      congr 1
      refine hPot r (fun I hEq ↦ ?_) hrR'
      by_cases hI : I = I₀
      · exact hr0 (hEq.trans (congrArg R hI))
      · exact hrR I hI hEq
    have hLim1 := norm_sub_mul_coulombPotential_tendsto Z hR I₀
    have hLim0 : Tendsto (fun r : Position3 ↦ ‖r - R I₀‖ * coulombPotential Z R' r)
        (𝓝[≠] R I₀) (𝓝 0) := by
      have hN0 : Tendsto (fun r : Position3 ↦ ‖r - R I₀‖) (𝓝[≠] R I₀) (𝓝 0) := by
        have h0 : Tendsto (fun r : Position3 ↦ ‖r - R I₀‖) (𝓝 (R I₀)) (𝓝 ‖R I₀ - R I₀‖) :=
          (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto
        rw [sub_self, norm_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hC := (coulombPotential_tendsto_at_of_not_mem_range Z R' hNot).mono_left
        (nhdsWithin_le_nhds (s := {R I₀}ᶜ))
      simpa using hN0.mul hC
    have hEqLim : -Z I₀ = 0 := tendsto_nhds_unique (hLim1.congr' hFinite) hLim0
    linarith [hZ I₀]
  choose σ hσ using hSubset
  have hσInj : Function.Injective σ := by
    intro I₁ I₂ hEq
    apply hR
    rw [hσ I₁, hσ I₂, hEq]
  let hσEquiv : Equiv.Perm (Fin M) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσInj)
  refine ⟨hσEquiv.symm, fun I ↦ ?_⟩
  have hPos : R (hσEquiv.symm I) = R' I := by
    have hApply : R (hσEquiv.symm I) = R' (hσEquiv (hσEquiv.symm I)) := hσ (hσEquiv.symm I)
    rwa [hσEquiv.apply_symm_apply I] at hApply
  refine ⟨hPos.symm, ?_⟩
  set J₀ := hσEquiv.symm I
  have hOpenR : {r : Position3 | ∀ K : Fin M, K ≠ J₀ → r ≠ R K} ∈ 𝓝 (R' I) := by
    have hSetEq : {r : Position3 | ∀ K : Fin M, K ≠ J₀ → r ≠ R K} =
        ⋂ K : Fin M, ⋂ (_ : K ≠ J₀), {r : Position3 | r ≠ R K} := by ext r; simp
    rw [hSetEq]
    refine IsOpen.mem_nhds (isOpen_iInter_of_finite fun K ↦ ?_) ?_
    · by_cases hK : K = J₀
      · subst hK; simp [isOpen_univ]
      · simp only [hK, ne_eq, not_false_eq_true, iInter_true]; exact isOpen_ne
    · simp only [mem_iInter, mem_ofPred_eq]
      intro K hK
      rw [← hPos]
      exact hR.ne hK.symm
  have hOpenR' : {r : Position3 | ∀ K : Fin M, K ≠ I → r ≠ R' K} ∈ 𝓝 (R' I) := by
    have hSetEq : {r : Position3 | ∀ K : Fin M, K ≠ I → r ≠ R' K} =
        ⋂ K : Fin M, ⋂ (_ : K ≠ I), {r : Position3 | r ≠ R' K} := by ext r; simp
    rw [hSetEq]
    refine IsOpen.mem_nhds (isOpen_iInter_of_finite fun K ↦ ?_) ?_
    · by_cases hK : K = I
      · subst hK; simp [isOpen_univ]
      · simp only [hK, ne_eq, not_false_eq_true, iInter_true]; exact isOpen_ne
    · simp only [mem_iInter, mem_ofPred_eq]
      intro K hK
      exact hR'.ne hK.symm
  have hAe : ∀ᶠ r in 𝓝[≠] R' I,
      ‖r - R' I‖ * coulombPotential Z R' r = ‖r - R J₀‖ * coulombPotential Z R r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hOpenR,
      nhdsWithin_le_nhds hOpenR'] with r hr0 hrR hrR'
    rw [hPos]
    congr 1
    refine (hPot r (fun K hEq ↦ ?_) (fun K hEq ↦ ?_)).symm
    · by_cases hK : K = J₀
      · subst hK; exact hr0 (hEq.trans hPos)
      · exact hrR K hK hEq
    · by_cases hK : K = I
      · subst hK; exact hr0 hEq
      · exact hrR' K hK hEq
  have hL1 := norm_sub_mul_coulombPotential_tendsto Z hR' I
  have hL2 : Tendsto (fun r : Position3 ↦ ‖r - R J₀‖ * coulombPotential Z R r)
      (𝓝[≠] R' I) (𝓝 (-Z J₀)) := by
    simpa only [hPos] using norm_sub_mul_coulombPotential_tendsto Z hR J₀
  have hChg : -Z I = -Z J₀ := tendsto_nhds_unique (hL1.congr' hAe) hL2
  linarith

/-! ### Fréchet and coordinate derivatives of $v_R(\mathbf{r})$ and $V_{\mathrm{nn}}(R)$ -/

private lemma hasFDerivAt_inv_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Position3} {g' : E →L[ℝ] Position3} {x : E}
    (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ (‖g y‖)⁻¹)
      ((-(‖g x‖ ^ 3)⁻¹) • (innerSL ℝ (g x)).comp g') x := by
  have hNormDiff : DifferentiableAt ℝ (fun y ↦ ‖g y‖) x :=
    ((contDiffAt_norm ℝ hx).differentiableAt one_ne_zero).comp x hg.differentiableAt
  have hnx : ‖g x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hNorm : HasFDerivAt (fun y ↦ ‖g y‖) ((‖g x‖)⁻¹ • (innerSL ℝ (g x)).comp g') x := by
    have h1 := hNormDiff.hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ ‖g y‖ ^ 2) ((2 * ‖g x‖) • fderiv ℝ (fun y ↦ ‖g y‖) x) x := by
      have hMul := h1.mul h1
      convert hMul using 1
      · ext y; simp [sq]
      · ext v; simp [two_mul, add_mul]
    have hEq := HasFDerivAt.unique h2 hg.norm_sq
    have hScaled : fderiv ℝ (fun y ↦ ‖g y‖) x = (‖g x‖)⁻¹ • (innerSL ℝ (g x)).comp g' := by
      ext v
      have hv := DFunLike.congr_fun hEq v
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
        two_smul] at hv ⊢
      calc fderiv ℝ (fun y ↦ ‖g y‖) x v
          = ‖g x‖⁻¹ * (‖g x‖ * fderiv ℝ (fun y ↦ ‖g y‖) x v) := by
            rw [inv_mul_cancel_left₀ hnx]
        _ = ‖g x‖⁻¹ * innerSL ℝ (g x) (g' v) := by
            congr 1; linarith
    rwa [hScaled] at h1
  have hInv : HasFDerivAt ((fun t : ℝ ↦ t⁻¹) ∘ fun y ↦ ‖g y‖)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(‖g x‖ ^ 2)⁻¹)).comp
        ((‖g x‖)⁻¹ • (innerSL ℝ (g x)).comp g')) x :=
    (hasFDerivAt_inv hnx).comp x hNorm
  convert hInv using 1
  · rfl
  · ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    field_simp

/-- Fréchet derivative of $R \mapsto v_R(\mathbf{r})$ at a configuration $R$ with
$\mathbf{r} \notin \{R_1, \dots, R_M\}$:
$$D_R v_R(\mathbf{r})(h) =
  -\sum_{I=1}^M Z_I \frac{\langle \mathbf{r} - R_I, h_I \rangle}{\|\mathbf{r} - R_I\|^3}.$$ -/
theorem hasFDerivAt_coulombPotential_point {M : ℕ} (Z : Fin M → ℝ) (r : Position3)
    {R : NuclearConfig M} (hr : ∀ I : Fin M, r ≠ R I) :
    HasFDerivAt (fun Q : NuclearConfig M ↦ coulombPotential Z Q r)
      (-∑ I : Fin M, (Z I / ‖r - R I‖ ^ 3) •
        (innerSL ℝ (r - R I)).comp (ContinuousLinearMap.proj I)) R := by
  unfold coulombPotential
  refine HasFDerivAt.neg (HasFDerivAt.fun_sum fun I _ ↦ ?_)
  let pI : NuclearConfig M →L[ℝ] Position3 := ContinuousLinearMap.proj I
  have hSub0 : HasFDerivAt (fun Q : NuclearConfig M ↦ r - Q I) (0 - pI) R :=
    (hasFDerivAt_const r R).fun_sub pI.hasFDerivAt
  have hSub : HasFDerivAt (fun Q : NuclearConfig M ↦ r - Q I) (-pI) R := by
    rwa [zero_sub] at hSub0
  have hInv := hasFDerivAt_inv_norm hSub (sub_ne_zero.mpr (hr I))
  have hMul := hInv.const_mul (Z I)
  convert hMul using 1
  · ext Q
    simp [div_eq_mul_inv]
  · ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.proj_apply, map_neg, smul_eq_mul, pI]
    ring

/-- Explicit coordinate derivative of the point-nuclear Coulomb potential (`eq:vR`):
$$\frac{\partial v_R(\mathbf{r})}{\partial R_{I,\alpha}}
  = -Z_I \frac{r_\alpha - R_{I,\alpha}}{\|\mathbf{r} - R_I\|^3}$$
for $\mathbf{r} \notin \{R_1, \dots, R_M\}$. -/
theorem partial_coulombPotential_eq {M : ℕ} (Z : Fin M → ℝ) (r : Position3)
    {R : NuclearConfig M} (hr : ∀ K : Fin M, r ≠ R K) (I : Fin M) (α : Fin 3) :
    fderiv ℝ (fun Q : NuclearConfig M ↦ coulombPotential Z Q r) R (nuclearBasisVec I α) =
      -Z I * (r α - R I α) / ‖r - R I‖ ^ 3 := by
  rw [(hasFDerivAt_coulombPotential_point Z r hr).fderiv]
  simp only [neg_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single I]
  · simp only [nuclearBasisVec_apply_same, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      PiLp.sub_apply, conj_trivial, one_mul]
    ring
  · intro K _ hKI
    simp [nuclearBasisVec_apply_of_ne hKI]
  · intro hMem
    exact False.elim (hMem (Finset.mem_univ I))

/-- Fréchet derivative of the nuclear–nuclear repulsion energy $V_{\mathrm{nn}}(R)$ (`eq:Vnn`) at
any collision-free configuration $R$:
$$DV_{\mathrm{nn}}(R)(h)
  = -\sum_{I < J} \frac{Z_I Z_J}{\|R_I - R_J\|^3} \langle R_I - R_J, h_I - h_J \rangle.$$ -/
theorem hasFDerivAt_nuclearRepulsion {M : ℕ} (Z : Fin M → ℝ)
    {R : NuclearConfig M} (hR : IsCollisionFree R) :
    HasFDerivAt (nuclearRepulsion Z)
      (∑ I : Fin M, ∑ J ∈ Finset.Ioi I,
        (-(Z I * Z J / ‖R I - R J‖ ^ 3)) •
          (innerSL ℝ (R I - R J)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ Position3) I -
              ContinuousLinearMap.proj J)) R := by
  unfold nuclearRepulsion
  refine HasFDerivAt.fun_sum fun I _ ↦ HasFDerivAt.fun_sum fun J hJ ↦ ?_
  have hIJ : I ≠ J := ne_of_lt (Finset.mem_Ioi.mp hJ)
  let pI : NuclearConfig M →L[ℝ] Position3 := ContinuousLinearMap.proj I
  let pJ : NuclearConfig M →L[ℝ] Position3 := ContinuousLinearMap.proj J
  have hDiff : HasFDerivAt (fun Q : NuclearConfig M ↦ Q I - Q J) (pI - pJ) R :=
    pI.hasFDerivAt.fun_sub pJ.hasFDerivAt
  have hInv := hasFDerivAt_inv_norm hDiff (sub_ne_zero.mpr (hR.ne hIJ))
  have hMul := hInv.const_mul (Z I * Z J)
  convert hMul using 1
  · ext Q
    simp [div_eq_mul_inv]
  · ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, pI, pJ]
    ring

/-- Explicit coordinate derivative of the nuclear–nuclear repulsion (`eq:Vnn`) at a
collision-free configuration $R$:
$$\frac{\partial V_{\mathrm{nn}}(R)}{\partial R_{I,\alpha}}
  = -\sum_{J \ne I} Z_I Z_J \frac{R_{I,\alpha} - R_{J,\alpha}}{\|R_I - R_J\|^3}.$$ -/
theorem partial_nuclearRepulsion_eq {M : ℕ} (Z : Fin M → ℝ)
    {R : NuclearConfig M} (hR : IsCollisionFree R) (I₀ : Fin M) (α : Fin 3) :
    fderiv ℝ (nuclearRepulsion Z) R (nuclearBasisVec I₀ α) =
      -∑ J ∈ Finset.univ.erase I₀, Z I₀ * Z J * (R I₀ α - R J α) / ‖R I₀ - R J‖ ^ 3 := by
  rw [(hasFDerivAt_nuclearRepulsion Z hR).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  let term : Fin M → ℝ := fun J ↦ Z I₀ * Z J * (R I₀ α - R J α) / ‖R I₀ - R J‖ ^ 3
  have hSplit : ∀ I : Fin M, ∀ J : Fin M,
      (-(Z I * Z J / ‖R I - R J‖ ^ 3)) *
        innerSL ℝ (R I - R J) (nuclearBasisVec I₀ α I - nuclearBasisVec I₀ α J) =
      (if I = I₀ then -term J else 0) + (if J = I₀ then -term I else 0) := by
    intro I J
    by_cases hI : I = I₀
    · subst hI
      by_cases hJ : J = I
      · subst hJ
        simp [term]
      · simp only [hJ, ↓reduceIte, nuclearBasisVec_apply_same, nuclearBasisVec_apply_of_ne hJ,
          sub_zero, innerSL_apply_apply, EuclideanSpace.inner_single_right, PiLp.sub_apply,
          conj_trivial, one_mul, add_zero, term]
        ring
    · by_cases hJ : J = I₀
      · subst hJ
        simp only [hI, ↓reduceIte, nuclearBasisVec_apply_of_ne hI, nuclearBasisVec_apply_same,
          zero_sub, map_neg, innerSL_apply_apply, EuclideanSpace.inner_single_right, PiLp.sub_apply,
          conj_trivial, one_mul, zero_add, term]
        have hNormSymm : ‖R I - R J‖ = ‖R J - R I‖ := norm_sub_rev (R I) (R J)
        rw [hNormSymm]
        ring
      · simp [hI, hJ]
  simp_rw [hSplit, Finset.sum_add_distrib]
  have hFirst : (∑ I : Fin M, ∑ J ∈ Finset.Ioi I, if I = I₀ then -term J else 0) =
      ∑ J ∈ Finset.Ioi I₀, -term J := by
    rw [Finset.sum_eq_single I₀]
    · simp
    · intro I _ hI; simp [hI]
    · intro hMem; exact False.elim (hMem (Finset.mem_univ I₀))
  have hSecond : (∑ I : Fin M, ∑ J ∈ Finset.Ioi I, if J = I₀ then -term I else 0) =
      ∑ I ∈ Finset.Iio I₀, -term I := by
    have hInner : ∀ I : Fin M,
        (∑ J ∈ Finset.Ioi I, if J = I₀ then -term I else 0) =
          if I < I₀ then -term I else 0 := by
      intro I
      by_cases hII₀ : I < I₀
      · rw [Finset.sum_eq_single I₀]
        · simp [hII₀]
        · intro J _ hJ; simp [hJ]
        · intro hNotMem; exact False.elim (hNotMem (Finset.mem_Ioi.mpr hII₀))
      · rw [Finset.sum_eq_zero]
        · simp [hII₀]
        · intro J hJ
          have hNE : J ≠ I₀ := fun hEq ↦ hII₀ (hEq ▸ Finset.mem_Ioi.mp hJ)
          simp [hNE]
    simp_rw [hInner]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext I
    simp
  rw [hFirst, hSecond]
  have hPartition : Finset.univ.erase I₀ = Finset.Iio I₀ ∪ Finset.Ioi I₀ := by
    ext J
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hDisj : Disjoint (Finset.Iio I₀) (Finset.Ioi I₀) := by
    rw [Finset.disjoint_left]
    intro J h1 h2
    exact lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  rw [hPartition, Finset.sum_union hDisj, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  ring

end Papers.arxiv_2604_25215
