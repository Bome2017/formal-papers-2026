module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello, Luca
   Schenato, Giuseppe Notarstefano, Ruggero Carli, "Timescale Separation Through the Lens of
   Operator Theory", arXiv:2608.02443, https://arxiv.org/abs/2608.02443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Defs
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Deterministic Setup and Contractive Timescale Separation

This module formalizes the deterministic operator-theoretic timescale separation framework and the
contractive reduced-system convergence theorem of Carnevale, Bastianello, Schenato, Notarstefano,
and Carli (`arXiv:2608.02443`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_02443.WithInnerForm`, `Papers.arxiv_2608_02443.posDefBilinForm`,
  `Papers.arxiv_2608_02443.isInnerProductForm_posDefBilinForm`: wrapper equipping any real vector
  space with a custom inner-product norm $\|\cdot\|_S$ or $\|\cdot\|_F$ and its induced distance and
  point-to-set distance `Metric.infDist`.
- `Papers.arxiv_2608_02443.interconnectedStep`,
  `Papers.arxiv_2608_02443.interconnectedTrajectory`,
  `Papers.arxiv_2608_02443.boundaryLayerTrajectory`,
  `Papers.arxiv_2608_02443.reducedTrajectory`, `Papers.arxiv_2608_02443.reducedFixedSet`:
  coupled slow-fast dynamics, boundary-layer dynamics, and reduced slow dynamics.
- `Papers.arxiv_2608_02443.ForwardInvariant`, `Papers.arxiv_2608_02443.FastFixedPointManifold`,
  `Papers.arxiv_2608_02443.FastParacontractive`, `Papers.arxiv_2608_02443.IsReducedOperator`,
  `Papers.arxiv_2608_02443.InterconnectionLipschitz`,
  `Papers.arxiv_2608_02443.ReducedContractive`: standing deterministic assumptions and
  contractive reduced-system assumption.
- `Papers.arxiv_2608_02443.reducedFixedPoint`,
  `Papers.arxiv_2608_02443.existsUnique_reducedFixedPoint`: unique fixed point $x_\star \in X$
  of $x \mapsto x + \mathcal{R}(x)$.
- `Papers.arxiv_2608_02443.timescaleBound`, `Papers.arxiv_2608_02443.comparisonMatrix`,
  `Papers.arxiv_2608_02443.det_one_sub_comparisonMatrix_pos_iff`,
  `Papers.arxiv_2608_02443.isSchurStable_comparisonMatrix_iff`,
  `Papers.arxiv_2608_02443.exists_linear_rate_of_comparisonMatrix`,
  `Papers.arxiv_2608_02443.exists_linear_rate_of_coupled_bounds`: admissible timescale threshold
  $\bar{\delta}$, $2 \times 2$ comparison matrix $M(\delta)$, M-matrix Schur characterization,
  comparative statics, and reusable linear-rate comparison lemmas.
- `Papers.arxiv_2608_02443.dist_slow_step_reducedFixedPoint_le`,
  `Papers.arxiv_2608_02443.infDist_fast_step_le`,
  `Papers.arxiv_2608_02443.contractive_timescale_separation`,
  `Papers.arxiv_2608_02443.contractive_timescale_separation_tendsto`,
  `Papers.arxiv_2608_02443.contractive_timescale_separation_euclidean`: one-step error estimates
  and uniform linear convergence for $\delta \in (0, \min\{\bar{\delta}, 1\})$.
- `Papers.arxiv_2608_02443.exists_witness_contractive_timescale_separation`: non-degenerate
  coupled $\mathbb{R}^2 \times \mathbb{R}^2$ witness with an anisotropic slow inner-product norm,
  proper closed unbounded invariant sets, and a $1$-dimensional affine fast fixed-point manifold.

## Source correspondence

In `1st_sbm_arxiv_sp_operator.tex`:
- , , :
  `interconnectedStep`, `interconnectedTrajectory`, `boundaryLayerTrajectory`,
  `interconnectedTrajectory_zero_delta`.
- : `WithInnerForm`, `norm_withInnerForm`, `dist_withInnerForm`,
  `posDefBilinForm`, `isInnerProductForm_posDefBilinForm`.
- : `ForwardInvariant`, `forwardInvariant_univ`,
  `ForwardInvariant.interconnectedTrajectory_mem`.
- , : `FastFixedPointManifold`,
  `FastFixedPointManifold.exists_dist_eq_infDist`.
- , : `FastParacontractive`,
  `fastParacontractive_singleton_iff`, `FastParacontractive.infDist_boundaryLayerTrajectory_le`.
- , : `IsReducedOperator`,
  `reducedTrajectory`, `ForwardInvariant.add_reduced_mem`.
- : `InterconnectionLipschitz`.
- , , :
  `ReducedContractive`, `reducedFixedPoint`, `existsUnique_reducedFixedPoint`,
  `reducedFixedSet_eq_singleton`.
- , , : `timescaleBound`,
  `timescaleBound_pos`, `timescaleBound_antitone_Lfix`, `timescaleBound_antitone_LS`,
  `timescaleBound_antitone_LR`, `timescaleBound_antitone_cF`, `timescaleBound_monotone_cS`,
  `contractive_timescale_separation`, `contractive_timescale_separation_tendsto`,
  `contractive_timescale_separation_euclidean`.
- , , ,
  , , : `comparisonMatrix`,
  `det_one_sub_comparisonMatrix_pos_iff`, `isSchurStable_comparisonMatrix_iff`,
  `exists_linear_rate_of_comparisonMatrix`, `exists_linear_rate_of_coupled_bounds`,
  `dist_slow_step_reducedFixedPoint_le`, `infDist_fast_step_le`,
  `contractive_error_step_le_comparisonMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_02443

/-! ### Custom Inner-Product Norms on Real Vector Spaces -/

section CustomInnerProductNorm

/-- Wrapper type equipping a real vector space `E` with the Hilbert norm, inner product, and metric
induced by a symmetric positive-definite bilinear form `B` (`IsInnerProductForm B`). -/
@[ext]
structure WithInnerForm (E : Type*) [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (_hB : IsInnerProductForm B) where
  /-- Underlying vector in `E`. -/
  ofForm : E

section BasicWithInnerForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : IsInnerProductForm B)

/-- Canonical wrapper map into `WithInnerForm E B hB`. -/
def toWithInnerForm (u : E) : WithInnerForm E B hB := ⟨u⟩

/-- Definitional unfolding of `toWithInnerForm`. -/
theorem toWithInnerForm_def (u : E) : toWithInnerForm B hB u = ⟨u⟩ := rfl

@[simp, grind =] theorem ofForm_toWithInnerForm (u : E) : (toWithInnerForm B hB u).ofForm = u := rfl
@[simp, grind =] theorem toWithInnerForm_ofForm (x : WithInnerForm E B hB) :
    toWithInnerForm B hB x.ofForm = x := rfl

/-- Additive group structure on `WithInnerForm E B hB` inherited from `E`. -/
instance instAddCommGroupWithInnerForm : AddCommGroup (WithInnerForm E B hB) where
  zero := ⟨0⟩
  add x y := ⟨x.ofForm + y.ofForm⟩
  neg x := ⟨-x.ofForm⟩
  sub x y := ⟨x.ofForm - y.ofForm⟩
  nsmul n x := ⟨n • x.ofForm⟩
  zsmul n x := ⟨n • x.ofForm⟩
  add_assoc _ _ _ := WithInnerForm.ext (add_assoc _ _ _)
  zero_add _ := WithInnerForm.ext (zero_add _)
  add_zero _ := WithInnerForm.ext (add_zero _)
  nsmul_zero _ := WithInnerForm.ext (zero_smul _ _)
  nsmul_succ _ _ := WithInnerForm.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := WithInnerForm.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := WithInnerForm.ext (zero_smul _ _)
  zsmul_succ' _ _ := WithInnerForm.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := WithInnerForm.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := WithInnerForm.ext (neg_add_cancel _)
  add_comm _ _ := WithInnerForm.ext (add_comm _ _)

/-- Real vector space structure on `WithInnerForm E B hB` inherited from `E`. -/
instance instModuleRealWithInnerForm : Module ℝ (WithInnerForm E B hB) where
  smul r x := ⟨r • x.ofForm⟩
  one_smul _ := WithInnerForm.ext (one_smul _ _)
  mul_smul _ _ _ := WithInnerForm.ext (mul_smul _ _ _)
  smul_zero _ := WithInnerForm.ext (smul_zero _)
  smul_add _ _ _ := WithInnerForm.ext (smul_add _ _ _)
  add_smul _ _ _ := WithInnerForm.ext (add_smul _ _ _)
  zero_smul _ := WithInnerForm.ext (zero_smul _ _)

@[simp, grind =] theorem ofForm_zero : (0 : WithInnerForm E B hB).ofForm = 0 := rfl
@[simp, grind =]
theorem ofForm_add (x y : WithInnerForm E B hB) : (x + y).ofForm = x.ofForm + y.ofForm := rfl
@[simp, grind =]
theorem ofForm_sub (x y : WithInnerForm E B hB) : (x - y).ofForm = x.ofForm - y.ofForm := rfl
@[simp, grind =] theorem ofForm_neg (x : WithInnerForm E B hB) : (-x).ofForm = -x.ofForm := rfl
@[simp, grind =]
theorem ofForm_smul (r : ℝ) (x : WithInnerForm E B hB) : (r • x).ofForm = r • x.ofForm := rfl

/-- Linear equivalence between `E` and `WithInnerForm E B hB`. -/
def withInnerFormLinearEquiv : E ≃ₗ[ℝ] WithInnerForm E B hB where
  toFun := toWithInnerForm B hB
  invFun := WithInnerForm.ofForm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem withInnerFormLinearEquiv_apply (u : E) :
    withInnerFormLinearEquiv B hB u = toWithInnerForm B hB u := rfl
@[simp, grind =] theorem withInnerFormLinearEquiv_symm_apply (x : WithInnerForm E B hB) :
    (withInnerFormLinearEquiv B hB).symm x = x.ofForm := rfl

/-- Auxiliary `InnerProductSpace.Core` structure on `WithInnerForm E B hB` induced by `B`. -/
@[instance_reducible]
def withInnerFormCore : InnerProductSpace.Core ℝ (WithInnerForm E B hB) where
  inner x y := B x.ofForm y.ofForm
  conj_inner_symm x y := by simp [hB.symm y.ofForm x.ofForm]
  re_inner_nonneg x := hB.apply_self_nonneg x.ofForm
  add_left _ _ _ := by simp
  smul_left _ _ _ := by simp
  definite x hx := WithInnerForm.ext (hB.apply_self_eq_zero_iff.mp hx)

/-- Normed additive group structure on `WithInnerForm E B hB` induced by `B`. -/
noncomputable instance instNormedAddCommGroupWithInnerForm :
    NormedAddCommGroup (WithInnerForm E B hB) := (withInnerFormCore B hB).toNormedAddCommGroup

/-- Real inner-product space structure on `WithInnerForm E B hB` induced by `B`. -/
noncomputable instance instInnerProductSpaceWithInnerForm :
    InnerProductSpace ℝ (WithInnerForm E B hB) :=
  InnerProductSpace.ofCore (withInnerFormCore B hB).toCore

/-- Finite dimensionality of `WithInnerForm E B hB` transferred from `E`. -/
instance instFiniteDimensionalWithInnerForm [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (WithInnerForm E B hB) := (withInnerFormLinearEquiv B hB).finiteDimensional

/-- The inner product on `WithInnerForm E B hB` evaluates `B` on underlying vectors. -/
@[simp, grind =]
theorem inner_withInnerForm (x y : WithInnerForm E B hB) : ⟪x, y⟫ = B x.ofForm y.ofForm := rfl

/-- The norm on `WithInnerForm E B hB` equals `formNorm B` on underlying vectors. -/
theorem norm_withInnerForm (x : WithInnerForm E B hB) : ‖x‖ = formNorm B x.ofForm := rfl

/-- The metric distance on `WithInnerForm E B hB` equals `formNorm B (x - y)`. -/
theorem dist_withInnerForm (x y : WithInnerForm E B hB) :
    dist x y = formNorm B (x.ofForm - y.ofForm) := by
  rw [dist_eq_norm, norm_withInnerForm, ofForm_sub]

end BasicWithInnerForm

/-- Bilinear form $(x, y) \mapsto x^\top P y$ on `n → ℝ` associated to `P : Matrix n n ℝ`. -/
def posDefBilinForm {n : Type*} [Fintype n] (P : Matrix n n ℝ) :
    (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ x ⬝ᵥ (P *ᵥ y)
      map_add' := fun _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] }
  map_add' _ _ := by ext; simp [add_dotProduct]
  map_smul' _ _ := by ext; simp [smul_dotProduct, smul_eq_mul]

/-- Definitional evaluation formula for `posDefBilinForm`. -/
theorem posDefBilinForm_def {n : Type*} [Fintype n] (P : Matrix n n ℝ) (x y : n → ℝ) :
    posDefBilinForm P x y = x ⬝ᵥ (P *ᵥ y) := rfl

@[simp, grind =] theorem posDefBilinForm_apply {n : Type*} [Fintype n] (P : Matrix n n ℝ)
    (x y : n → ℝ) : posDefBilinForm P x y = x ⬝ᵥ (P *ᵥ y) := rfl

/-- Every positive-definite real matrix `P : Matrix n n ℝ` defines an inner-product form on
`n → ℝ`, yielding custom weighted inner-product norms via `WithInnerForm`. -/
theorem isInnerProductForm_posDefBilinForm {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosDef) : IsInnerProductForm (posDefBilinForm P) := by
  refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [posDefBilinForm_apply, dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym := congr_fun (congr_fun (Matrix.isHermitian_iff_isSymm.mp hP.1) j) i
    dsimp [Matrix.transpose_apply] at hsym; rw [hsym]; ring
  · simpa [posDefBilinForm_apply] using hP.dotProduct_mulVec_pos hx

end CustomInnerProductNorm

/-! ### Interconnected, Boundary-Layer, and Reduced Discrete-Time Dynamics -/

section Dynamics

variable {ES EF : Type*}

section Interconnected

variable [Add ES] [SMul ℝ ES] (δ : ℝ) (S : ES → EF → ES) (F : ES → EF → EF)

/-- One-step update map $(x, z) \mapsto (x + \delta \mathcal{S}(x, z), \mathcal{F}(x, z))$ of the
interconnected slow-fast discrete-time system with timescale parameter $\delta \in \mathbb{R}$. -/
def interconnectedStep (p : ES × EF) : ES × EF := (p.1 + δ • S p.1 p.2, F p.1 p.2)

/-- Definitional unfolding of `interconnectedStep`. -/
theorem interconnectedStep_def (p : ES × EF) :
    interconnectedStep δ S F p = (p.1 + δ • S p.1 p.2, F p.1 p.2) := rfl

@[simp, grind =] theorem interconnectedStep_apply (x : ES) (z : EF) :
    interconnectedStep δ S F (x, z) = (x + δ • S x z, F x z) := rfl

/-- State trajectory $t \mapsto (x_t, z_t)$ of the interconnected slow-fast discrete-time system. -/
def interconnectedTrajectory (x₀ : ES) (z₀ : EF) : ℕ → ES × EF
  | 0 => (x₀, z₀)
  | t + 1 => interconnectedStep δ S F (interconnectedTrajectory x₀ z₀ t)

/-- Expresses `interconnectedTrajectory` via iteration of `interconnectedStep`. -/
theorem interconnectedTrajectory_eq_iterate (x₀ : ES) (z₀ : EF) (t : ℕ) :
    interconnectedTrajectory δ S F x₀ z₀ t = (interconnectedStep δ S F)^[t] (x₀, z₀) := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[simp, grind =] theorem interconnectedTrajectory_zero (x₀ : ES) (z₀ : EF) :
    interconnectedTrajectory δ S F x₀ z₀ 0 = (x₀, z₀) := rfl

@[simp, grind =] theorem interconnectedTrajectory_succ (x₀ : ES) (z₀ : EF) (t : ℕ) :
    interconnectedTrajectory δ S F x₀ z₀ (t + 1) =
      ((interconnectedTrajectory δ S F x₀ z₀ t).1 +
        δ • S (interconnectedTrajectory δ S F x₀ z₀ t).1
              (interconnectedTrajectory δ S F x₀ z₀ t).2,
       F (interconnectedTrajectory δ S F x₀ z₀ t).1
         (interconnectedTrajectory δ S F x₀ z₀ t).2) := rfl

end Interconnected

/-- Trajectory $t \mapsto z_t$ of the boundary-layer subsystem $z_{t+1} = \mathcal{F}(x, z_t)$. -/
def boundaryLayerTrajectory (F : ES → EF → EF) (x : ES) (z₀ : EF) : ℕ → EF
  | 0 => z₀
  | t + 1 => F x (boundaryLayerTrajectory F x z₀ t)

/-- Expresses `boundaryLayerTrajectory` as iteration of `F x`. -/
theorem boundaryLayerTrajectory_eq_iterate (F : ES → EF → EF) (x : ES) (z₀ : EF) (t : ℕ) :
    boundaryLayerTrajectory F x z₀ t = (F x)^[t] z₀ := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[simp, grind =] theorem boundaryLayerTrajectory_zero (F : ES → EF → EF) (x : ES) (z₀ : EF) :
    boundaryLayerTrajectory F x z₀ 0 = z₀ := rfl
@[simp, grind =] theorem boundaryLayerTrajectory_succ (F : ES → EF → EF) (x : ES) (z₀ : EF)
    (t : ℕ) : boundaryLayerTrajectory F x z₀ (t + 1) = F x (boundaryLayerTrajectory F x z₀ t) := rfl

/-- In the singular limit $\delta = 0$, the interconnected trajectory freezes $x_t = x_0$ and
evolves $z_t$ according to the boundary-layer subsystem. -/
theorem interconnectedTrajectory_zero_delta [AddCommGroup ES] [Module ℝ ES]
    (S : ES → EF → ES) (F : ES → EF → EF) (x₀ : ES) (z₀ : EF) (t : ℕ) :
    interconnectedTrajectory 0 S F x₀ z₀ t = (x₀, boundaryLayerTrajectory F x₀ z₀ t) := by
  induction t with
  | zero => rfl
  | succ _ ih => simp [ih]

/-- Trajectory $t \mapsto x_t$ of the reduced slow system $x_{t+1} = x_t + \mathcal{R}(x_t)$. -/
def reducedTrajectory [Add ES] (R : ES → ES) (x₀ : ES) : ℕ → ES
  | 0 => x₀
  | t + 1 => reducedTrajectory R x₀ t + R (reducedTrajectory R x₀ t)

/-- Expresses `reducedTrajectory` as iteration of $x \mapsto x + \mathcal{R}(x)$. -/
theorem reducedTrajectory_eq_iterate [Add ES] (R : ES → ES) (x₀ : ES) (t : ℕ) :
    reducedTrajectory R x₀ t = (fun x ↦ x + R x)^[t] x₀ := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[simp, grind =] theorem reducedTrajectory_zero [Add ES] (R : ES → ES) (x₀ : ES) :
    reducedTrajectory R x₀ 0 = x₀ := rfl
@[simp, grind =] theorem reducedTrajectory_succ [Add ES] (R : ES → ES) (x₀ : ES) (t : ℕ) :
    reducedTrajectory R x₀ (t + 1) =
      reducedTrajectory R x₀ t + R (reducedTrajectory R x₀ t) := rfl

/-- Fixed-point set $X_{\mathrm{fix}} = \{x \in X \mid \mathcal{R}(x) = 0\}$ of the reduced
dynamics $x \mapsto x + \mathcal{R}(x)$ within $X$. -/
def reducedFixedSet [Zero ES] (X : Set ES) (R : ES → ES) : Set ES := {x ∈ X | R x = 0}

/-- Definitional unfolding of `reducedFixedSet`. -/
theorem reducedFixedSet_def [Zero ES] (X : Set ES) (R : ES → ES) :
    reducedFixedSet X R = {x ∈ X | R x = 0} := rfl

@[simp, grind =] theorem mem_reducedFixedSet_iff [Zero ES] {X : Set ES} {R : ES → ES} {x : ES} :
    x ∈ reducedFixedSet X R ↔ x ∈ X ∧ R x = 0 := Iff.rfl

/-- Characterization of `reducedFixedSet` as fixed points of $x \mapsto x + \mathcal{R}(x)$ in
$X$. -/
theorem mem_reducedFixedSet_iff_add_eq [AddCommGroup ES] {X : Set ES} {R : ES → ES} {x : ES} :
    x ∈ reducedFixedSet X R ↔ x ∈ X ∧ x + R x = x := by simp [add_eq_left]

end Dynamics

/-! ### Standing Deterministic Assumptions -/

section StandingAssumptions

variable {ES EF : Type*}

section ForwardInvariantSection

variable [TopologicalSpace ES] [Add ES] [SMul ℝ ES] [TopologicalSpace EF]

/-- Forward invariance of closed state sets $X$ and $Z$ under the slow-fast update for all
timescale parameters $\delta \in [0, 1]$. -/
structure ForwardInvariant (X : Set ES) (Z : Set EF) (S : ES → EF → ES)
    (F : ES → EF → EF) : Prop where
  /-- Closedness of the slow invariant set $X$. -/
  isClosed_slow : IsClosed X
  /-- Closedness of the fast invariant set $Z$. -/
  isClosed_fast : IsClosed Z
  /-- Forward invariance of $X$ under $x + \delta \mathcal{S}(x, z)$ for $\delta \in [0, 1]$. -/
  slow_mem : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃δ : ℝ⦄, δ ∈ Icc (0 : ℝ) 1 →
    x + δ • S x z ∈ X
  /-- Forward invariance of $Z$ under $\mathcal{F}(x, z)$. -/
  fast_mem : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → F x z ∈ Z

/-- Equivalence unfolding `ForwardInvariant` into its four constituent conditions. -/
theorem forwardInvariant_iff {X : Set ES} {Z : Set EF} {S : ES → EF → ES} {F : ES → EF → EF} :
    ForwardInvariant X Z S F ↔
      IsClosed X ∧ IsClosed Z ∧
        (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃δ : ℝ⦄, δ ∈ Icc (0 : ℝ) 1 →
          x + δ • S x z ∈ X) ∧
        (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → F x z ∈ Z) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Unconstrained spaces $X = \mathrm{univ}$ and $Z = \mathrm{univ}$ satisfy `ForwardInvariant`. -/
theorem forwardInvariant_univ (S : ES → EF → ES) (F : ES → EF → EF) :
    ForwardInvariant (univ : Set ES) (univ : Set EF) S F :=
  ⟨isClosed_univ, isClosed_univ, fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- Under `ForwardInvariant`, every interconnected trajectory starting in $X \times Z$ with
$\delta \in [0, 1]$ remains in $X \times Z$ for all $t \in \mathbb{N}$. -/
theorem ForwardInvariant.interconnectedTrajectory_mem {X : Set ES} {Z : Set EF}
    {S : ES → EF → ES} {F : ES → EF → EF} (hInv : ForwardInvariant X Z S F)
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (t : ℕ) :
    (interconnectedTrajectory δ S F x₀ z₀ t).1 ∈ X ∧
      (interconnectedTrajectory δ S F x₀ z₀ t).2 ∈ Z := by
  induction t with
  | zero => exact ⟨hx₀, hz₀⟩
  | succ _ ih => exact ⟨hInv.slow_mem ih.1 ih.2 hδ, hInv.fast_mem ih.1 ih.2⟩

/-- Under `ForwardInvariant`, the boundary-layer trajectory for frozen $x \in X$ stays in $Z$. -/
theorem ForwardInvariant.boundaryLayerTrajectory_mem {X : Set ES} {Z : Set EF}
    {S : ES → EF → ES} {F : ES → EF → EF} (hInv : ForwardInvariant X Z S F)
    {x : ES} (hx : x ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) (t : ℕ) :
    boundaryLayerTrajectory F x z₀ t ∈ Z := by
  induction t with
  | zero => exact hz₀
  | succ _ ih => exact hInv.fast_mem hx ih

end ForwardInvariantSection

/-- Existence of a nonempty closed fixed-point manifold $Z_{\mathrm{FIX}}(x) \subseteq Z$ for the
fast operator $\mathcal{F}(x, \cdot)$ varying $L_{\mathrm{FIX}}$-Lipschitz continuously with
$x \in X$. -/
structure FastFixedPointManifold [PseudoMetricSpace ES] [PseudoMetricSpace EF]
    (X : Set ES) (Z : Set EF) (F : ES → EF → EF) (Zeq : ES → Set EF) (Lfix : ℝ) : Prop where
  /-- Inclusion $Z_{\mathrm{FIX}}(x) \subseteq Z$ for every $x \in X$. -/
  subset_fast : ∀ ⦃x : ES⦄, x ∈ X → Zeq x ⊆ Z
  /-- Nonemptiness of $Z_{\mathrm{FIX}}(x)$ for every $x \in X$. -/
  nonempty : ∀ ⦃x : ES⦄, x ∈ X → (Zeq x).Nonempty
  /-- Closedness of $Z_{\mathrm{FIX}}(x)$ for every $x \in X$. -/
  isClosed : ∀ ⦃x : ES⦄, x ∈ X → IsClosed (Zeq x)
  /-- Every $\bar{z} \in Z_{\mathrm{FIX}}(x)$ is a fixed point of $\mathcal{F}(x, \cdot)$. -/
  fixed_pt : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Zeq x → F x z = z
  /-- Strict positivity of the Lipschitz sensitivity constant $L_{\mathrm{FIX}} > 0$. -/
  Lfix_pos : 0 < Lfix
  /-- Lipschitz variation bound $d_F(z, Z_{\mathrm{FIX}}(x')) \le L_{\mathrm{FIX}} d_S(x, x')$. -/
  infDist_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X → ∀ ⦃z : EF⦄, z ∈ Zeq x →
    Metric.infDist z (Zeq x') ≤ Lfix * dist x x'

/-- Equivalence unfolding `FastFixedPointManifold` into its constituent hypotheses. -/
theorem fastFixedPointManifold_iff [PseudoMetricSpace ES] [PseudoMetricSpace EF]
    {X : Set ES} {Z : Set EF} {F : ES → EF → EF} {Zeq : ES → Set EF} {Lfix : ℝ} :
    FastFixedPointManifold X Z F Zeq Lfix ↔
      (∀ ⦃x : ES⦄, x ∈ X → Zeq x ⊆ Z) ∧ (∀ ⦃x : ES⦄, x ∈ X → (Zeq x).Nonempty) ∧
      (∀ ⦃x : ES⦄, x ∈ X → IsClosed (Zeq x)) ∧
      (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Zeq x → F x z = z) ∧ 0 < Lfix ∧
      (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X → ∀ ⦃z : EF⦄, z ∈ Zeq x →
        Metric.infDist z (Zeq x') ≤ Lfix * dist x x') :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- In a proper metric space, the infimum distance from any $z$ to $Z_{\mathrm{FIX}}(x)$ is
attained at a point $\bar{z} \in Z_{\mathrm{FIX}}(x)$. -/
theorem FastFixedPointManifold.exists_dist_eq_infDist [PseudoMetricSpace ES] [MetricSpace EF]
    [ProperSpace EF] {X : Set ES} {Z : Set EF} {F : ES → EF → EF} {Zeq : ES → Set EF} {Lfix : ℝ}
    (hFix : FastFixedPointManifold X Z F Zeq Lfix) {x : ES} (hx : x ∈ X) (z : EF) :
    ∃ zBar ∈ Zeq x, dist z zBar = Metric.infDist z (Zeq x) := by
  obtain ⟨zBar, hzBar, hdist⟩ := (hFix.isClosed hx).exists_infDist_eq_dist (hFix.nonempty hx) z
  exact ⟨zBar, hzBar, hdist.symm⟩

/-- Uniform paracontraction of the fast operator $\mathcal{F}(x, \cdot)$ toward the equilibrium
manifold $Z_{\mathrm{FIX}}(x)$ with contraction factor $c_F \in (0, 1)$. -/
structure FastParacontractive [PseudoMetricSpace EF]
    (X : Set ES) (Z : Set EF) (F : ES → EF → EF) (Zeq : ES → Set EF) (cF : ℝ) : Prop where
  /-- Membership of the fast contraction factor $c_F \in (0, 1)$. -/
  cF_mem : cF ∈ Ioo (0 : ℝ) 1
  /-- Point-to-set contraction $d_F(\mathcal{F}(x, z), Z_{\mathrm{FIX}}(x)) \le
  c_F d_F(z, Z_{\mathrm{FIX}}(x))$ for all $(x, z) \in X \times Z$. -/
  infDist_map_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
    Metric.infDist (F x z) (Zeq x) ≤ cF * Metric.infDist z (Zeq x)

/-- Equivalence unfolding `FastParacontractive`. -/
theorem fastParacontractive_iff [PseudoMetricSpace EF]
    {X : Set ES} {Z : Set EF} {F : ES → EF → EF} {Zeq : ES → Set EF} {cF : ℝ} :
    FastParacontractive X Z F Zeq cF ↔
      cF ∈ Ioo (0 : ℝ) 1 ∧ ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
        Metric.infDist (F x z) (Zeq x) ≤ cF * Metric.infDist z (Zeq x) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- When $Z_{\mathrm{FIX}}(x) = \{z_{\mathrm{FIX}}(x)\}$ is a singleton for every $x \in X$,
paracontractivity reduces to contraction toward $z_{\mathrm{FIX}}(x)$. -/
theorem fastParacontractive_singleton_iff [PseudoMetricSpace EF]
    {X : Set ES} {Z : Set EF} {F : ES → EF → EF} {zeq : ES → EF} {cF : ℝ} :
    FastParacontractive X Z F (fun x ↦ {zeq x}) cF ↔
      cF ∈ Ioo (0 : ℝ) 1 ∧
      ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → dist (F x z) (zeq x) ≤ cF * dist z (zeq x) := by
  simp [fastParacontractive_iff]

/-- Geometric decay of the boundary-layer trajectory toward $Z_{\mathrm{FIX}}(x)$. -/
theorem FastParacontractive.infDist_boundaryLayerTrajectory_le [TopologicalSpace ES] [Add ES]
    [SMul ℝ ES] [PseudoMetricSpace EF] {X : Set ES} {Z : Set EF} {S : ES → EF → ES}
    {F : ES → EF → EF} {Zeq : ES → Set EF} {cF : ℝ}
    (hPara : FastParacontractive X Z F Zeq cF) (hInv : ForwardInvariant X Z S F)
    {x : ES} (hx : x ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) (t : ℕ) :
    Metric.infDist (boundaryLayerTrajectory F x z₀ t) (Zeq x) ≤
      cF ^ t * Metric.infDist z₀ (Zeq x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc Metric.infDist (boundaryLayerTrajectory F x z₀ (t + 1)) (Zeq x)
        ≤ cF * Metric.infDist (boundaryLayerTrajectory F x z₀ t) (Zeq x) :=
          hPara.infDist_map_le hx (hInv.boundaryLayerTrajectory_mem hx hz₀ t)
      _ ≤ cF * (cF ^ t * Metric.infDist z₀ (Zeq x)) :=
          mul_le_mul_of_nonneg_left ih hPara.cF_mem.1.le
      _ = cF ^ (t + 1) * Metric.infDist z₀ (Zeq x) := by rw [pow_succ', mul_assoc]

/-- Agreement of the reduced operator $\mathcal{R}$ with $\mathcal{S}(x, z)$ whenever
$(x, z) \in X \times Z$ satisfies $z \in Z_{\mathrm{FIX}}(x)$. -/
def IsReducedOperator (X : Set ES) (Z : Set EF) (S : ES → EF → ES) (Zeq : ES → Set EF)
    (R : ES → ES) : Prop :=
  ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → z ∈ Zeq x → R x = S x z

/-- Definitional unfolding of `IsReducedOperator`. -/
theorem isReducedOperator_def (X : Set ES) (Z : Set EF) (S : ES → EF → ES) (Zeq : ES → Set EF)
    (R : ES → ES) :
    IsReducedOperator X Z S Zeq R =
      ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → z ∈ Zeq x → R x = S x z := rfl

@[simp, grind =]
theorem isReducedOperator_iff {X : Set ES} {Z : Set EF} {S : ES → EF → ES} {Zeq : ES → Set EF}
    {R : ES → ES} :
    IsReducedOperator X Z S Zeq R ↔
      ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → z ∈ Zeq x → R x = S x z := Iff.rfl

/-- Constructor for `IsReducedOperator` when $\mathcal{R}(x) = \mathcal{S}(x, z)$ holds for all
$x \in X$ and $z \in Z_{\mathrm{FIX}}(x)$. -/
theorem IsReducedOperator.of_forall_mem {X : Set ES} {Z : Set EF} {S : ES → EF → ES}
    {Zeq : ES → Set EF} {R : ES → ES}
    (h : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Zeq x → R x = S x z) :
    IsReducedOperator X Z S Zeq R := fun _ hx _ _ hz ↦ h hx hz

section ReducedInvariance

variable [PseudoMetricSpace ES] [PseudoMetricSpace EF]
  {X : Set ES} {Z : Set EF} {S : ES → EF → ES} {F : ES → EF → EF}
  {Zeq : ES → Set EF} {R : ES → ES} {Lfix : ℝ}

/-- Under `FastFixedPointManifold`, `IsReducedOperator` yields $\mathcal{R}(x) = \mathcal{S}(x, z)$
for every $x \in X$ and $z \in Z_{\mathrm{FIX}}(x)$. -/
theorem IsReducedOperator.eq_of_mem (hRed : IsReducedOperator X Z S Zeq R)
    (hFix : FastFixedPointManifold X Z F Zeq Lfix) {x : ES} (hx : x ∈ X) {z : EF}
    (hz : z ∈ Zeq x) : R x = S x z :=
  hRed hx (hFix.subset_fast hx hz) hz

/-- Forward invariance of $X$ under $x \mapsto x + \delta \mathcal{R}(x)$ for $\delta \in [0, 1]$.
-/
theorem ForwardInvariant.add_smul_reduced_mem [Add ES] [SMul ℝ ES]
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) {x : ES} (hx : x ∈ X) {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) : x + δ • R x ∈ X := by
  obtain ⟨z, hz⟩ := hFix.nonempty hx
  rw [hRed.eq_of_mem hFix hx hz]
  exact hInv.slow_mem hx (hFix.subset_fast hx hz) hδ

/-- Forward invariance of $X$ under the unit-step reduced update $x \mapsto x + \mathcal{R}(x)$. -/
theorem ForwardInvariant.add_reduced_mem [AddCommGroup ES] [Module ℝ ES]
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) {x : ES} (hx : x ∈ X) : x + R x ∈ X := by
  simpa using hInv.add_smul_reduced_mem hFix hRed hx (right_mem_Icc.mpr zero_le_one)

/-- Forward invariance of $X$ along the reduced trajectory $x_{t+1} = x_t + \mathcal{R}(x_t)$. -/
theorem ForwardInvariant.reducedTrajectory_mem [AddCommGroup ES] [Module ℝ ES]
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) {x₀ : ES} (hx₀ : x₀ ∈ X) (t : ℕ) :
    reducedTrajectory R x₀ t ∈ X := by
  induction t with
  | zero => exact hx₀
  | succ _ ih => exact hInv.add_reduced_mem hFix hRed ih

end ReducedInvariance

section LipschitzSection

variable [SeminormedAddCommGroup ES] [SeminormedAddCommGroup EF]

/-- Lipschitz continuity of $\mathcal{S}(x, \cdot)$ in the fast state with constant
$L_{\mathcal{S}} > 0$ and of $\mathcal{R}$ in the slow state with constant $L_{\mathcal{R}} > 0$. -/
structure InterconnectionLipschitz (X : Set ES) (Z : Set EF) (S : ES → EF → ES)
    (R : ES → ES) (LS LR : ℝ) : Prop where
  /-- Strict positivity of the slow-fast coupling Lipschitz constant $L_{\mathcal{S}} > 0$. -/
  LS_pos : 0 < LS
  /-- Strict positivity of the reduced operator Lipschitz constant $L_{\mathcal{R}} > 0$. -/
  LR_pos : 0 < LR
  /-- Lipschitz bound $\|\mathcal{S}(x, z) - \mathcal{S}(x, z')\|_S \le L_{\mathcal{S}}
  \|z - z'\|_F$ for all $x \in X$ and $z, z' \in Z$. -/
  norm_slow_sub_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃z' : EF⦄, z' ∈ Z →
    ‖S x z - S x z'‖ ≤ LS * ‖z - z'‖
  /-- Lipschitz bound $\|\mathcal{R}(x) - \mathcal{R}(x')\|_S \le L_{\mathcal{R}} \|x - x'\|_S$
  for all $x, x' \in X$. -/
  norm_reduced_sub_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X →
    ‖R x - R x'‖ ≤ LR * ‖x - x'‖

/-- Equivalence unfolding `InterconnectionLipschitz`. -/
theorem interconnectionLipschitz_iff {X : Set ES} {Z : Set EF} {S : ES → EF → ES} {R : ES → ES}
    {LS LR : ℝ} :
    InterconnectionLipschitz X Z S R LS LR ↔
      0 < LS ∧ 0 < LR ∧
      (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃z' : EF⦄, z' ∈ Z →
        ‖S x z - S x z'‖ ≤ LS * ‖z - z'‖) ∧
      (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X → ‖R x - R x'‖ ≤ LR * ‖x - x'‖) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Metric-distance form of the fast-argument Lipschitz bound on $\mathcal{S}$. -/
theorem InterconnectionLipschitz.dist_slow_le {X : Set ES} {Z : Set EF} {S : ES → EF → ES}
    {R : ES → ES} {LS LR : ℝ} (hLip : InterconnectionLipschitz X Z S R LS LR)
    {x : ES} (hx : x ∈ X) {z : EF} (hz : z ∈ Z) {z' : EF} (hz' : z' ∈ Z) :
    dist (S x z) (S x z') ≤ LS * dist z z' := by
  simpa [dist_eq_norm] using hLip.norm_slow_sub_le hx hz hz'

/-- Metric-distance form of the Lipschitz bound on $\mathcal{R}$. -/
theorem InterconnectionLipschitz.dist_reduced_le {X : Set ES} {Z : Set EF} {S : ES → EF → ES}
    {R : ES → ES} {LS LR : ℝ} (hLip : InterconnectionLipschitz X Z S R LS LR)
    {x : ES} (hx : x ∈ X) {x' : ES} (hx' : x' ∈ X) :
    dist (R x) (R x') ≤ LR * dist x x' := by
  simpa [dist_eq_norm] using hLip.norm_reduced_sub_le hx hx'

end LipschitzSection

end StandingAssumptions

/-! ### Contractive Reduced Dynamics and Unique Equilibrium -/

section ReducedContractiveSection

variable {ES EF : Type*}

/-- Contractivity of the reduced update operator $x \mapsto x + \mathcal{R}(x)$ on $X$ with
contraction margin $c_S \in (0, 1)$. -/
structure ReducedContractive [PseudoMetricSpace ES] [Add ES]
    (X : Set ES) (R : ES → ES) (cS : ℝ) : Prop where
  /-- Membership of the slow contraction margin $c_S \in (0, 1)$. -/
  cS_mem : cS ∈ Ioo (0 : ℝ) 1
  /-- Contraction bound $d_S(x + \mathcal{R}(x), x' + \mathcal{R}(x')) \le (1 - c_S) d_S(x, x')$. -/
  dist_step_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X →
    dist (x + R x) (x' + R x') ≤ (1 - cS) * dist x x'

/-- Equivalence unfolding `ReducedContractive`. -/
theorem reducedContractive_iff [PseudoMetricSpace ES] [Add ES]
    {X : Set ES} {R : ES → ES} {cS : ℝ} :
    ReducedContractive X R cS ↔
      cS ∈ Ioo (0 : ℝ) 1 ∧ ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X →
        dist (x + R x) (x' + R x') ≤ (1 - cS) * dist x x' :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Canonical equilibrium candidate $x_\star$ of $x \mapsto x + \mathcal{R}(x)$ in $X$, selecting
an element $x \in X$ with $\mathcal{R}(x) = 0$ when one exists and $0$ otherwise. -/
noncomputable def reducedFixedPoint [Zero ES] (X : Set ES) (R : ES → ES) : ES :=
  @dite ES (∃ x ∈ X, R x = 0) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `reducedFixedPoint`. -/
theorem reducedFixedPoint_def [Zero ES] (X : Set ES) (R : ES → ES) :
    reducedFixedPoint X R =
      @dite ES (∃ x ∈ X, R x = 0) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Any two fixed points of a contractive reduced operator in $X$ coincide. -/
theorem ReducedContractive.eq_of_eq_zero [MetricSpace ES] [AddCommGroup ES]
    {X : Set ES} {R : ES → ES} {cS : ℝ} (hContr : ReducedContractive X R cS)
    {x₁ x₂ : ES} (hx₁ : x₁ ∈ X) (hR₁ : R x₁ = 0) (hx₂ : x₂ ∈ X) (hR₂ : R x₂ = 0) :
    x₁ = x₂ := by
  have hle := hContr.dist_step_le hx₁ hx₂
  rw [hR₁, hR₂, add_zero, add_zero] at hle
  have hcS : 0 < cS := hContr.cS_mem.1
  exact dist_le_zero.mp (by nlinarith)

section CompleteSpaceFixedPoint

variable [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES] [PseudoMetricSpace EF]
  {X : Set ES} {Z : Set EF} {S : ES → EF → ES} {F : ES → EF → EF}
  {Zeq : ES → Set EF} {R : ES → ES} {Lfix cS : ℝ}

/-- Banach fixed-point existence and uniqueness for $x \mapsto x + \mathcal{R}(x)$ on a nonempty
closed forward-invariant domain $X$. -/
theorem existsUnique_reducedFixedPoint
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) (hContr : ReducedContractive X R cS)
    (hXne : X.Nonempty) :
    ∃! xStar : ES, xStar ∈ X ∧ xStar + R xStar = xStar := by
  obtain ⟨x₀, hx₀⟩ := hXne
  have hMaps : MapsTo (fun x ↦ x + R x) X X := fun _ hx ↦ hInv.add_reduced_mem hFix hRed hx
  let K : NNReal := ⟨1 - cS, sub_nonneg.mpr hContr.cS_mem.2.le⟩
  have hK_lt : K < 1 := by change (1 - cS : ℝ) < 1; linarith [hContr.cS_mem.1]
  have hContract : ContractingWith K (hMaps.restrict (fun x ↦ x + R x) X X) :=
    ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u v ↦ hContr.dist_step_le u.2 v.2⟩
  obtain ⟨xStar, hxStar, hFixed, -, -⟩ :=
    hContract.exists_fixedPoint' hInv.isClosed_slow.isComplete hMaps hx₀ (edist_ne_top _ _)
  exact ⟨xStar, ⟨hxStar, hFixed⟩, fun _ ⟨hyX, hyFix⟩ ↦
    hContr.eq_of_eq_zero hyX (add_eq_left.mp hyFix) hxStar (add_eq_left.mp hFixed)⟩

/-- Membership `reducedFixedPoint X R ∈ X` when $X$ is nonempty. -/
theorem reducedFixedPoint_mem
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) (hContr : ReducedContractive X R cS)
    (hXne : X.Nonempty) : reducedFixedPoint X R ∈ X := by
  obtain ⟨xStar, ⟨hxStar, hFixed⟩, _⟩ := existsUnique_reducedFixedPoint hInv hFix hRed hContr hXne
  have hex : ∃ x ∈ X, R x = 0 := ⟨xStar, hxStar, add_eq_left.mp hFixed⟩
  unfold reducedFixedPoint; split_ifs; exact (Classical.choose_spec hex).1

/-- Equilibrium equation `R (reducedFixedPoint X R) = 0` when $X$ is nonempty. -/
theorem reducedFixedPoint_eq_zero
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) (hContr : ReducedContractive X R cS)
    (hXne : X.Nonempty) : R (reducedFixedPoint X R) = 0 := by
  obtain ⟨xStar, ⟨hxStar, hFixed⟩, _⟩ := existsUnique_reducedFixedPoint hInv hFix hRed hContr hXne
  have hex : ∃ x ∈ X, R x = 0 := ⟨xStar, hxStar, add_eq_left.mp hFixed⟩
  unfold reducedFixedPoint; split_ifs; exact (Classical.choose_spec hex).2

/-- Fixed-point equation `xStar + R xStar = xStar` for `reducedFixedPoint X R` when $X$ is
nonempty. -/
theorem add_reduced_reducedFixedPoint
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) (hContr : ReducedContractive X R cS)
    (hXne : X.Nonempty) :
    reducedFixedPoint X R + R (reducedFixedPoint X R) = reducedFixedPoint X R := by
  rw [reducedFixedPoint_eq_zero hInv hFix hRed hContr hXne, add_zero]

/-- Uniqueness: every $x \in X$ with $\mathcal{R}(x) = 0$ equals `reducedFixedPoint X R`. -/
theorem eq_reducedFixedPoint_of_mem_of_eq_zero
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) (hContr : ReducedContractive X R cS)
    {x : ES} (hx : x ∈ X) (hRx : R x = 0) : x = reducedFixedPoint X R :=
  hContr.eq_of_eq_zero hx hRx
    (reducedFixedPoint_mem hInv hFix hRed hContr ⟨x, hx⟩)
    (reducedFixedPoint_eq_zero hInv hFix hRed hContr ⟨x, hx⟩)

/-- Under `ReducedContractive` on nonempty $X$, `reducedFixedSet X R = {reducedFixedPoint X R}`. -/
theorem reducedFixedSet_eq_singleton
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) (hContr : ReducedContractive X R cS)
    (hXne : X.Nonempty) : reducedFixedSet X R = {reducedFixedPoint X R} := by
  ext x
  refine ⟨fun ⟨hx, hRx⟩ ↦ eq_reducedFixedPoint_of_mem_of_eq_zero hInv hFix hRed hContr hx hRx,
    fun hx ↦ ?_⟩
  rw [mem_singleton_iff.mp hx]
  exact ⟨reducedFixedPoint_mem hInv hFix hRed hContr hXne,
    reducedFixedPoint_eq_zero hInv hFix hRed hContr hXne⟩

/-- Linear contraction of the standalone reduced trajectory toward `reducedFixedPoint X R`. -/
theorem dist_reducedTrajectory_le
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) (hContr : ReducedContractive X R cS)
    {x₀ : ES} (hx₀ : x₀ ∈ X) (t : ℕ) :
    dist (reducedTrajectory R x₀ t) (reducedFixedPoint X R) ≤
      (1 - cS) ^ t * dist x₀ (reducedFixedPoint X R) := by
  have hxStar := reducedFixedPoint_mem hInv hFix hRed hContr ⟨x₀, hx₀⟩
  have hFixEq := add_reduced_reducedFixedPoint hInv hFix hRed hContr ⟨x₀, hx₀⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have hxt := hInv.reducedTrajectory_mem hFix hRed hx₀ t
    calc dist (reducedTrajectory R x₀ (t + 1)) (reducedFixedPoint X R)
        = dist (reducedTrajectory R x₀ t + R (reducedTrajectory R x₀ t))
            (reducedFixedPoint X R + R (reducedFixedPoint X R)) := by
              rw [reducedTrajectory_succ, hFixEq]
      _ ≤ (1 - cS) * dist (reducedTrajectory R x₀ t) (reducedFixedPoint X R) :=
          hContr.dist_step_le hxt hxStar
      _ ≤ (1 - cS) * ((1 - cS) ^ t * dist x₀ (reducedFixedPoint X R)) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hContr.cS_mem.2.le)
      _ = (1 - cS) ^ (t + 1) * dist x₀ (reducedFixedPoint X R) := by rw [pow_succ', mul_assoc]

end CompleteSpaceFixedPoint

end ReducedContractiveSection

/-! ### Admissible Timescale Bound and $2 \times 2$ Comparison Matrix Theory -/

section ComparisonMatrix

/-- Explicit upper bound $\bar{\delta} = \frac{c_S (1 - c_F)}{L_{\mathrm{FIX}} L_{\mathcal{S}}
(c_S + L_{\mathcal{R}})}$ on the admissible timescale separation parameter $\delta$. -/
noncomputable def timescaleBound (cS cF Lfix LS LR : ℝ) : ℝ :=
  cS * (1 - cF) / (Lfix * LS * (cS + LR))

/-- Definitional unfolding of `timescaleBound`. -/
theorem timescaleBound_def (cS cF Lfix LS LR : ℝ) :
    timescaleBound cS cF Lfix LS LR = cS * (1 - cF) / (Lfix * LS * (cS + LR)) := rfl

/-- Strict positivity of `timescaleBound` when $c_S > 0$, $c_F < 1$, and Lipschitz gains $> 0$. -/
theorem timescaleBound_pos {cS cF Lfix LS LR : ℝ} (hcS : 0 < cS) (hcF : cF < 1)
    (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR) :
    0 < timescaleBound cS cF Lfix LS LR := by
  have : 0 < 1 - cF := sub_pos.mpr hcF
  unfold timescaleBound; positivity

/-- Increasing $L_{\mathrm{FIX}}$ decreases `timescaleBound`. -/
theorem timescaleBound_antitone_Lfix {cS cF Lfix₁ Lfix₂ LS LR : ℝ}
    (hcS : 0 ≤ cS) (hcF : cF ≤ 1) (hLfix₁ : 0 < Lfix₁) (hLfix : Lfix₁ ≤ Lfix₂)
    (hLS : 0 < LS) (hLR : 0 < LR) :
    timescaleBound cS cF Lfix₂ LS LR ≤ timescaleBound cS cF Lfix₁ LS LR := by
  have : 0 ≤ cS * (1 - cF) := mul_nonneg hcS (sub_nonneg.mpr hcF)
  unfold timescaleBound; gcongr

/-- Increasing $L_{\mathcal{S}}$ decreases `timescaleBound`. -/
theorem timescaleBound_antitone_LS {cS cF Lfix LS₁ LS₂ LR : ℝ}
    (hcS : 0 ≤ cS) (hcF : cF ≤ 1) (hLfix : 0 < Lfix) (hLS₁ : 0 < LS₁) (hLS : LS₁ ≤ LS₂)
    (hLR : 0 < LR) :
    timescaleBound cS cF Lfix LS₂ LR ≤ timescaleBound cS cF Lfix LS₁ LR := by
  have : 0 ≤ cS * (1 - cF) := mul_nonneg hcS (sub_nonneg.mpr hcF)
  unfold timescaleBound; gcongr

/-- Increasing $L_{\mathcal{R}}$ decreases `timescaleBound`. -/
theorem timescaleBound_antitone_LR {cS cF Lfix LS LR₁ LR₂ : ℝ}
    (hcS : 0 ≤ cS) (hcF : cF ≤ 1) (hLfix : 0 < Lfix) (hLS : 0 < LS)
    (hLR₁ : 0 < LR₁) (hLR : LR₁ ≤ LR₂) :
    timescaleBound cS cF Lfix LS LR₂ ≤ timescaleBound cS cF Lfix LS LR₁ := by
  have : 0 ≤ cS * (1 - cF) := mul_nonneg hcS (sub_nonneg.mpr hcF)
  unfold timescaleBound; gcongr

/-- Larger fast contraction margin $1 - c_F$ (smaller $c_F$) increases `timescaleBound`. -/
theorem timescaleBound_antitone_cF {cS cF₁ cF₂ Lfix LS LR : ℝ}
    (hcS : 0 ≤ cS) (hcF : cF₁ ≤ cF₂) (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR) :
    timescaleBound cS cF₂ Lfix LS LR ≤ timescaleBound cS cF₁ Lfix LS LR := by
  unfold timescaleBound; gcongr

/-- Larger reduced contraction margin $c_S$ increases `timescaleBound`. -/
theorem timescaleBound_monotone_cS {cS₁ cS₂ cF Lfix LS LR : ℝ}
    (hcS₁ : 0 ≤ cS₁) (hcS : cS₁ ≤ cS₂) (hcF : cF ≤ 1)
    (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR) :
    timescaleBound cS₁ cF Lfix LS LR ≤ timescaleBound cS₂ cF Lfix LS LR := by
  have hcS₂ : 0 ≤ cS₂ := hcS₁.trans hcS
  have hd₁ : 0 < Lfix * LS * (cS₁ + LR) := by positivity
  have hd₂ : 0 < Lfix * LS * (cS₂ + LR) := by positivity
  have hcf0 : 0 ≤ 1 - cF := sub_nonneg.mpr hcF
  unfold timescaleBound
  rw [div_le_div_iff₀ hd₁ hd₂]
  nlinarith [show 0 ≤ (1 - cF) * Lfix * LS * LR * (cS₂ - cS₁) by positivity]

/-- Nonnegative $2 \times 2$ comparison matrix
$M(\delta) = \begin{bmatrix} 1 - \delta c_S & \delta L_{\mathcal{S}} \\
\delta L_{\mathrm{FIX}} L_{\mathcal{R}} & c_F + \delta L_{\mathrm{FIX}} L_{\mathcal{S}}
\end{bmatrix}$. -/
def comparisonMatrix (δ cS cF Lfix LS LR : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - δ * cS, δ * LS], ![δ * Lfix * LR, cF + δ * Lfix * LS]]

/-- Definitional unfolding of `comparisonMatrix`. -/
theorem comparisonMatrix_def (δ cS cF Lfix LS LR : ℝ) :
    comparisonMatrix δ cS cF Lfix LS LR =
      Matrix.of ![![1 - δ * cS, δ * LS], ![δ * Lfix * LR, cF + δ * Lfix * LS]] := rfl

@[simp, grind =] theorem comparisonMatrix_zero_zero (δ cS cF Lfix LS LR : ℝ) :
    comparisonMatrix δ cS cF Lfix LS LR 0 0 = 1 - δ * cS := rfl
@[simp, grind =] theorem comparisonMatrix_zero_one (δ cS cF Lfix LS LR : ℝ) :
    comparisonMatrix δ cS cF Lfix LS LR 0 1 = δ * LS := rfl
@[simp, grind =] theorem comparisonMatrix_one_zero (δ cS cF Lfix LS LR : ℝ) :
    comparisonMatrix δ cS cF Lfix LS LR 1 0 = δ * Lfix * LR := rfl
@[simp, grind =] theorem comparisonMatrix_one_one (δ cS cF Lfix LS LR : ℝ) :
    comparisonMatrix δ cS cF Lfix LS LR 1 1 = cF + δ * Lfix * LS := rfl

/-- Entrywise nonnegativity of `comparisonMatrix` when $\delta \in [0, 1]$, $c_S \in (0, 1)$,
$c_F \in (0, 1)$, and $L_{\mathrm{FIX}}, L_{\mathcal{S}}, L_{\mathcal{R}} > 0$. -/
theorem comparisonMatrix_nonneg {δ cS cF Lfix LS LR : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hcS : cS ∈ Ioo (0 : ℝ) 1) (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR) (i j : Fin 2) :
    0 ≤ comparisonMatrix δ cS cF Lfix LS LR i j := by
  fin_cases i <;> fin_cases j
  · change 0 ≤ 1 - δ * cS; nlinarith [hδ.1, hδ.2, hcS.1, hcS.2]
  · change 0 ≤ δ * LS; exact mul_nonneg hδ.1 hLS.le
  · change 0 ≤ δ * Lfix * LR; exact mul_nonneg (mul_nonneg hδ.1 hLfix.le) hLR.le
  · change 0 ≤ cF + δ * Lfix * LS
    linarith [hcF.1, mul_nonneg (mul_nonneg hδ.1 hLfix.le) hLS.le]

/-- First leading principal minor $(I_2 - M(\delta))_{0, 0} = \delta c_S$. -/
theorem one_sub_comparisonMatrix_zero_zero (δ cS cF Lfix LS LR : ℝ) :
    (1 - comparisonMatrix δ cS cF Lfix LS LR) 0 0 = δ * cS := by simp

private lemma det_one_sub_comparisonMatrix_raw (δ cS cF Lfix LS LR : ℝ) :
    (1 - comparisonMatrix δ cS cF Lfix LS LR).det =
      (δ * cS) * (1 - cF - δ * Lfix * LS) - (δ * LS) * (δ * Lfix * LR) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Fin.isValue, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.one_apply_ne, one_ne_zero, comparisonMatrix_zero_zero,
    comparisonMatrix_one_one, comparisonMatrix_zero_one, comparisonMatrix_one_zero]; ring

/-- Exact determinant formula for $I_2 - M(\delta)$. -/
theorem det_one_sub_comparisonMatrix (δ cS cF Lfix LS LR : ℝ) :
    (1 - comparisonMatrix δ cS cF Lfix LS LR).det =
      δ * (cS * (1 - cF) - δ * (Lfix * LS * (cS + LR))) := by
  rw [det_one_sub_comparisonMatrix_raw]; ring

/-- Principal-minor positivity equivalence: for $\delta > 0$, $\det(I_2 - M(\delta)) > 0 \iff
\delta < \bar{\delta}$. -/
theorem det_one_sub_comparisonMatrix_pos_iff {δ cS cF Lfix LS LR : ℝ}
    (hδ : 0 < δ) (hcS : 0 < cS) (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR) :
    0 < (1 - comparisonMatrix δ cS cF Lfix LS LR).det ↔
      δ < timescaleBound cS cF Lfix LS LR := by
  have hdenom : 0 < Lfix * LS * (cS + LR) := by positivity
  rw [det_one_sub_comparisonMatrix, mul_pos_iff_of_pos_left hδ, sub_pos, timescaleBound_def,
    lt_div_iff₀ hdenom]

/-- Coordinatewise action of `comparisonMatrix` on `![u, v]` at index `0`. -/
@[simp, grind =] theorem comparisonMatrix_mulVec_zero (δ cS cF Lfix LS LR u v : ℝ) :
    (comparisonMatrix δ cS cF Lfix LS LR *ᵥ ![u, v]) 0 = (1 - δ * cS) * u + δ * LS * v := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Coordinatewise action of `comparisonMatrix` on `![u, v]` at index `1`. -/
@[simp, grind =] theorem comparisonMatrix_mulVec_one (δ cS cF Lfix LS LR u v : ℝ) :
    (comparisonMatrix δ cS cF Lfix LS LR *ᵥ ![u, v]) 1 =
      δ * Lfix * LR * u + (cF + δ * Lfix * LS) * v := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_fin_two_mono {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {u w : Fin 2 → ℝ} (huw : ∀ j, u j ≤ w j) (i : Fin 2) : (M *ᵥ u) i ≤ (M *ᵥ w) i := by
  change ∑ j : Fin 2, M i j * u j ≤ ∑ j : Fin 2, M i j * w j
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_le_add (mul_le_mul_of_nonneg_left (huw 0) (hM i 0))
    (mul_le_mul_of_nonneg_left (huw 1) (hM i 1))

private lemma nonneg_le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt; linarith [show b ^ 2 < a ^ 2 by nlinarith]

private lemma norm_toLp_fin_two_sq (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_fin_two_le_of_nonneg_le {u w : Fin 2 → ℝ}
    (hu : ∀ i, 0 ≤ u i) (huw : ∀ i, u i ≤ w i) : ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 w‖ := by
  refine nonneg_le_of_sq_le_sq (norm_nonneg _) ?_
  rw [norm_toLp_fin_two_sq, norm_toLp_fin_two_sq]
  nlinarith [hu 0, hu 1, huw 0, huw 1, (hu 0).trans (huw 0), (hu 1).trans (huw 1)]

/-- **Reusable $2 \times 2$ comparison-matrix linear convergence lemma**: whenever
$\delta \in (0, 1)$ satisfies $\delta < \bar{\delta}$, there exist $C > 0$ and $\rho \in (0, 1)$
such that every nonnegative sequence $e : \mathbb{N} \to \mathrm{Fin}\; 2 \to \mathbb{R}$
satisfying $e_{t+1} \le M(\delta) e_t$ decays as $\|e_t\|_2 \le C \rho^t \|e_0\|_2$. -/
theorem exists_linear_rate_of_comparisonMatrix {δ cS cF Lfix LS LR : ℝ}
    (hδ_pos : 0 < δ) (hδ_one : δ < 1) (hcS : cS ∈ Ioo (0 : ℝ) 1) (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR)
    (hδ_bound : δ < timescaleBound cS cF Lfix LS LR) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (e : ℕ → Fin 2 → ℝ),
      (∀ t i, 0 ≤ e t i) →
      (∀ t i, e (t + 1) i ≤ (comparisonMatrix δ cS cF Lfix LS LR *ᵥ e t) i) →
      ∀ t : ℕ, ‖WithLp.toLp 2 (e t)‖ ≤ C * ρ ^ t * ‖WithLp.toLp 2 (e 0)‖ := by
  let M := comparisonMatrix δ cS cF Lfix LS LR
  have hM_nonneg := comparisonMatrix_nonneg ⟨hδ_pos.le, hδ_one.le⟩ hcS hcF hLfix hLS hLR
  let a : ℝ := δ * cS; let b : ℝ := δ * LS
  let c : ℝ := δ * Lfix * LR; let d : ℝ := 1 - cF - δ * Lfix * LS
  have ha : 0 < a := mul_pos hδ_pos hcS.1
  have hb : 0 < b := mul_pos hδ_pos hLS
  have hc : 0 < c := mul_pos (mul_pos hδ_pos hLfix) hLR
  have hdet := (det_one_sub_comparisonMatrix_pos_iff hδ_pos hcS.1 hLfix hLS hLR).mpr hδ_bound
  have hdet_eq : (1 - M).det = a * d - b * c := det_one_sub_comparisonMatrix_raw δ cS cF Lfix LS LR
  have had_gt : b * c < a * d := by linarith
  have hd : 0 < d := pos_of_mul_pos_right (lt_trans (mul_pos hb hc) had_gt) ha.le
  let w : Fin 2 → ℝ := ![a * d + b * c, 2 * a * c]
  have hw0 : 0 < w 0 := by change 0 < a * d + b * c; positivity
  have hw1 : 0 < w 1 := by change 0 < 2 * a * c; positivity
  have hMw0_lt : (M *ᵥ w) 0 < w 0 := by
    have heq : (M *ᵥ w) 0 = w 0 - a * (a * d - b * c) := by
      change (comparisonMatrix δ cS cF Lfix LS LR *ᵥ ![a * d + b * c, 2 * a * c]) 0 =
        (a * d + b * c) - a * (a * d - b * c)
      rw [comparisonMatrix_mulVec_zero]; dsimp [a, b]; ring
    linarith [mul_pos ha (sub_pos.mpr had_gt)]
  have hMw1_lt : (M *ᵥ w) 1 < w 1 := by
    have heq : (M *ᵥ w) 1 = w 1 - c * (a * d - b * c) := by
      change (comparisonMatrix δ cS cF Lfix LS LR *ᵥ ![a * d + b * c, 2 * a * c]) 1 =
        2 * a * c - c * (a * d - b * c)
      rw [comparisonMatrix_mulVec_one]; dsimp [a, c, d]; ring
    linarith [mul_pos hc (sub_pos.mpr had_gt)]
  let ρ : ℝ := max (max ((M *ᵥ w) 0 / w 0) ((M *ᵥ w) 1 / w 1)) (1 / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ_lt : ρ < 1 :=
    max_lt (max_lt ((div_lt_one hw0).mpr hMw0_lt) ((div_lt_one hw1).mpr hMw1_lt)) (by norm_num)
  have hMw_le : ∀ i : Fin 2, (M *ᵥ w) i ≤ ρ * w i := fun i ↦ by
    fin_cases i
    · exact (div_le_iff₀ hw0).mp ((le_max_left _ _).trans (le_max_left _ _))
    · exact (div_le_iff₀ hw1).mp ((le_max_right _ _).trans (le_max_left _ _))
  let wmin : ℝ := min (w 0) (w 1)
  have hwmin_pos : 0 < wmin := lt_min hw0 hw1
  have hw_norm_pos : 0 < ‖WithLp.toLp 2 w‖ := norm_pos_iff.mpr fun h0 ↦ by
    linarith [show w 0 = 0 from congr_fun (congr_arg WithLp.ofLp h0) 0]
  let C : ℝ := ‖WithLp.toLp 2 w‖ / wmin
  refine ⟨C, div_pos hw_norm_pos hwmin_pos, ρ, ⟨hρ_pos, hρ_lt⟩, fun e he_nonneg he_step t ↦ ?_⟩
  let α₀ : ℝ := ‖WithLp.toLp 2 (e 0)‖ / wmin
  have hα₀_nonneg : 0 ≤ α₀ := div_nonneg (norm_nonneg _) hwmin_pos.le
  have hcoord : ∀ k : ℕ, ∀ i : Fin 2, e k i ≤ (α₀ * ρ ^ k) * w i := fun k ↦ by
    induction k with
    | zero =>
      intro i; rw [pow_zero, mul_one]
      have hi_le : e 0 i ≤ ‖WithLp.toLp 2 (e 0)‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (he_nonneg 0 i)] using
          PiLp.norm_apply_le (WithLp.toLp 2 (e 0)) i
      have hwmin_le : wmin ≤ w i := by
        fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]
      calc e 0 i ≤ ‖WithLp.toLp 2 (e 0)‖ := hi_le
        _ = α₀ * wmin := (div_mul_cancel₀ _ hwmin_pos.ne').symm
        _ ≤ α₀ * w i := mul_le_mul_of_nonneg_left hwmin_le hα₀_nonneg
    | succ k ih =>
      intro i
      have hαk : 0 ≤ α₀ * ρ ^ k := mul_nonneg hα₀_nonneg (pow_nonneg hρ_pos.le k)
      calc e (k + 1) i ≤ (M *ᵥ e k) i := he_step k i
        _ ≤ (M *ᵥ ((α₀ * ρ ^ k) • w)) i := mulVec_fin_two_mono hM_nonneg ih i
        _ = (α₀ * ρ ^ k) * (M *ᵥ w) i := by simp [Matrix.mulVec_smul]
        _ ≤ (α₀ * ρ ^ k) * (ρ * w i) := mul_le_mul_of_nonneg_left (hMw_le i) hαk
        _ = (α₀ * ρ ^ (k + 1)) * w i := by rw [pow_succ]; ring
  have hαt : 0 ≤ α₀ * ρ ^ t := mul_nonneg hα₀_nonneg (pow_nonneg hρ_pos.le t)
  have hlp := norm_toLp_fin_two_le_of_nonneg_le (he_nonneg t) fun i ↦ by simpa using hcoord t i
  have hsmul : ‖WithLp.toLp 2 ((α₀ * ρ ^ t) • w)‖ = C * ρ ^ t * ‖WithLp.toLp 2 (e 0)‖ := by
    change ‖(α₀ * ρ ^ t) • WithLp.toLp 2 w‖ = C * ρ ^ t * ‖WithLp.toLp 2 (e 0)‖
    rw [norm_smul, Real.norm_of_nonneg hαt]; dsimp [α₀, C]; ring
  exact hlp.trans_eq hsmul

/-- Scalar-pair corollary of `exists_linear_rate_of_comparisonMatrix` for $\delta \in
(0, \min\{\bar{\delta}, 1\})$. -/
theorem exists_linear_rate_of_coupled_bounds {δ cS cF Lfix LS LR : ℝ}
    (hcS : cS ∈ Ioo (0 : ℝ) 1) (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR)
    (hδ : δ ∈ Ioo 0 (min (timescaleBound cS cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (u v : ℕ → ℝ),
      (∀ t, 0 ≤ u t) → (∀ t, 0 ≤ v t) →
      (∀ t, u (t + 1) ≤ (1 - δ * cS) * u t + δ * LS * v t) →
      (∀ t, v (t + 1) ≤ δ * Lfix * LR * u t + (cF + δ * Lfix * LS) * v t) →
      ∀ t : ℕ, ‖WithLp.toLp 2 ![u t, v t]‖ ≤ C * ρ ^ t * ‖WithLp.toLp 2 ![u 0, v 0]‖ := by
  obtain ⟨hδ_bound, hδ_one⟩ := lt_min_iff.mp hδ.2
  obtain ⟨C, hC, ρ, hρ, hRate⟩ :=
    exists_linear_rate_of_comparisonMatrix hδ.1 hδ_one hcS hcF hLfix hLS hLR hδ_bound
  refine ⟨C, hC, ρ, hρ, fun u v hu0 hv0 hu_step hv_step t ↦ ?_⟩
  refine hRate (fun k ↦ ![u k, v k]) (fun k i ↦ by fin_cases i <;> simp [hu0 k, hv0 k])
    (fun k i ↦ ?_) t
  fin_cases i
  · simpa [comparisonMatrix_mulVec_zero] using hu_step k
  · simpa [comparisonMatrix_mulVec_one] using hv_step k

/-- **M-matrix Schur stability equivalence**: for $\delta \in (0, 1)$, $M(\delta)$ is Schur stable
if and only if $\delta < \bar{\delta}$. -/
theorem isSchurStable_comparisonMatrix_iff {δ cS cF Lfix LS LR : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hcS : cS ∈ Ioo (0 : ℝ) 1) (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR) :
    (comparisonMatrix δ cS cF Lfix LS LR).IsSchurStable ↔
      δ < timescaleBound cS cF Lfix LS LR := by
  let M := comparisonMatrix δ cS cF Lfix LS LR
  have hM_nonneg := comparisonMatrix_nonneg ⟨hδ.1.le, hδ.2.le⟩ hcS hcF hLfix hLS hLR
  refine ⟨fun hSchur ↦ ?_, fun hbound ↦ ?_⟩
  · by_contra hge
    have hdet_le : (1 - M).det ≤ 0 := by
      linarith [(det_one_sub_comparisonMatrix_pos_iff hδ.1 hcS.1 hLfix hLS hLR).not.mpr hge]
    let a : ℝ := δ * cS; let b : ℝ := δ * LS
    let c : ℝ := δ * Lfix * LR; let d : ℝ := 1 - cF - δ * Lfix * LS
    have hdet_eq : (1 - M).det = a * d - b * c :=
      det_one_sub_comparisonMatrix_raw δ cS cF Lfix LS LR
    have had_le : a * d ≤ b * c := by linarith
    have hb_pos : 0 < b := mul_pos hδ.1 hLS
    let v : Fin 2 → ℝ := ![b, a]
    have hv_step : ∀ i : Fin 2, v i ≤ (M *ᵥ v) i := fun i ↦ by
      fin_cases i
      · change b ≤ (comparisonMatrix δ cS cF Lfix LS LR *ᵥ ![b, a]) 0
        rw [comparisonMatrix_mulVec_zero]; dsimp [a, b]; ring_nf; exact le_rfl
      · change a ≤ (comparisonMatrix δ cS cF Lfix LS LR *ᵥ ![b, a]) 1
        rw [comparisonMatrix_mulVec_one]; dsimp [a, b, c, d] at had_le ⊢; linarith
    have hv_pow : ∀ k : ℕ, ∀ i : Fin 2, v i ≤ ((M ^ k) *ᵥ v) i := fun k ↦ by
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i; rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact (hv_step i).trans (mulVec_fin_two_mono hM_nonneg ih i)
    have hlim_mat : Tendsto (fun k : ℕ ↦ M ^ k) atTop (𝓝 0) := Matrix.isSchurStable_iff.mp hSchur
    have hcont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ (A *ᵥ v) 0) := by fun_prop
    have hlim0 := (hcont.tendsto 0).comp hlim_mat
    simp only [Function.comp_def, Matrix.zero_mulVec, Pi.zero_apply] at hlim0
    have hb_le : v 0 ≤ 0 := ge_of_tendsto hlim0 (Eventually.of_forall fun k ↦ hv_pow k 0)
    change b ≤ 0 at hb_le; linarith
  · obtain ⟨C, hC, ρ, hρ, hRate⟩ :=
      exists_linear_rate_of_comparisonMatrix hδ.1 hδ.2 hcS hcF hLfix hLS hLR hbound
    rw [Matrix.isSchurStable_iff_exists_mulVec_norm_bound]
    refine ⟨C, hC, ρ, hρ, fun k x ↦ ?_⟩
    let absVec : Fin 2 → ℝ := fun i ↦ |x i|
    have habs_pow : ∀ t : ℕ, ∀ i : Fin 2, |((M ^ t) *ᵥ x) i| ≤ ((M ^ t) *ᵥ absVec) i := fun t ↦ by
      induction t with
      | zero => intro i; simp [absVec]
      | succ t ih =>
        intro i; rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        let y : Fin 2 → ℝ := (M ^ t) *ᵥ x
        have hy : |(M *ᵥ y) i| ≤ (M *ᵥ fun j ↦ |y j|) i := by
          change |∑ j : Fin 2, M i j * y j| ≤ ∑ j : Fin 2, M i j * |y j|
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          calc |M i 0 * y 0 + M i 1 * y 1|
              ≤ |M i 0 * y 0| + |M i 1 * y 1| := abs_add_le _ _
            _ = M i 0 * |y 0| + M i 1 * |y 1| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hM_nonneg i 0), abs_of_nonneg (hM_nonneg i 1)]
        exact hy.trans (mulVec_fin_two_mono hM_nonneg ih i)
    have he_nonneg : ∀ t i, 0 ≤ ((M ^ t) *ᵥ absVec) i := fun t i ↦
      (abs_nonneg _).trans (habs_pow t i)
    have he_step : ∀ t i, ((M ^ (t + 1)) *ᵥ absVec) i ≤ (M *ᵥ ((M ^ t) *ᵥ absVec)) i := fun t i ↦ by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hnorm_abs : ‖WithLp.toLp 2 absVec‖ = ‖WithLp.toLp 2 x‖ := by
      refine le_antisymm
        (nonneg_le_of_sq_le_sq (norm_nonneg _) ?_) (nonneg_le_of_sq_le_sq (norm_nonneg _) ?_) <;>
        (rw [norm_toLp_fin_two_sq, norm_toLp_fin_two_sq]; simp [absVec, sq_abs])
    have h1 : ‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (fun i ↦ |((M ^ k) *ᵥ x) i|)‖ :=
      nonneg_le_of_sq_le_sq (norm_nonneg _) (by
        rw [norm_toLp_fin_two_sq, norm_toLp_fin_two_sq]; simp [sq_abs])
    have h2 := norm_toLp_fin_two_le_of_nonneg_le (fun i ↦ abs_nonneg _) (habs_pow k)
    have h3 := hRate (fun t ↦ (M ^ t) *ᵥ absVec) he_nonneg he_step k
    simp only [pow_zero, Matrix.one_mulVec, hnorm_abs] at h3
    exact (h1.trans h2).trans h3

/-- Spectral characterization of the timescale bound: all complex eigenvalues of $M(\delta)$ have
modulus strictly less than $1$ if and only if $\delta < \bar{\delta}$. -/
theorem forall_mem_spectrum_comparisonMatrix_norm_lt_one_iff {δ cS cF Lfix LS LR : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hcS : cS ∈ Ioo (0 : ℝ) 1) (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR) :
    (∀ μ ∈ spectrum ℂ ((comparisonMatrix δ cS cF Lfix LS LR).map Complex.ofRealHom), ‖μ‖ < 1) ↔
      δ < timescaleBound cS cF Lfix LS LR :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.symm.trans
    (isSchurStable_comparisonMatrix_iff hδ hcS hcF hLfix hLS hLR)

end ComparisonMatrix

/-! ### One-Step Error Evolution and Main Contractive Timescale Separation Theorem -/

section ContractiveTheorem

variable {ES EF : Type*}
  [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
  [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
  {X : Set ES} {Z : Set EF} {S : ES → EF → ES} {F : ES → EF → EF}
  {Zeq : ES → Set EF} {R : ES → ES} {Lfix cF LS LR cS δ : ℝ}

/-- Slow-state one-step contraction-perturbation inequality:
$d_S(x + \delta \mathcal{S}(x, z), x_\star) \le
  (1 - \delta c_S) d_S(x, x_\star) + \delta L_{\mathcal{S}} d_F(z, Z_{\mathrm{FIX}}(x))$. -/
theorem dist_slow_step_reducedFixedPoint_le
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) (hLip : InterconnectionLipschitz X Z S R LS LR)
    (hContr : ReducedContractive X R cS) {x : ES} (hx : x ∈ X) {z : EF} (hz : z ∈ Z)
    (hδ : δ ∈ Icc (0 : ℝ) 1) :
    dist (x + δ • S x z) (reducedFixedPoint X R) ≤
      (1 - δ * cS) * dist x (reducedFixedPoint X R) +
        δ * LS * Metric.infDist z (Zeq x) := by
  let xStar := reducedFixedPoint X R
  have hxStar : xStar ∈ X := reducedFixedPoint_mem hInv hFix hRed hContr ⟨x, hx⟩
  have hRxStar : R xStar = 0 := reducedFixedPoint_eq_zero hInv hFix hRed hContr ⟨x, hx⟩
  obtain ⟨zBar, hzBar, hzBar_dist⟩ := hFix.exists_dist_eq_infDist hx z
  have hzBarZ : zBar ∈ Z := hFix.subset_fast hx hzBar
  have hR_eq : R x = S x zBar := hRed hx hzBarZ hzBar
  have hdecomp : x + δ • S x z - xStar =
      (1 - δ) • (x - xStar) + δ • ((x + R x) - (xStar + R xStar)) +
        δ • (S x z - S x zBar) := by
    rw [hRxStar, hR_eq, add_zero]; module
  have h1mδ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  calc dist (x + δ • S x z) xStar
      = ‖(1 - δ) • (x - xStar) + δ • ((x + R x) - (xStar + R xStar)) +
          δ • (S x z - S x zBar)‖ := by rw [dist_eq_norm, hdecomp]
    _ ≤ ‖(1 - δ) • (x - xStar)‖ + ‖δ • ((x + R x) - (xStar + R xStar))‖ +
          ‖δ • (S x z - S x zBar)‖ := norm_add₃_le
    _ = (1 - δ) * dist x xStar + δ * dist (x + R x) (xStar + R xStar) +
          δ * ‖S x z - S x zBar‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h1mδ, Real.norm_of_nonneg hδ.1,
          dist_eq_norm, dist_eq_norm]
    _ ≤ (1 - δ) * dist x xStar + δ * ((1 - cS) * dist x xStar) +
          δ * (LS * ‖z - zBar‖) := by
        linarith [mul_le_mul_of_nonneg_left (hContr.dist_step_le hx hxStar) hδ.1,
          mul_le_mul_of_nonneg_left (hLip.norm_slow_sub_le hx hz hzBarZ) hδ.1]
    _ = (1 - δ * cS) * dist x xStar + δ * LS * Metric.infDist z (Zeq x) := by
        rw [← dist_eq_norm z zBar, hzBar_dist]; ring

/-- Fast-manifold one-step contraction-perturbation inequality:
$d_F(\mathcal{F}(x, z), Z_{\mathrm{FIX}}(x + \delta \mathcal{S}(x, z))) \le
  \delta L_{\mathrm{FIX}} L_{\mathcal{R}} d_S(x, x_\star) +
    (c_F + \delta L_{\mathrm{FIX}} L_{\mathcal{S}}) d_F(z, Z_{\mathrm{FIX}}(x))$. -/
theorem infDist_fast_step_le
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hPara : FastParacontractive X Z F Zeq cF) (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR) (hContr : ReducedContractive X R cS)
    {x : ES} (hx : x ∈ X) {z : EF} (hz : z ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    Metric.infDist (F x z) (Zeq (x + δ • S x z)) ≤
      δ * Lfix * LR * dist x (reducedFixedPoint X R) +
        (cF + δ * Lfix * LS) * Metric.infDist z (Zeq x) := by
  let xStar := reducedFixedPoint X R
  let x' := x + δ • S x z
  have hx' : x' ∈ X := hInv.slow_mem hx hz hδ
  have hxStar : xStar ∈ X := reducedFixedPoint_mem hInv hFix hRed hContr ⟨x, hx⟩
  have hRxStar : R xStar = 0 := reducedFixedPoint_eq_zero hInv hFix hRed hContr ⟨x, hx⟩
  obtain ⟨zFx, hzFx, hzFx_dist⟩ := hFix.exists_dist_eq_infDist hx (F x z)
  obtain ⟨zBar, hzBar, hzBar_dist⟩ := hFix.exists_dist_eq_infDist hx z
  have hzBarZ : zBar ∈ Z := hFix.subset_fast hx hzBar
  have hR_eq : R x = S x zBar := hRed hx hzBarZ hzBar
  have hdist_xx' : dist x x' = δ * ‖S x z‖ := by
    change dist x (x + δ • S x z) = δ * ‖S x z‖
    rw [dist_eq_norm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.1]
  have hS_decomp : S x z = (S x z - S x zBar) + (R x - R xStar) := by
    rw [hRxStar, hR_eq, sub_zero, sub_add_cancel]
  have hS_norm : ‖S x z‖ ≤ LS * Metric.infDist z (Zeq x) + LR * dist x xStar := by
    calc ‖S x z‖ = ‖(S x z - S x zBar) + (R x - R xStar)‖ := congr_arg norm hS_decomp
      _ ≤ ‖S x z - S x zBar‖ + ‖R x - R xStar‖ := norm_add_le _ _
      _ ≤ LS * ‖z - zBar‖ + LR * ‖x - xStar‖ :=
          add_le_add (hLip.norm_slow_sub_le hx hz hzBarZ) (hLip.norm_reduced_sub_le hx hxStar)
      _ = LS * Metric.infDist z (Zeq x) + LR * dist x xStar := by
          rw [← dist_eq_norm z zBar, hzBar_dist, ← dist_eq_norm x xStar]
  calc Metric.infDist (F x z) (Zeq x')
      ≤ Metric.infDist zFx (Zeq x') + dist (F x z) zFx := Metric.infDist_le_infDist_add_dist
    _ ≤ Lfix * dist x x' + Metric.infDist (F x z) (Zeq x) := by
        rw [hzFx_dist]; exact add_le_add (hFix.infDist_le hx hx' hzFx) le_rfl
    _ ≤ δ * Lfix * ‖S x z‖ + cF * Metric.infDist z (Zeq x) := by
        rw [hdist_xx']; linarith [hPara.infDist_map_le hx hz]
    _ ≤ δ * Lfix * (LS * Metric.infDist z (Zeq x) + LR * dist x xStar) +
          cF * Metric.infDist z (Zeq x) :=
        add_le_add (mul_le_mul_of_nonneg_left hS_norm (mul_nonneg hδ.1 hFix.Lfix_pos.le)) le_rfl
    _ = δ * Lfix * LR * dist x xStar + (cF + δ * Lfix * LS) * Metric.infDist z (Zeq x) := by ring

/-- Vector comparison inequality along any interconnected trajectory:
$e_{t+1} \le M(\delta) e_t$ coordinatewise. -/
theorem contractive_error_step_le_comparisonMatrix
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hPara : FastParacontractive X Z F Zeq cF) (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR) (hContr : ReducedContractive X R cS)
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (t : ℕ) (i : Fin 2) :
    ![dist (interconnectedTrajectory δ S F x₀ z₀ (t + 1)).1 (reducedFixedPoint X R),
      Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ (t + 1)).2
        (Zeq (interconnectedTrajectory δ S F x₀ z₀ (t + 1)).1)] i ≤
      (comparisonMatrix δ cS cF Lfix LS LR *ᵥ
        ![dist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedPoint X R),
          Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
            (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1)]) i := by
  obtain ⟨hxt, hzt⟩ := hInv.interconnectedTrajectory_mem hx₀ hz₀ hδ t
  fin_cases i
  · simpa [comparisonMatrix_mulVec_zero] using
      dist_slow_step_reducedFixedPoint_le hInv hFix hRed hLip hContr hxt hzt hδ
  · simpa [comparisonMatrix_mulVec_one] using
      infDist_fast_step_le hInv hFix hPara hRed hLip hContr hxt hzt hδ

/-- **Deterministic contractive timescale separation**: under forward invariance, a Lipschitz
fast fixed-point manifold, fast paracontractivity, a reduced operator, Lipschitz coupling, and
contractivity of $x \mapsto x + \mathcal{R}(x)$, for every timescale parameter
$\delta \in (0, \min\{\bar{\delta}, 1\})$ there exist $C > 0$ and $\rho \in (0, 1)$ such that
every trajectory starting at $(x_0, z_0) \in X \times Z$ satisfies
$$\left\|\begin{bmatrix} d_S(x_t, x_\star) \\ d_F(z_t, Z_{\mathrm{FIX}}(x_t)) \end{bmatrix}\right\|
  \le C \rho^t \left\|\begin{bmatrix} d_S(x_0, x_\star) \\
    d_F(z_0, Z_{\mathrm{FIX}}(x_0)) \end{bmatrix}\right\|$$
for all $t \in \mathbb{N}$. -/
theorem contractive_timescale_separation
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hPara : FastParacontractive X Z F Zeq cF) (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR) (hContr : ReducedContractive X R cS)
    (hδ : δ ∈ Ioo 0 (min (timescaleBound cS cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃x₀ : ES⦄, x₀ ∈ X → ∀ ⦃z₀ : EF⦄, z₀ ∈ Z → ∀ t : ℕ,
        ‖WithLp.toLp 2
          ![dist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedPoint X R),
            Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
              (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1)]‖ ≤
        C * ρ ^ t *
          ‖WithLp.toLp 2
            ![dist x₀ (reducedFixedPoint X R), Metric.infDist z₀ (Zeq x₀)]‖ := by
  obtain ⟨C, hC, ρ, hρ, hRate⟩ :=
    exists_linear_rate_of_coupled_bounds hContr.cS_mem hPara.cF_mem
      hFix.Lfix_pos hLip.LS_pos hLip.LR_pos hδ
  have hδ_Icc : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, (lt_min_iff.mp hδ.2).2.le⟩
  refine ⟨C, hC, ρ, hρ, fun x₀ hx₀ z₀ hz₀ t ↦ ?_⟩
  refine hRate
    (fun k ↦ dist (interconnectedTrajectory δ S F x₀ z₀ k).1 (reducedFixedPoint X R))
    (fun k ↦ Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ k).2
      (Zeq (interconnectedTrajectory δ S F x₀ z₀ k).1))
    (fun _ ↦ dist_nonneg) (fun _ ↦ Metric.infDist_nonneg)
    (fun k ↦ ?_) (fun k ↦ ?_) t
  · obtain ⟨hxk, hzk⟩ := hInv.interconnectedTrajectory_mem hx₀ hz₀ hδ_Icc k
    exact dist_slow_step_reducedFixedPoint_le hInv hFix hRed hLip hContr hxk hzk hδ_Icc
  · obtain ⟨hxk, hzk⟩ := hInv.interconnectedTrajectory_mem hx₀ hz₀ hδ_Icc k
    exact infDist_fast_step_le hInv hFix hPara hRed hLip hContr hxk hzk hδ_Icc

/-- Linear asymptotic convergence corollary: under the hypotheses of
`contractive_timescale_separation`, for every initial state $(x_0, z_0) \in X \times Z$,
$x_t \to x_\star$ and $d_F(z_t, Z_{\mathrm{FIX}}(x_t)) \to 0$ with geometric rate $\rho^t$. -/
theorem contractive_timescale_separation_tendsto
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hPara : FastParacontractive X Z F Zeq cF) (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR) (hContr : ReducedContractive X R cS)
    (hδ : δ ∈ Ioo 0 (min (timescaleBound cS cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃x₀ : ES⦄, x₀ ∈ X → ∀ ⦃z₀ : EF⦄, z₀ ∈ Z →
        (∀ t : ℕ,
          dist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedPoint X R) ≤
            C * ρ ^ t *
              ‖WithLp.toLp 2 ![dist x₀ (reducedFixedPoint X R), Metric.infDist z₀ (Zeq x₀)]‖ ∧
          Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
              (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1) ≤
            C * ρ ^ t *
              ‖WithLp.toLp 2 ![dist x₀ (reducedFixedPoint X R), Metric.infDist z₀ (Zeq x₀)]‖) ∧
        Tendsto (fun t ↦ (interconnectedTrajectory δ S F x₀ z₀ t).1)
          atTop (𝓝 (reducedFixedPoint X R)) ∧
        Tendsto (fun t ↦ Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
          (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1)) atTop (𝓝 0) := by
  obtain ⟨C, hC, ρ, hρ, hBound⟩ :=
    contractive_timescale_separation hInv hFix hPara hRed hLip hContr hδ
  refine ⟨C, hC, ρ, hρ, fun x₀ hx₀ z₀ hz₀ ↦ ?_⟩
  let e₀ : ℝ := ‖WithLp.toLp 2 ![dist x₀ (reducedFixedPoint X R), Metric.infDist z₀ (Zeq x₀)]‖
  have hcomp : ∀ t : ℕ,
      dist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedPoint X R) ≤ C * ρ ^ t * e₀ ∧
      Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
          (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1) ≤ C * ρ ^ t * e₀ := fun t ↦ by
    let v : Fin 2 → ℝ :=
      ![dist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedPoint X R),
        Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
          (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1)]
    have hv0 : v 0 ≤ ‖WithLp.toLp 2 v‖ := by
      simpa [v, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using
        PiLp.norm_apply_le (WithLp.toLp 2 v) 0
    have hv1 : v 1 ≤ ‖WithLp.toLp 2 v‖ := by
      simpa [v, Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg] using
        PiLp.norm_apply_le (WithLp.toLp 2 v) 1
    exact ⟨hv0.trans (hBound hx₀ hz₀ t), hv1.trans (hBound hx₀ hz₀ t)⟩
  have hrhs_lim : Tendsto (fun t : ℕ ↦ C * ρ ^ t * e₀) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul C).mul_const e₀
  exact ⟨hcomp,
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ (hcomp t).1) hrhs_lim),
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ (hcomp t).2) hrhs_lim⟩

end ContractiveTheorem

/-- Euclidean specialization of `contractive_timescale_separation` on `EuclideanSpace ℝ (Fin n)`
and `EuclideanSpace ℝ (Fin m)`. -/
theorem contractive_timescale_separation_euclidean {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Z : Set (EuclideanSpace ℝ (Fin m))}
    {S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Zeq : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lfix cF LS LR cS δ : ℝ}
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hPara : FastParacontractive X Z F Zeq cF) (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR) (hContr : ReducedContractive X R cS)
    (hδ : δ ∈ Ioo 0 (min (timescaleBound cS cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin n)⦄, x₀ ∈ X →
      ∀ ⦃z₀ : EuclideanSpace ℝ (Fin m)⦄, z₀ ∈ Z → ∀ t : ℕ,
        ‖WithLp.toLp 2
          ![dist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedPoint X R),
            Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
              (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1)]‖ ≤
        C * ρ ^ t *
          ‖WithLp.toLp 2
            ![dist x₀ (reducedFixedPoint X R), Metric.infDist z₀ (Zeq x₀)]‖ :=
  contractive_timescale_separation hInv hFix hPara hRed hLip hContr hδ

/-! ### Non-Degenerate Intended-Domain Witness -/

section IntendedDomainWitness

private def witnessSlowMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]

private lemma posDef_witnessSlowMatrix : witnessSlowMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ (witnessSlowMatrix *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp [witnessSlowMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hsum]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; positivity
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; positivity

private abbrev WitnessSlowSpace : Type :=
  WithInnerForm (Fin 2 → ℝ) (posDefBilinForm witnessSlowMatrix)
    (isInnerProductForm_posDefBilinForm posDef_witnessSlowMatrix)

private abbrev WitnessFastSpace : Type := EuclideanSpace ℝ (Fin 2)

/-- Non-degenerate coupled $\mathbb{R}^2 \times \mathbb{R}^2$ system equipped with an anisotropic
inner-product norm on the slow space, proper closed unbounded forward-invariant domains
$X = \{x \mid x_0 \ge 0, x_1 \ge 0\}$ and $Z = \{z \mid z_0 \ge 0\}$, and a non-singleton
$1$-dimensional affine fast fixed-point line $Z_{\mathrm{FIX}}(x) = \{z \mid z_0 = x_0\}$, jointly
satisfying all six deterministic assumptions with $\bar{\delta} = 1/2 > 0$ and $\delta = 1/4$. -/
theorem exists_witness_contractive_timescale_separation :
    ∃ (ES EF : Type)
      (_ : NormedAddCommGroup ES) (_ : InnerProductSpace ℝ ES) (_ : FiniteDimensional ℝ ES)
      (_ : NormedAddCommGroup EF) (_ : InnerProductSpace ℝ EF) (_ : FiniteDimensional ℝ EF)
      (X : Set ES) (Z : Set EF) (S : ES → EF → ES) (F : ES → EF → EF)
      (Zeq : ES → Set EF) (R : ES → ES) (Lfix cF LS LR cS δ : ℝ),
      X.Nonempty ∧ X ≠ univ ∧ Z.Nonempty ∧
      (∀ x ∈ X, ∃ z₁ ∈ Zeq x, ∃ z₂ ∈ Zeq x, z₁ ≠ z₂) ∧
      ForwardInvariant X Z S F ∧ FastFixedPointManifold X Z F Zeq Lfix ∧
      FastParacontractive X Z F Zeq cF ∧ IsReducedOperator X Z S Zeq R ∧
      InterconnectionLipschitz X Z S R LS LR ∧ ReducedContractive X R cS ∧
      δ ∈ Ioo 0 (min (timescaleBound cS cF Lfix LS LR) 1) := by
  let B := posDefBilinForm witnessSlowMatrix
  let hB := isInnerProductForm_posDefBilinForm posDef_witnessSlowMatrix
  let X : Set WitnessSlowSpace := {x | 0 ≤ x.ofForm 0 ∧ 0 ≤ x.ofForm 1}
  let Z : Set WitnessFastSpace := {z | 0 ≤ z.ofLp 0}
  let S : WitnessSlowSpace → WitnessFastSpace → WitnessSlowSpace := fun x z ↦
    ⟨![1 - (3 / 4 : ℝ) * x.ofForm 0 + (1 / 4 : ℝ) * z.ofLp 0, 1 - (1 / 2 : ℝ) * x.ofForm 1]⟩
  let F : WitnessSlowSpace → WitnessFastSpace → WitnessFastSpace := fun x z ↦
    WithLp.toLp 2 ![(1 / 2 : ℝ) * z.ofLp 0 + (1 / 2 : ℝ) * x.ofForm 0, z.ofLp 1]
  let Zeq : WitnessSlowSpace → Set WitnessFastSpace := fun x ↦ {z | z.ofLp 0 = x.ofForm 0}
  let R : WitnessSlowSpace → WitnessSlowSpace := fun x ↦
    ⟨![1 - (1 / 2 : ℝ) * x.ofForm 0, 1 - (1 / 2 : ℝ) * x.ofForm 1]⟩
  have hofForm_cont : Continuous (fun x : WitnessSlowSpace ↦ x.ofForm) :=
    (withInnerFormLinearEquiv B hB).symm.toLinearMap.continuous_of_finiteDimensional
  have hX_closed : IsClosed X :=
    (isClosed_Ici.preimage ((continuous_apply 0).comp hofForm_cont)).inter
      (isClosed_Ici.preimage ((continuous_apply 1).comp hofForm_cont))
  have hZ_closed : IsClosed Z :=
    isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hInv : ForwardInvariant X Z S F := by
    refine ⟨hX_closed, hZ_closed, fun x hx z hz δ hδ ↦ ⟨?_, ?_⟩, fun x hx z hz ↦ ?_⟩
    · have hx0 : 0 ≤ x.ofForm 0 := hx.1; have hz0 : 0 ≤ z.ofLp 0 := hz
      change 0 ≤ x.ofForm 0 + δ * (1 - (3 / 4 : ℝ) * x.ofForm 0 + (1 / 4 : ℝ) * z.ofLp 0)
      nlinarith [hδ.1, hδ.2]
    · have hx1 : 0 ≤ x.ofForm 1 := hx.2
      change 0 ≤ x.ofForm 1 + δ * (1 - (1 / 2 : ℝ) * x.ofForm 1); nlinarith [hδ.1, hδ.2]
    · have hx0 : 0 ≤ x.ofForm 0 := hx.1; have hz0 : 0 ≤ z.ofLp 0 := hz
      change 0 ≤ (1 / 2 : ℝ) * z.ofLp 0 + (1 / 2 : ℝ) * x.ofForm 0; linarith
  have hinfDist_Zeq : ∀ (x : WitnessSlowSpace) (z : WitnessFastSpace),
      Metric.infDist z (Zeq x) = |z.ofLp 0 - x.ofForm 0| := fun x z ↦ by
    let proj : WitnessFastSpace := WithLp.toLp 2 ![x.ofForm 0, z.ofLp 1]
    have hproj_mem : proj ∈ Zeq x := rfl
    refine le_antisymm ?_ ?_
    · calc Metric.infDist z (Zeq x) ≤ dist z proj := Metric.infDist_le_dist_of_mem hproj_mem
        _ = |z.ofLp 0 - x.ofForm 0| := by
          rw [EuclideanSpace.dist_eq]
          simpa [proj, Fin.sum_univ_two, Real.dist_eq] using Real.sqrt_sq_eq_abs _
    · rw [Metric.le_infDist ⟨proj, hproj_mem⟩]; intro y hy
      change y.ofLp 0 = x.ofForm 0 at hy; rw [EuclideanSpace.dist_eq, ← hy]
      have hsq : (z.ofLp 0 - y.ofLp 0) ^ 2 ≤
          dist (z.ofLp 0) (y.ofLp 0) ^ 2 + dist (z.ofLp 1) (y.ofLp 1) ^ 2 := by
        simp only [Real.dist_eq, sq_abs]; linarith [sq_nonneg (z.ofLp 1 - y.ofLp 1)]
      simpa [Fin.sum_univ_two, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hnorm_slow_sq : ∀ u : WitnessSlowSpace,
      ‖u‖ ^ 2 = u.ofForm 0 ^ 2 + u.ofForm 1 ^ 2 + (u.ofForm 0 + u.ofForm 1) ^ 2 := fun u ↦ by
    rw [norm_withInnerForm, formNorm_sq hB u.ofForm]
    simp [witnessSlowMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hFix : FastFixedPointManifold X Z F Zeq 1 := by
    refine ⟨fun x hx z hz ↦ ?_, fun x _ ↦ ⟨WithLp.toLp 2 ![x.ofForm 0, 0], rfl⟩,
      fun x _ ↦ isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const,
      fun x _ z hz ↦ ?_, zero_lt_one, fun x _ x' _ z hz ↦ ?_⟩
    · have hx0 : 0 ≤ x.ofForm 0 := hx.1
      change z.ofLp 0 = x.ofForm 0 at hz; change 0 ≤ z.ofLp 0; linarith
    · change z.ofLp 0 = x.ofForm 0 at hz; ext i; fin_cases i <;> simp [F, hz]; ring
    · change z.ofLp 0 = x.ofForm 0 at hz; rw [hinfDist_Zeq, hz, one_mul, dist_eq_norm]
      refine nonneg_le_of_sq_le_sq (norm_nonneg _) ?_
      rw [sq_abs, hnorm_slow_sq (x - x'), ofForm_sub]; simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (x.ofForm 1 - x'.ofForm 1),
        sq_nonneg (x.ofForm 0 - x'.ofForm 0 + (x.ofForm 1 - x'.ofForm 1))]
  have hPara : FastParacontractive X Z F Zeq (1 / 2) := by
    refine ⟨by constructor <;> norm_num, fun x _ z _ ↦ ?_⟩
    rw [hinfDist_Zeq, hinfDist_Zeq]
    have heq : (F x z).ofLp 0 - x.ofForm 0 = (1 / 2 : ℝ) * (z.ofLp 0 - x.ofForm 0) := by
      simp [F]; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hRed : IsReducedOperator X Z S Zeq R := fun x _ z _ hz ↦ by
    change z.ofLp 0 = x.ofForm 0 at hz; ext i; fin_cases i <;> simp [R, S, hz]; ring
  have hLip : InterconnectionLipschitz X Z S R (1 / 2) (1 / 2) := by
    refine ⟨by norm_num, by norm_num, fun x _ z _ z' _ ↦ ?_, fun x _ x' _ ↦ ?_⟩
    · refine nonneg_le_of_sq_le_sq (mul_nonneg (by norm_num) (norm_nonneg _)) ?_
      have hsub0 : (S x z - S x z').ofForm 0 = (1 / 4 : ℝ) * (z.ofLp 0 - z'.ofLp 0) := by
        simp [S]; ring
      have hsub1 : (S x z - S x z').ofForm 1 = 0 := by simp [S]
      have hfast_sq : ‖z - z'‖ ^ 2 = (z.ofLp 0 - z'.ofLp 0) ^ 2 + (z.ofLp 1 - z'.ofLp 1) ^ 2 := by
        simpa using norm_toLp_fin_two_sq (z - z').ofLp
      rw [hnorm_slow_sq, hsub0, hsub1, mul_pow (1 / 2 : ℝ), hfast_sq]
      nlinarith [sq_nonneg (z.ofLp 0 - z'.ofLp 0), sq_nonneg (z.ofLp 1 - z'.ofLp 1)]
    · have hR_eq : R x - R x' = (-(1 / 2 : ℝ)) • (x - x') :=
        WithInnerForm.ext (funext <| Fin.forall_fin_two.mpr ⟨by simp [R]; ring, by simp [R]; ring⟩)
      rw [hR_eq, norm_smul]; norm_num
  have hContr : ReducedContractive X R (1 / 2) := by
    refine ⟨by constructor <;> norm_num, fun x _ x' _ ↦ ?_⟩
    have hstep_eq : (x + R x) - (x' + R x') = (1 / 2 : ℝ) • (x - x') :=
      WithInnerForm.ext (funext <| Fin.forall_fin_two.mpr
        ⟨by simp [R]; dsimp [Matrix.vecHead, Matrix.vecTail]; ring,
         by simp [R]; dsimp [Matrix.vecHead, Matrix.vecTail]; ring⟩)
    rw [dist_eq_norm, dist_eq_norm, hstep_eq, norm_smul]; norm_num
  have hXne : X.Nonempty := ⟨0, le_rfl, le_rfl⟩
  have hX_ne_univ : X ≠ univ := fun huniv ↦ by
    have hneg : (0 : ℝ) ≤ -1 := ((huniv ▸ trivial : (⟨![-1, 0]⟩ : WitnessSlowSpace) ∈ X)).1
    norm_num at hneg
  have hZne : Z.Nonempty := ⟨0, by simp [Z]⟩
  have hZeq_nonsingleton : ∀ x ∈ X, ∃ z₁ ∈ Zeq x, ∃ z₂ ∈ Zeq x, z₁ ≠ z₂ := fun x _ ↦
    ⟨WithLp.toLp 2 ![x.ofForm 0, 0], rfl, WithLp.toLp 2 ![x.ofForm 0, 1], rfl, fun heq ↦ by
      have h01 : (0 : ℝ) = 1 := congr_fun (congr_arg WithLp.ofLp heq) 1; norm_num at h01⟩
  have hδ_mem : (1 / 4 : ℝ) ∈ Ioo 0 (min (timescaleBound (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2)) 1) := by
    rw [timescaleBound_def]; constructor <;> norm_num
  exact ⟨WitnessSlowSpace, WitnessFastSpace, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, X, Z, S, F, Zeq, R,
    1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 4,
    hXne, hX_ne_univ, hZne, hZeq_nonsingleton, hInv, hFix, hPara, hRed, hLip, hContr, hδ_mem⟩

end IntendedDomainWitness

end Papers.arxiv_2608_02443
