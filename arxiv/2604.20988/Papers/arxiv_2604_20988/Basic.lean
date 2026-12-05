module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

/-!
# Foundations for Mathematical Programs with Equilibrium Constraints (MPECs)

This module formalizes the core definitions, normal-map reformulation, directional and
`B`-differentiability concepts, and lower-level regularity conditions (BIF, MFCQ, CRCQ, and SCOC)
for parametric variational inequality constrained MPECs.

## Main declarations

- `Papers.arxiv_2604_20988.mpecFeasibleSet`,
  `Papers.arxiv_2604_20988.lowerConstraintSet`,
  `Papers.arxiv_2604_20988.activeConstraintSet`,
  `Papers.arxiv_2604_20988.lowerMultiplierSet`: MPEC feasible region, inequality-constrained
  lower-level feasible sets, active index sets, and lower-level KKT multiplier sets.
- `Papers.arxiv_2604_20988.normalMap`,
  `Papers.arxiv_2604_20988.isVariationalInequalitySol_iff_normalMap_eq_zero`: Robinson's
  normal map `H(x, v) = F(x, Π_{C(x)}(v)) + v - Π_{C(x)}(v)` and its exact equivalence with
  lower-level Stampacchia variational inequality solutions.
- `Papers.arxiv_2604_20988.HasDirDerivAt`,
  `Papers.arxiv_2604_20988.dirDeriv`,
  `Papers.arxiv_2604_20988.IsBDifferentiableAt`,
  `Papers.arxiv_2604_20988.HasFDerivAt.hasDirDerivAt`: directional differentiability,
  Bouligand (`B`-)differentiability, and compatibility with Fréchet differentiability.
- `Papers.arxiv_2604_20988.HasBasicImplicitFunctionProp`,
  `Papers.arxiv_2604_20988.HasLowerMFCQ`,
  `Papers.arxiv_2604_20988.HasLowerCRCQ`,
  `Papers.arxiv_2604_20988.HasSCOC`,
  `Papers.arxiv_2604_20988.criticalCone`,
  `Papers.arxiv_2604_20988.criticalMultiplierSet`,
  `Papers.arxiv_2604_20988.IsLinearizedAVISol`: structural regularity conditions, directional
  critical cones, critical multiplier sets, and linearized affine variational inequalities.

## Source correspondence

- `ch4.tex`: `\label{eq:MPEC}`, `\label{eq:AVI}`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2604_20988

/-! ### 1. Parametric Variational Inequalities and MPEC Feasible Sets -/

section MPECSetting

variable {E_x E_y ι : Type*}

/-- The feasible set `Γ = {(x, y) ∈ X × E_y : y ∈ S(x)}` of an MPEC with upper-level constraint
set `X : Set E_x` and lower-level solution set mapping `S : E_x → Set E_y`. -/
def mpecFeasibleSet (X : Set E_x) (S : E_x → Set E_y) : Set (E_x × E_y) :=
  {p | p.1 ∈ X ∧ p.2 ∈ S p.1}

/-- Definitional unfolding of `mpecFeasibleSet`. -/
theorem mpecFeasibleSet_def (X : Set E_x) (S : E_x → Set E_y) :
    mpecFeasibleSet X S = {p | p.1 ∈ X ∧ p.2 ∈ S p.1} := rfl

/-- Membership characterization for `mpecFeasibleSet`. -/
@[simp, grind =]
theorem mem_mpecFeasibleSet_iff {X : Set E_x} {S : E_x → Set E_y} {p : E_x × E_y} :
    p ∈ mpecFeasibleSet X S ↔ p.1 ∈ X ∧ p.2 ∈ S p.1 := Iff.rfl

/-- The lower-level inequality constraint set `C(x) = {y : ∀ i, g i (x, y) ≤ 0}`. -/
def lowerConstraintSet (g : ι → E_x × E_y → ℝ) (x : E_x) : Set E_y :=
  {y | ∀ i, g i (x, y) ≤ 0}

/-- Definitional unfolding of `lowerConstraintSet`. -/
theorem lowerConstraintSet_def (g : ι → E_x × E_y → ℝ) (x : E_x) :
    lowerConstraintSet g x = {y | ∀ i, g i (x, y) ≤ 0} := rfl

/-- Membership characterization for `lowerConstraintSet`. -/
@[simp, grind =]
theorem mem_lowerConstraintSet_iff {g : ι → E_x × E_y → ℝ} {x : E_x} {y : E_y} :
    y ∈ lowerConstraintSet g x ↔ ∀ i, g i (x, y) ≤ 0 := Iff.rfl

/-- The active inequality index set `I(x) = {i : g i (x, y) = 0}` at `(x, y)`. -/
def activeConstraintSet (g : ι → E_x × E_y → ℝ) (x : E_x) (y : E_y) : Set ι :=
  {i | g i (x, y) = 0}

/-- Definitional unfolding of `activeConstraintSet`. -/
theorem activeConstraintSet_def (g : ι → E_x × E_y → ℝ) (x : E_x) (y : E_y) :
    activeConstraintSet g x y = {i | g i (x, y) = 0} := rfl

/-- Membership characterization for `activeConstraintSet`. -/
@[simp, grind =]
theorem mem_activeConstraintSet_iff {g : ι → E_x × E_y → ℝ} {x : E_x} {y : E_y} {i : ι} :
    i ∈ activeConstraintSet g x y ↔ g i (x, y) = 0 := Iff.rfl

end MPECSetting

section LowerKKTAndNormalMap

variable {E_x E_y ι : Type*}

/-- The lower-level Lagrange multiplier set `ℳ(x)` at `(x, y)` consisting of vectors
`lam : ι → ℝ` with `0 ≤ lam i`, `F (x, y) + ∑ i, lam i • ∇_y g_i(x, y) = 0`, and
complementarity `lam i * g i (x, y) = 0`. -/
def lowerMultiplierSet [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y] [CompleteSpace E_y]
    [Fintype ι] (F : E_x × E_y → E_y) (g : ι → E_x × E_y → ℝ) (x : E_x) (y : E_y) :
    Set (ι → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧
    F (x, y) + ∑ i, lam i • ∇ (fun z ↦ g i (x, z)) y = 0 ∧
    ∀ i, lam i * g i (x, y) = 0}

/-- Membership characterization for `lowerMultiplierSet`. -/
@[simp, grind =]
theorem mem_lowerMultiplierSet_iff [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    [CompleteSpace E_y] [Fintype ι] {F : E_x × E_y → E_y} {g : ι → E_x × E_y → ℝ}
    {x : E_x} {y : E_y} {lam : ι → ℝ} :
    lam ∈ lowerMultiplierSet F g x y ↔
      (∀ i, 0 ≤ lam i) ∧
      F (x, y) + ∑ i, lam i • ∇ (fun z ↦ g i (x, z)) y = 0 ∧
      ∀ i, lam i * g i (x, y) = 0 := Iff.rfl

/-- Robinson's parametric normal map `H(x, v) = F(x, Π_{C(x)}(v)) + v - Π_{C(x)}(v)` associated
with a family of nonempty complete convex sets `C(x)` in a real inner product space `E_y`. -/
noncomputable def normalMap [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    (C : E_x → Set E_y) (hne : ∀ x, (C x).Nonempty) (hcomp : ∀ x, IsComplete (C x))
    (hconv : ∀ x, Convex ℝ (C x)) (F : E_x × E_y → E_y) (x : E_x) (v : E_y) : E_y :=
  let p := GameTheory.hilbertProjection (C x) (hne x) (hcomp x) (hconv x) v
  F (x, p) + v - p

/-- Definitional unfolding of `normalMap`. -/
theorem normalMap_def [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    (C : E_x → Set E_y) (hne : ∀ x, (C x).Nonempty) (hcomp : ∀ x, IsComplete (C x))
    (hconv : ∀ x, Convex ℝ (C x)) (F : E_x × E_y → E_y) (x : E_x) (v : E_y) :
    normalMap C hne hcomp hconv F x v =
      F (x, GameTheory.hilbertProjection (C x) (hne x) (hcomp x) (hconv x) v) + v -
        GameTheory.hilbertProjection (C x) (hne x) (hcomp x) (hconv x) v := rfl

/-- Normal-map equivalence for parametric variational inequalities: `y` solves
`VI(F(x, ·), C(x))` if and only if `v := y - F(x, y)` is a zero of the normal map `H(x, ·)` and
`y = Π_{C(x)}(v)`. -/
theorem isVariationalInequalitySol_iff_normalMap_eq_zero
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    {C : E_x → Set E_y} (hne : ∀ x, (C x).Nonempty) (hcomp : ∀ x, IsComplete (C x))
    (hconv : ∀ x, Convex ℝ (C x)) {F : E_x × E_y → E_y} {x : E_x} {y : E_y} :
    GameTheory.IsVariationalInequalitySol (C x) (fun z ↦ F (x, z)) y ↔
      normalMap C hne hcomp hconv F x (y - F (x, y)) = 0 ∧
        GameTheory.hilbertProjection (C x) (hne x) (hcomp x) (hconv x) (y - F (x, y)) = y := by
  rw [GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq (hne x) (hcomp x) (hconv x)
    zero_lt_one]
  simp only [one_smul, normalMap_def]
  constructor
  · intro hp
    refine ⟨?_, hp⟩
    rw [hp]
    abel
  · exact fun h ↦ h.2

/-- Converse recovery of a variational inequality solution from a zero `v` of Robinson's normal
map `H(x, v) = 0` via `y = Π_{C(x)}(v)`. -/
theorem isVariationalInequalitySol_hilbertProjection_of_normalMap_eq_zero
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    {C : E_x → Set E_y} (hne : ∀ x, (C x).Nonempty) (hcomp : ∀ x, IsComplete (C x))
    (hconv : ∀ x, Convex ℝ (C x)) {F : E_x × E_y → E_y} {x : E_x} {v : E_y}
    (hv : normalMap C hne hcomp hconv F x v = 0) :
    GameTheory.IsVariationalInequalitySol (C x) (fun z ↦ F (x, z))
      (GameTheory.hilbertProjection (C x) (hne x) (hcomp x) (hconv x) v) := by
  set p := GameTheory.hilbertProjection (C x) (hne x) (hcomp x) (hconv x) v
  have hp_eq : p - F (x, p) = v := by
    have h0 : F (x, p) + v - p = 0 := hv
    calc p - F (x, p) = v - (F (x, p) + v - p) := by abel
      _ = v := by rw [h0, sub_zero]
  rw [GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq (hne x) (hcomp x) (hconv x)
    zero_lt_one, one_smul, hp_eq]

end LowerKKTAndNormalMap

/-! ### 2. Directional and Bouligand (`B`-)Differentiability -/

section DirectionalAndBDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `G : E → F` has one-sided directional derivative `g'` at `z` in direction `d` if
`lim_{t → 0⁺} t⁻¹ • (G (z + t • d) - G z) = g'`. -/
def HasDirDerivAt (G : E → F) (g' : F) (z d : E) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ • (G (z + t • d) - G z)) (𝓝[>] 0) (𝓝 g')

/-- Definitional unfolding of `HasDirDerivAt`. -/
theorem hasDirDerivAt_def (G : E → F) (g' : F) (z d : E) :
    HasDirDerivAt G g' z d =
      Tendsto (fun t : ℝ ↦ t⁻¹ • (G (z + t • d) - G z)) (𝓝[>] 0) (𝓝 g') := rfl

/-- The directional derivative `G'(z; d)` defined as the limit along `𝓝[>] 0`. -/
noncomputable def dirDeriv (G : E → F) (z d : E) : F :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹ • (G (z + t • d) - G z))

/-- Uniqueness of the directional derivative limit. -/
theorem HasDirDerivAt.eq_dirDeriv {G : E → F} {g' : F} {z d : E}
    (h : HasDirDerivAt G g' z d) : dirDeriv G z d = g' :=
  h.limUnder_eq

/-- If `HasDirDerivAt G g' z d`, then `HasDirDerivAt G (dirDeriv G z d) z d`. -/
theorem HasDirDerivAt.hasDirDerivAt_dirDeriv {G : E → F} {g' : F} {z d : E}
    (h : HasDirDerivAt G g' z d) : HasDirDerivAt G (dirDeriv G z d) z d := by
  rwa [h.eq_dirDeriv]

/-- Every map `G : E → F` has zero directional derivative in direction `0`. -/
theorem hasDirDerivAt_zero_dir (G : E → F) (z : E) : HasDirDerivAt G 0 z 0 := by
  simp only [HasDirDerivAt, smul_zero, add_zero, sub_self]
  exact tendsto_const_nhds

/-- Positive homogeneity of one-sided directional derivatives: for `0 < c`,
`G'(z; c • d) = c • G'(z; d)`. -/
theorem HasDirDerivAt.smul_dir {G : E → F} {g' : F} {z d : E}
    (h : HasDirDerivAt G g' z d) {c : ℝ} (hc : 0 < c) :
    HasDirDerivAt G (c • g') z (c • d) := by
  have hscale : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝 (c * 0)))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos hc ht
  have hcomp := h.comp hscale
  have hconst := hcomp.const_smul c
  refine hconst.congr fun t ↦ ?_
  simp only [Function.comp_def, mul_inv_rev, smul_smul]
  rw [mul_comm t⁻¹ c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, mul_comm c t]

/-- A Fréchet derivative at `z` yields directional derivatives `f' d` in every direction `d`. -/
theorem HasFDerivAt.hasDirDerivAt {G : E → F} {f' : E →L[ℝ] F} {z : E}
    (h : HasFDerivAt G f' z) (d : E) : HasDirDerivAt G (f' d) z d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa using hasDirDerivAt_zero_dir G z
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    rw [HasDirDerivAt, Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < (ε / 2) / ‖d‖ := div_pos (half_pos hε) hd_pos
    have hlo := (h.isLittleO.def hε').mono fun x hx ↦ hx
    have hshift : Tendsto (fun t : ℝ ↦ z + t • d) (𝓝[>] 0) (𝓝 z) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add
        ((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).smul_const d)
    filter_upwards [hshift.eventually hlo, self_mem_nhdsWithin] with t ht (ht_pos : 0 < t)
    have hsub : z + t • d - z = t • d := add_sub_cancel_left z (t • d)
    rw [hsub, f'.map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at ht
    rw [dist_eq_norm]
    have heq : t⁻¹ • (G (z + t • d) - G z) - f' d =
        t⁻¹ • (G (z + t • d) - G z - t • f' d) := by
      rw [smul_sub, smul_sub, inv_smul_smul₀ ht_pos.ne', ← smul_sub]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    calc t⁻¹ * ‖G (z + t • d) - G z - t • f' d‖
      _ ≤ t⁻¹ * ((ε / 2) / ‖d‖ * (t * ‖d‖)) :=
          mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ht_pos.le)
      _ = ε / 2 := by
          have : (ε / 2) / ‖d‖ * (t * ‖d‖) = t * (ε / 2) := by field_simp [hd_pos.ne']
          rw [this, inv_mul_cancel_left₀ ht_pos.ne']
      _ < ε := half_lt_self hε

/-- Bouligand (`B`-)differentiability at `z`: `G` is Lipschitz on some neighborhood of `z` and
possesses a directional derivative in every direction `d : E`. -/
def IsBDifferentiableAt (G : E → F) (z : E) : Prop :=
  (∃ U ∈ 𝓝 z, ∃ K : NNReal, LipschitzOnWith K G U) ∧
    ∀ d : E, ∃ g' : F, HasDirDerivAt G g' z d

/-- Definitional unfolding of `IsBDifferentiableAt`. -/
theorem isBDifferentiableAt_def (G : E → F) (z : E) :
    IsBDifferentiableAt G z =
      ((∃ U ∈ 𝓝 z, ∃ K : NNReal, LipschitzOnWith K G U) ∧
        ∀ d : E, ∃ g' : F, HasDirDerivAt G g' z d) := rfl

/-- Contingent (Hadamard) directional differentiability of `G : E → F` within a subset `X ⊆ E`
at `z` in direction `d`: along every sequence `c n > 0` with `c n → 0` and `u n → d` satisfying
`z + c n • u n ∈ X`, the difference quotient `(c n)⁻¹ • (G (z + c n • u n) - G z)` converges
to `g'`. This evaluates `G` strictly on `X` near `z` and agrees with `HasDirDerivAt` whenever `G`
is locally Lipschitz on a full neighborhood of `z`. -/
def HasDirDerivWithinAt (G : E → F) (X : Set E) (g' : F) (z d : E) : Prop :=
  ∀ (c : ℕ → ℝ) (u : ℕ → E),
    (∀ n, 0 < c n) → Tendsto c atTop (𝓝 0) → Tendsto u atTop (𝓝 d) →
    (∀ n, z + c n • u n ∈ X) →
    Tendsto (fun n ↦ (c n)⁻¹ • (G (z + c n • u n) - G z)) atTop (𝓝 g')

/-- Definitional unfolding of `HasDirDerivWithinAt`. -/
theorem hasDirDerivWithinAt_def (G : E → F) (X : Set E) (g' : F) (z d : E) :
    HasDirDerivWithinAt G X g' z d =
      (∀ (c : ℕ → ℝ) (u : ℕ → E),
        (∀ n, 0 < c n) → Tendsto c atTop (𝓝 0) → Tendsto u atTop (𝓝 d) →
        (∀ n, z + c n • u n ∈ X) →
        Tendsto (fun n ↦ (c n)⁻¹ • (G (z + c n • u n) - G z)) atTop (𝓝 g')) := rfl

/-- Uniqueness of the contingent directional derivative along a tangent direction
`d ∈ posTangentConeAt X z`. -/
theorem HasDirDerivWithinAt.unique {G : E → F} {X : Set E} {g₁ g₂ : F} {z d : E}
    (hd : d ∈ posTangentConeAt X z)
    (h₁ : HasDirDerivWithinAt G X g₁ z d) (h₂ : HasDirDerivWithinAt G X g₂ z d) :
    g₁ = g₂ := by
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hd with
    ⟨c, u, hc_pos, hc_lim, hu_lim, hu_mem⟩
  exact tendsto_nhds_unique (h₁ c u hc_pos hc_lim hu_lim hu_mem)
    (h₂ c u hc_pos hc_lim hu_lim hu_mem)

/-- A map `G` that is locally Lipschitz on a neighborhood `U` of `z` and has directional
derivative `g'` at `z` along `d` automatically satisfies `HasDirDerivWithinAt G X g' z d` for
every subset `X ⊆ E`. -/
theorem HasDirDerivAt.hasDirDerivWithinAt_of_lipschitzOn {G : E → F} {X U : Set E}
    {K : NNReal} {g' : F} {z d : E}
    (hU : U ∈ 𝓝 z) (hLip : LipschitzOnWith K G U) (hdir : HasDirDerivAt G g' z d) :
    HasDirDerivWithinAt G X g' z d := by
  intro c u hc_pos hc_lim hu_lim _
  have hc_nhds : Tendsto c atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall hc_pos⟩
  have hbase : Tendsto (fun n ↦ (c n)⁻¹ • (G (z + c n • d) - G z)) atTop (𝓝 g') :=
    hdir.comp hc_nhds
  have hxu_lim : Tendsto (fun n ↦ z + c n • u n) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.add (hc_lim.smul hu_lim)
  have hxd_lim : Tendsto (fun n ↦ z + c n • d) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.add (hc_lim.smul (tendsto_const_nhds (x := d)))
  have hdiff_zero :
      Tendsto (fun n ↦ (c n)⁻¹ • (G (z + c n • u n) - G z) -
        (c n)⁻¹ • (G (z + c n • d) - G z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun n ↦ (K : ℝ) * ‖u n - d‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hu_lim)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [hxu_lim.eventually hU, hxd_lim.eventually hU] with n hxuU hxdU
    have hsub : (c n)⁻¹ • (G (z + c n • u n) - G z) -
        (c n)⁻¹ • (G (z + c n • d) - G z) =
        (c n)⁻¹ • (G (z + c n • u n) - G (z + c n • d)) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc_pos n).le), ← dist_eq_norm]
    have hlip_n : dist (G (z + c n • u n)) (G (z + c n • d)) ≤
        (K : ℝ) * dist (z + c n • u n) (z + c n • d) :=
      hLip.dist_le_mul _ hxuU _ hxdU
    have hdist_x : dist (z + c n • u n) (z + c n • d) = c n * ‖u n - d‖ := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (hc_pos n).le]
    rw [hdist_x] at hlip_n
    calc (c n)⁻¹ * dist (G (z + c n • u n)) (G (z + c n • d))
      _ ≤ (c n)⁻¹ * ((K : ℝ) * (c n * ‖u n - d‖)) :=
          mul_le_mul_of_nonneg_left hlip_n (inv_nonneg.mpr (hc_pos n).le)
      _ = (K : ℝ) * ‖u n - d‖ := by field_simp [(hc_pos n).ne']
  simpa using hbase.add hdiff_zero

/-- Piecewise `C¹` (`PC¹`) regularity on `U`: `G` is continuous on `U` and pointwise agrees on `U`
with at least one member of a finite family of `C¹` selection functions on `U`. -/
def IsPC1On (G : E → F) (U : Set E) : Prop :=
  ContinuousOn G U ∧
    ∃ (k : ℕ) (sel : Fin k → E → F),
      (∀ i, ContDiffOn ℝ 1 (sel i) U) ∧
      ∀ x ∈ U, ∃ i, G x = sel i x

/-- Definitional unfolding of `IsPC1On`. -/
theorem isPC1On_def (G : E → F) (U : Set E) :
    IsPC1On G U =
      (ContinuousOn G U ∧
        ∃ (k : ℕ) (sel : Fin k → E → F),
          (∀ i, ContDiffOn ℝ 1 (sel i) U) ∧
          ∀ x ∈ U, ∃ i, G x = sel i x) := rfl

/-- Local `PC¹` regularity at `z`: `G` is `PC¹` on some open neighborhood `U` of `z`. -/
def IsPC1At (G : E → F) (z : E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ IsPC1On G U

/-- Definitional unfolding of `IsPC1At`. -/
theorem isPC1At_def (G : E → F) (z : E) :
    IsPC1At G z = ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ IsPC1On G U := rfl

end DirectionalAndBDiff

/-! ### 3. Basic Implicit Function Property, MFCQ, CRCQ, SCOC, and Linearized AVI -/

section StructuralHypotheses

variable {E_x E_y ι : Type*}

/-- A concrete response map `y : E_x → E_y` together with directional derivative `y' : E_x → E_y`
witnesses the basic implicit function property (`BIF`, Assumption 1.3) at `(xBar, yBar)`: there
exist neighborhoods `U` of `xBar` and `V` of `yBar` such that `y` is Lipschitz on `U ∩ X`,
`y xBar = yBar`, `y` has contingent directional derivative `y' dx` along `X` for every
`dx ∈ posTangentConeAt X xBar`, and `y x` is the unique solution in `V` of `VI(F(x, ·), C(x))`
for every `x ∈ U ∩ X`. -/
def IsBasicImplicitFunctionAt [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    (X : Set E_x) (C : E_x → Set E_y) (F : E_x × E_y → E_y)
    (xBar : E_x) (yBar : E_y) (y : E_x → E_y) (y' : E_x → E_y) : Prop :=
  ∃ (U : Set E_x) (V : Set E_y) (K : NNReal),
    U ∈ 𝓝 xBar ∧ V ∈ 𝓝 yBar ∧ LipschitzOnWith K y (U ∩ X) ∧
    y xBar = yBar ∧
    (∀ d ∈ posTangentConeAt X xBar, HasDirDerivWithinAt y X (y' d) xBar d) ∧
    ∀ x ∈ U ∩ X,
      y x ∈ V ∧
      GameTheory.IsVariationalInequalitySol (C x) (fun z ↦ F (x, z)) (y x) ∧
      ∀ y' ∈ V, GameTheory.IsVariationalInequalitySol (C x) (fun z ↦ F (x, z)) y' → y' = y x

/-- Basic implicit function property (`BIF`, Assumption 1.3) at `(xBar, yBar)`: there exist a
locally Lipschitz implicit response map `y` on `U ∩ X` and a directional derivative map `y'`
satisfying `IsBasicImplicitFunctionAt`. -/
def HasBasicImplicitFunctionProp [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    (X : Set E_x) (C : E_x → Set E_y) (F : E_x × E_y → E_y)
    (xBar : E_x) (yBar : E_y) : Prop :=
  ∃ (y : E_x → E_y) (y' : E_x → E_y), IsBasicImplicitFunctionAt X C F xBar yBar y y'

/-- Mangasarian–Fromovitz constraint qualification (`MFCQ`) for the lower-level inequality
constraints `g i (xBar, ·) ≤ 0` at `(xBar, yBar)`: there exists `v : E_y` with
`⟪∇_y g_i(xBar, yBar), v⟫ < 0` for all active indices `i ∈ activeConstraintSet g xBar yBar`. -/
def HasLowerMFCQ [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y] [CompleteSpace E_y]
    (g : ι → E_x × E_y → ℝ) (xBar : E_x) (yBar : E_y) : Prop :=
  ∃ v : E_y, ∀ i ∈ activeConstraintSet g xBar yBar,
    inner ℝ (∇ (fun z ↦ g i (xBar, z)) yBar) v < 0

/-- Constant rank constraint qualification (`CRCQ`) at `(xBar, yBar)`: there exists a
neighborhood `W` of `(xBar, yBar)` on which the `ℝ`-submodule rank (`Module.rank`) of the family
`{∇_y g_i(x, y) : i ∈ J}` is constant for every subset `J ⊆ activeConstraintSet g xBar yBar`. -/
def HasLowerCRCQ [TopologicalSpace E_x] [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    [CompleteSpace E_y] (g : ι → E_x × E_y → ℝ) (xBar : E_x) (yBar : E_y) : Prop :=
  ∃ W ∈ 𝓝 (xBar, yBar), ∀ J : Set ι, J ⊆ activeConstraintSet g xBar yBar →
    ∀ p ∈ W,
      Module.rank ℝ (Submodule.span ℝ ((fun i : ι ↦ ∇ (fun z ↦ g i (p.1, z)) p.2) '' J)) =
      Module.rank ℝ (Submodule.span ℝ ((fun i : ι ↦ ∇ (fun z ↦ g i (xBar, z)) yBar) '' J))

/-- The family `ℬ(xBar)` of active index subsets `J ⊆ activeConstraintSet g xBar yBar` supporting
at least one lower-level multiplier `lam ∈ lowerMultiplierSet F g xBar yBar` and having linearly
independent gradients `{∇_y g_i(xBar, yBar) : i ∈ J}`. -/
def scocIndexFamilies [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y] [CompleteSpace E_y]
    [Fintype ι] (F : E_x × E_y → E_y) (g : ι → E_x × E_y → ℝ) (xBar : E_x) (yBar : E_y) :
    Set (Finset ι) :=
  {J | (J : Set ι) ⊆ activeConstraintSet g xBar yBar ∧
    (∃ lam ∈ lowerMultiplierSet F g xBar yBar, ∀ i, lam i ≠ 0 → i ∈ J) ∧
    LinearIndependent ℝ (fun i : J ↦ ∇ (fun z ↦ g i.1 (xBar, z)) yBar)}

/-- Block KKT orientation matrix `A_J` on `Fin m ⊕ J` formed from the `y`-Jacobian matrix `H_y`
of the lower-level Lagrangian and the active constraint gradient columns `G_J`. -/
def kktOrientationMatrix {m : ℕ} {J : Type*}
    (H_y : Matrix (Fin m) (Fin m) ℝ) (G_J : Matrix (Fin m) J ℝ) :
    Matrix (Fin m ⊕ J) (Fin m ⊕ J) ℝ :=
  Matrix.fromBlocks H_y G_J (-G_J.transpose) 0

/-- Strong coherent orientation condition (`SCOC`) at `(xBar, yBar)`: for every admissible
basis index set `J ∈ scocIndexFamilies F g xBar yBar` with associated extreme multiplier `lam`,
the block matrix `kktOrientationMatrix` has the same nonzero determinant sign `s ∈ {-1, 1}`. -/
def HasSCOC {n m : ℕ} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (g : ι → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ J ∈ scocIndexFamilies F g xBar yBar,
      ∀ lam ∈ lowerMultiplierSet F g xBar yBar,
        (∀ i, lam i ≠ 0 → i ∈ J) →
        let L_y : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
          fun y ↦ F (xBar, y) + ∑ i, lam i • ∇ (fun z ↦ g i (xBar, z)) y
        let H_y : Matrix (Fin m) (Fin m) ℝ :=
          fun a b ↦ (fderiv ℝ L_y yBar (EuclideanSpace.single b 1)).ofLp a
        let G_J : Matrix (Fin m) J ℝ :=
          fun a j ↦ (∇ (fun z ↦ g j.1 (xBar, z)) yBar).ofLp a
        0 < s * (kktOrientationMatrix H_y G_J).det

/-- The directional critical cone `𝒦(xBar, lam; dx)` associated with a multiplier
`lam ∈ lowerMultiplierSet F g xBar yBar` and upper-level direction `dx`. -/
def criticalCone [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y] [CompleteSpace E_y]
    (g : ι → E_x × E_y → ℝ) (xBar : E_x) (yBar : E_y) (lam : ι → ℝ) (dx : E_x) : Set E_y :=
  {dy | (∀ i ∈ activeConstraintSet g xBar yBar, lam i = 0 →
      inner ℝ (∇ (fun w ↦ g i (w, yBar)) xBar) dx +
        inner ℝ (∇ (fun z ↦ g i (xBar, z)) yBar) dy ≤ 0) ∧
    (∀ i, 0 < lam i →
      inner ℝ (∇ (fun w ↦ g i (w, yBar)) xBar) dx +
        inner ℝ (∇ (fun z ↦ g i (xBar, z)) yBar) dy = 0)}

/-- The critical multiplier set `ℳ^c(xBar; dx)` maximizing
`lam ↦ ∑ i, lam i * ⟪∇_x g_i(xBar, yBar), dx⟫` over `lowerMultiplierSet F g xBar yBar`. -/
def criticalMultiplierSet [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y] [CompleteSpace E_y] [Fintype ι]
    (F : E_x × E_y → E_y) (g : ι → E_x × E_y → ℝ) (xBar : E_x) (yBar : E_y) (dx : E_x) :
    Set (ι → ℝ) :=
  {lam ∈ lowerMultiplierSet F g xBar yBar |
    ∀ μ ∈ lowerMultiplierSet F g xBar yBar,
      ∑ i, μ i * inner ℝ (∇ (fun w ↦ g i (w, yBar)) xBar) dx ≤
        ∑ i, lam i * inner ℝ (∇ (fun w ↦ g i (w, yBar)) xBar) dx}

/-- Linearized affine variational inequality for the directional derivative `dyVec` along `dxVec`
at multiplier `lam`. -/
def IsLinearizedAVISol [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y] [CompleteSpace E_y] [Fintype ι]
    (F : E_x × E_y → E_y) (g : ι → E_x × E_y → ℝ) (xBar : E_x) (yBar : E_y)
    (lam : ι → ℝ) (dxVec : E_x) (dyVec : E_y) : Prop :=
  let L : E_x × E_y → E_y :=
    fun p ↦ F p + ∑ i, lam i • ∇ (fun z ↦ g i (p.1, z)) p.2
  GameTheory.IsVariationalInequalitySol (criticalCone g xBar yBar lam dxVec)
    (fun w ↦ fderiv ℝ (fun u ↦ L (u, yBar)) xBar dxVec +
      fderiv ℝ (fun z ↦ L (xBar, z)) yBar w) dyVec

/-- Affine subspace `ℒ(xBar, dx)` of directions `dy` consistent with equalities along all
active constraints `i ∈ activeConstraintSet g xBar yBar`. -/
def equalityConsistentSubspace [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x]
    [CompleteSpace E_x] [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    [CompleteSpace E_y] (g : ι → E_x × E_y → ℝ) (xBar : E_x) (yBar : E_y) (dx : E_x) :
    Set E_y :=
  {dy | ∀ i ∈ activeConstraintSet g xBar yBar,
    inner ℝ (∇ (fun w ↦ g i (w, yBar)) xBar) dx +
      inner ℝ (∇ (fun z ↦ g i (xBar, z)) yBar) dy = 0}

end StructuralHypotheses

/-! ### 4. Polyhedral Sets and AVI-Constrained MPECs (MPAEC) -/

section PolyhedralAVIMPEC

/-- A subset `S` of a real normed space `E` is **polyhedral** if it is the intersection of
finitely many closed affine half-spaces `{z | L k z ≤ c k}`. -/
def IsPolyhedralSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E) : Prop :=
  ∃ (p : ℕ) (L : Fin p → StrongDual ℝ E) (c : Fin p → ℝ), S = {z | ∀ k, L k z ≤ c k}

/-- Definitional unfolding of `IsPolyhedralSet`. -/
theorem isPolyhedralSet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E) :
    IsPolyhedralSet S =
      ∃ (p : ℕ) (L : Fin p → StrongDual ℝ E) (c : Fin p → ℝ), S = {z | ∀ k, L k z ≤ c k} := rfl

/-- The lower-level polyhedral constraint set `C(x) = {y | D x + E y + b ≤ 0}` of an
AVI-constrained MPEC (`eq:mpaec`). -/
def aviLowerConstraintSet {n m ℓ : ℕ}
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | ∀ i, (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i ≤ 0}

/-- The lower-level affine VI mapping `y ↦ P x + Q y + q` (`eq:mpaec`). -/
def aviLowerMap {n m : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Matrix.mulVec P x.ofLp + Matrix.mulVec Q y.ofLp + q)

/-- Feasible region `ℱ` of the AVI-constrained MPEC (`eq:mpaec`):
`{(x, y) ∈ Z | y solves VI(P x + Q · + q, {y' | D x + E y' + b ≤ 0})}`. -/
def aviMpecFeasibleSet {n m ℓ : ℕ}
    (Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {p | p ∈ Z ∧
    GameTheory.IsVariationalInequalitySol (aviLowerConstraintSet D E b p.1)
      (aviLowerMap P Q q p.1) p.2}

/-- Lower-level KKT multiplier set `ℳ(x, y)` for the AVI-constrained MPEC (`eq:avi-kkt`). -/
def aviLowerMultiplierSet {n m ℓ : ℕ}
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Set (Fin ℓ → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧
    (∀ i, (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i ≤ 0) ∧
    Matrix.mulVec P x.ofLp + Matrix.mulVec Q y.ofLp + q + Matrix.mulVec E.transpose lam = 0 ∧
    ∀ i, lam i * (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i = 0}

/-- Directional critical cone `𝒦(z, lam; dx)` of the lower-level AVI at `z = (x, y)` with
multiplier `lam` and upper-level direction `dx`. -/
def aviCriticalCone {n m ℓ : ℕ}
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (lam : Fin ℓ → ℝ) (dx : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {dy | (∀ i, (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i = 0 → lam i = 0 →
      (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i ≤ 0) ∧
    (∀ i, 0 < lam i →
      (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i = 0)}

/-- MPEC linearized cone `ℒ(zBar; ℱ)` for an AVI-constrained MPEC (Proposition 2.1 / Luo–Pang–Ralph
Proposition 4.1.1): directions `(dx, dy) ∈ posTangentConeAt Z zBar` for which there exists a
lower-level multiplier `lam ∈ aviLowerMultiplierSet ... zBar.1 zBar.2` such that `dy` solves the
linearized affine variational inequality `AVI(P dx + Q ·, 𝒦(zBar, lam; dx))`. -/
def aviMpecLinearizedCone {n m ℓ : ℕ}
    (Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (zBar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {d | d ∈ posTangentConeAt Z zBar ∧
    ∃ lam ∈ aviLowerMultiplierSet D E b P Q q zBar.1 zBar.2,
      GameTheory.IsVariationalInequalitySol
        (aviCriticalCone D E b zBar.1 zBar.2 lam d.1)
        (fun w ↦ WithLp.toLp 2 (Matrix.mulVec P d.1.ofLp + Matrix.mulVec Q w.ofLp)) d.2}

end PolyhedralAVIMPEC

end Papers.arxiv_2604_20988
