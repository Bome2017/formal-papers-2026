module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingsong Wang, Jiaxing He, Bingzhe Hou,
   Tieru Wu, Yang Cao, Cailing Yao, "G-LoG Bi-filtration for Medical Image Classification",
   arXiv:2602.18329 (v1), https://arxiv.org/abs/2602.18329v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Papers.arxiv_2602_18329.EssentialSingleParameter
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Topology.Homotopy.PuncturedStarConvex

/-!
# Two-Disk Geometric Instance and Negative-Threshold Counterexample on `ℝ^2`

This module formalizes the Figure 3 two-disk geometric instantiation of Example 1.1
("Essential single-parameter", lines 152–184) of Qingsong Wang, Jiaxing He, Bingzhe Hou,
Tieru Wu, Yang Cao, and Cailing Yao,
*G-LoG Bi-filtration for Medical Image Classification* (`arXiv:2602.18329v1`) under standard Lean
axioms:

1. **Concrete two-disk configuration in `EuclideanSpace ℝ (Fin 2)`**:
   two disjoint compact unit disks `twoDiskM = Metric.closedBall 0 1` and
   `twoDiskN = Metric.closedBall (3, 0) 1` (compact 2-dimensional closed balls with nonempty
   interiors) equipped with continuous radial cone bump functions
   `twoDiskBump₁, twoDiskBump₂ : EuclideanSpace ℝ (Fin 2) → ℝ` satisfying every standing and local
   hypothesis of Example 1.1 (`f ≥ 0` on `M`, `f = 0` on `Mᶜ`, `g ≥ 0` on `N`, `g = 0` on `Nᶜ`).
2. **Intended-domain non-vacuity at nonnegative threshold `(i, j) = (0, 0)`**:
   over any nontrivial commutative ring `R`, the degree-1 singular homology modules
   `H_1(M_0; R)`, `H_1(N_0; R)`, and `H_1(M_0 ∩ N_0; R)` are genuinely non-zero, demonstrating
   non-degenerate direct-sum decomposition via `essentialSingleParamHomologyIso`.
3. **Negative-threshold counterexample at `(i, j) = (-1, 0)`**:
   at `(i, j) = (-1, 0)`, both the unrestricted covering claim `M_{-1} ∪ N_0 = ℝ^2` and the
   unrestricted isomorphism `H_1(M_{-1} ∩ N_0; R) ≅ H_1(M_{-1}; R) ⊞ H_1(N_0; R)` fail over every
   nontrivial commutative ring `R`, showing the necessity of the nonnegative threshold restriction
   `0 ≤ i, j`.

## Main declarations

- `Papers.arxiv_2602_18329.twoDiskCenter₁`, `Papers.arxiv_2602_18329.twoDiskCenter₂`,
  `Papers.arxiv_2602_18329.twoDiskM`, `Papers.arxiv_2602_18329.twoDiskN`,
  `Papers.arxiv_2602_18329.coneBump`, `Papers.arxiv_2602_18329.twoDiskBump₁`,
  `Papers.arxiv_2602_18329.twoDiskBump₂`:
  two-disk configuration and continuous radial cone bump functions on `ℝ^2`.
- `Papers.arxiv_2602_18329.isCompact_twoDiskM`, `Papers.arxiv_2602_18329.isCompact_twoDiskN`,
  `Papers.arxiv_2602_18329.disjoint_twoDiskM_twoDiskN`,
  `Papers.arxiv_2602_18329.continuous_twoDiskBump₁`,
  `Papers.arxiv_2602_18329.continuous_twoDiskBump₂`,
  `Papers.arxiv_2602_18329.twoDiskBump₁_nonneg`,
  `Papers.arxiv_2602_18329.twoDiskBump₁_eq_zero_outside`,
  `Papers.arxiv_2602_18329.twoDiskBump₂_nonneg`,
  `Papers.arxiv_2602_18329.twoDiskBump₂_eq_zero_outside`:
  verification of every hypothesis of Example 1.1.
- `Papers.arxiv_2602_18329.twoDisk_not_isZero_H1_M_zero`,
  `Papers.arxiv_2602_18329.twoDisk_not_isZero_H1_N_zero`,
  `Papers.arxiv_2602_18329.twoDisk_not_isZero_H1_inter_zero_zero`:
  non-vanishing `H_1` witnesses at `(0, 0)`.
- `Papers.arxiv_2602_18329.twoDisk_union_ne_univ_at_neg_one_zero`,
  `Papers.arxiv_2602_18329.twoDisk_isZero_H1_inter_at_neg_one_zero`,
  `Papers.arxiv_2602_18329.twoDisk_isEmpty_iso_at_neg_one_zero`:
  negative-threshold counterexamples at `(-1, 0)`.

## Source correspondence

* Source file: `G-LoG_ams_arxiv.tex` (Section 1.2, Example 1.1,
  lines 152–170, and Figure 3 `essential_1_para_2.png`):
  - Lines 154–164 (Figure 3 two disjoint compact disks in $\mathbb{R}^2$ with continuous
    nonnegative bump functions $f, g$): `twoDiskCenter₁`, `twoDiskCenter₂`, `twoDiskM`,
    `twoDiskN`, `twoDiskBump₁`, `twoDiskBump₂`, and hypothesis verification theorems.
  - Lines 165–170 (intended-domain non-vanishing at $(0, 0)$ and negative-threshold
    counterexample at $(-1, 0)$): `twoDisk_not_isZero_H1_M_zero`, `twoDisk_not_isZero_H1_N_zero`,
    `twoDisk_not_isZero_H1_inter_zero_zero`, `twoDisk_union_ne_univ_at_neg_one_zero`,
    `twoDisk_isZero_H1_inter_at_neg_one_zero`, `twoDisk_isEmpty_iso_at_neg_one_zero`.

## Formalization Notes

* `G-LoG_ams_arxiv.tex`, Example 1.1, lines 165–170
  (`arXiv:2602.18329v1`): `twoDisk_union_ne_univ_at_neg_one_zero` and
  `twoDisk_isEmpty_iso_at_neg_one_zero` prove that on the Figure 3 two-disk configuration in
  $\mathbb{R}^2$, at $(i, j) = (-1, 0)$ one has $\mathcal{M}_{-1} \cup \mathcal{N}_0 \ne
  \mathbb{R}^2$ and there is no isomorphism between $H_1(\mathcal{M}_{-1} \cap \mathcal{N}_0; R)$
  and $H_1(\mathcal{M}_{-1}; R) \oplus H_1(\mathcal{N}_0; R)$ over any nontrivial commutative
  ring $R$.
-/

public section

open CategoryTheory Limits Topology

universe u

namespace Papers.arxiv_2602_18329

section TwoDiskInstanceAndCounterexample

/-- First disk center `c₁ = 0` in `EuclideanSpace ℝ (Fin 2)`. -/
def twoDiskCenter₁ : EuclideanSpace ℝ (Fin 2) := 0

/-- Second disk center `c₂ = (3, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoDiskCenter₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3

@[simp, grind =] lemma twoDiskCenter₂_apply_zero : twoDiskCenter₂ 0 = 3 := by
  simp [twoDiskCenter₂]

@[simp, grind =] lemma twoDiskCenter₂_apply_one : twoDiskCenter₂ 1 = 0 := by
  simp [twoDiskCenter₂]

/-- First compact disk $\mathcal{M} = \overline{B}(c_1, 1) \subseteq \mathbb{R}^2$. -/
noncomputable def twoDiskM : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall twoDiskCenter₁ 1

/-- Second compact disk $\mathcal{N} = \overline{B}(c_2, 1) \subseteq \mathbb{R}^2$. -/
noncomputable def twoDiskN : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall twoDiskCenter₂ 1

/-- Compactness of `twoDiskM`. -/
theorem isCompact_twoDiskM : IsCompact twoDiskM :=
  isCompact_closedBall twoDiskCenter₁ 1

/-- Compactness of `twoDiskN`. -/
theorem isCompact_twoDiskN : IsCompact twoDiskN :=
  isCompact_closedBall twoDiskCenter₂ 1

/-- Nonempty interior of `twoDiskM` (contains its center `twoDiskCenter₁`). -/
theorem twoDiskCenter₁_mem_interior_twoDiskM : twoDiskCenter₁ ∈ interior twoDiskM := by
  have hsub : Metric.ball twoDiskCenter₁ 1 ⊆ twoDiskM := Metric.ball_subset_closedBall
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)

/-- Nonempty interior of `twoDiskN` (contains its center `twoDiskCenter₂`). -/
theorem twoDiskCenter₂_mem_interior_twoDiskN : twoDiskCenter₂ ∈ interior twoDiskN := by
  have hsub : Metric.ball twoDiskCenter₂ 1 ⊆ twoDiskN := Metric.ball_subset_closedBall
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)

/-- Disjointness of `twoDiskM` and `twoDiskN` in `ℝ^2`. -/
theorem disjoint_twoDiskM_twoDiskN : Disjoint twoDiskM twoDiskN := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx₁, hx₂⟩
  rw [twoDiskM, Metric.mem_closedBall, twoDiskCenter₁, dist_zero_right] at hx₁
  rw [twoDiskN, Metric.mem_closedBall, dist_eq_norm] at hx₂
  have h0 : |x 0| ≤ 1 := by
    have := (PiLp.norm_apply_le (p := 2) x 0).trans hx₁
    rwa [Real.norm_eq_abs] at this
  have h3 : |x 0 - 3| ≤ 1 := by
    have := (PiLp.norm_apply_le (p := 2) (x - twoDiskCenter₂) 0).trans hx₂
    simpa only [PiLp.sub_apply, twoDiskCenter₂_apply_zero, Real.norm_eq_abs] using this
  linarith [(abs_le.mp h0).2, (abs_le.mp h3).1]

/-- Radial cone bump function `coneBump c x = max 0 (1 - dist x c)` centered at `c ∈ ℝ^2` with
support in `Metric.closedBall c 1`. -/
noncomputable def coneBump (c x : EuclideanSpace ℝ (Fin 2)) : ℝ := max 0 (1 - dist x c)

/-- Definitional unfolding of `coneBump`. -/
lemma coneBump_def (c x : EuclideanSpace ℝ (Fin 2)) : coneBump c x = max 0 (1 - dist x c) := by
  rfl

@[continuity, fun_prop]
theorem continuous_coneBump (c : EuclideanSpace ℝ (Fin 2)) : Continuous (coneBump c) :=
  continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

theorem coneBump_nonneg (c x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ coneBump c x :=
  le_max_left 0 _

theorem coneBump_eq_zero_of_notMem_closedBall (c : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Metric.closedBall c 1) : coneBump c x = 0 := by
  rw [Metric.mem_closedBall, not_le] at hx
  exact max_eq_left (by linarith)

@[simp]
theorem coneBump_self (c : EuclideanSpace ℝ (Fin 2)) : coneBump c c = 1 := by
  simp [coneBump]

/-- First bump filter function `twoDiskBump₁ = coneBump twoDiskCenter₁` on `ℝ^2`. -/
noncomputable def twoDiskBump₁ : EuclideanSpace ℝ (Fin 2) → ℝ := coneBump twoDiskCenter₁

/-- Second bump filter function `twoDiskBump₂ = coneBump twoDiskCenter₂` on `ℝ^2`. -/
noncomputable def twoDiskBump₂ : EuclideanSpace ℝ (Fin 2) → ℝ := coneBump twoDiskCenter₂

/-- Continuity of `twoDiskBump₁`. -/
theorem continuous_twoDiskBump₁ : Continuous twoDiskBump₁ :=
  continuous_coneBump twoDiskCenter₁

/-- Continuity of `twoDiskBump₂`. -/
theorem continuous_twoDiskBump₂ : Continuous twoDiskBump₂ :=
  continuous_coneBump twoDiskCenter₂

/-- Nonnegativity of `twoDiskBump₁` on `twoDiskM`. -/
theorem twoDiskBump₁_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ twoDiskBump₁ x :=
  coneBump_nonneg twoDiskCenter₁ x

/-- Vanishing of `twoDiskBump₁` outside `twoDiskM`. -/
theorem twoDiskBump₁_eq_zero_outside {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ twoDiskM) :
    twoDiskBump₁ x = 0 :=
  coneBump_eq_zero_of_notMem_closedBall twoDiskCenter₁ hx

/-- Nonnegativity of `twoDiskBump₂` on `twoDiskN`. -/
theorem twoDiskBump₂_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ twoDiskBump₂ x :=
  coneBump_nonneg twoDiskCenter₂ x

/-- Vanishing of `twoDiskBump₂` outside `twoDiskN`. -/
theorem twoDiskBump₂_eq_zero_outside {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ twoDiskN) :
    twoDiskBump₂ x = 0 :=
  coneBump_eq_zero_of_notMem_closedBall twoDiskCenter₂ hx

/-- Characterization of the zero sublevel set `{x | coneBump c x ≤ 0}`: a point `x ∈ ℝ^2` has
`coneBump c x ≤ 0` if and only if `1 ≤ dist x c`. -/
theorem mem_sublevel_coneBump_zero_iff (c x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ {y : EuclideanSpace ℝ (Fin 2) | coneBump c y ≤ 0} ↔ 1 ≤ dist x c := by
  simp only [Set.mem_ofPred_eq, coneBump, max_le_iff, le_refl, true_and, sub_nonpos]

private lemma sublevel_coneBump_zero_subset_compl_singleton (c : EuclideanSpace ℝ (Fin 2)) :
    {y : EuclideanSpace ℝ (Fin 2) | coneBump c y ≤ 0} ⊆
      ({c}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rw [mem_sublevel_coneBump_zero_iff] at hx
  rw [Set.mem_compl_singleton_iff]
  rintro rfl
  rw [dist_self] at hx
  linarith

private noncomputable def sphereToSublevelConeBumpZero (c : EuclideanSpace ℝ (Fin 2)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      {y : EuclideanSpace ℝ (Fin 2) | coneBump c y ≤ 0}) where
  toFun z := ⟨(TauCeti.complSingletonHomotopyEquivSphere c).symm z, by
    rw [mem_sublevel_coneBump_zero_iff,
      TauCeti.coe_complSingletonHomotopyEquivSphere_symm_apply,
      dist_eq_norm, add_sub_cancel_right, norm_eq_of_mem_sphere z]⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (TauCeti.complSingletonHomotopyEquivSphere c).invFun.continuous) _

private noncomputable def sublevelConeBumpZeroToSphere (c : EuclideanSpace ℝ (Fin 2)) :
    C({y : EuclideanSpace ℝ (Fin 2) | coneBump c y ≤ 0},
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (TauCeti.complSingletonHomotopyEquivSphere c).toFun.comp
    (ContinuousMap.inclusion (sublevel_coneBump_zero_subset_compl_singleton c))

private lemma sphereToSublevelConeBumpZero_comp_retraction (c : EuclideanSpace ℝ (Fin 2)) :
    TopCat.ofHom (sphereToSublevelConeBumpZero c) ≫
      TopCat.ofHom (sublevelConeBumpZeroToSphere c) =
      𝟙 (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  refine TopCat.ext fun z ↦ Subtype.ext ?_
  change ((TauCeti.complSingletonHomotopyEquivSphere c
    (ContinuousMap.inclusion (sublevel_coneBump_zero_subset_compl_singleton c)
      (sphereToSublevelConeBumpZero c z)) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2)) =
    (z : EuclideanSpace ℝ (Fin 2))
  rw [TauCeti.coe_complSingletonHomotopyEquivSphere_apply]
  change ‖((TauCeti.complSingletonHomotopyEquivSphere c).symm z : EuclideanSpace ℝ (Fin 2)) - c‖⁻¹ •
      (((TauCeti.complSingletonHomotopyEquivSphere c).symm z : EuclideanSpace ℝ (Fin 2)) - c) =
    (z : EuclideanSpace ℝ (Fin 2))
  rw [TauCeti.coe_complSingletonHomotopyEquivSphere_symm_apply, add_sub_cancel_right,
    norm_eq_of_mem_sphere z, inv_one, one_smul]

/-- Over any nontrivial commutative ring `R`, the first singular homology
`H_1({y ∈ ℝ^2 | coneBump c y ≤ 0}; R)` of the exterior of the open unit disk centered at `c` is
not zero. -/
theorem not_isZero_H1_sublevel_coneBump_zero (R : Type u) [CommRing R] [Nontrivial R]
    (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).obj
        (TopCat.of {y : EuclideanSpace ℝ (Fin 2) | coneBump c y ≤ 0})) := by
  intro hzero
  let F : TopCat.{0} ⥤ ModuleCat.{u} R :=
    (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)
  have hS1_zero : IsZero (F.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) := by
    rw [IsZero.iff_id_eq_zero, ← F.map_id,
      ← sphereToSublevelConeBumpZero_comp_retraction c, F.map_comp]
    rw [hzero.eq_of_src (F.map (TopCat.ofHom (sublevelConeBumpZeroToSphere c))) 0, comp_zero]
  let eS1 : F.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≅
      ModuleCat.of R R :=
    ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) 0).app _).symm ≪≫
      TauCeti.reducedSingularHomologySphereIso (ModuleCat.of R R)
        (EuclideanSpace.basisFun (Fin 2) ℝ)
  have hR_zero : IsZero (ModuleCat.of R R) := hS1_zero.of_iso eS1.symm
  have : Subsingleton R := ModuleCat.isZero_iff_subsingleton.mp hR_zero
  exact false_of_nontrivial_of_subsingleton R

/-- Non-vanishing of `H_1(M_sublevel twoDiskBump₁ 0; R)` over any nontrivial commutative ring
`R`. -/
theorem twoDisk_not_isZero_H1_M_zero (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsZero ((singleParamPersistenceModule R 1 twoDiskBump₁).obj 0) :=
  not_isZero_H1_sublevel_coneBump_zero R twoDiskCenter₁

/-- Non-vanishing of `H_1(N_sublevel twoDiskBump₂ 0; R)` over any nontrivial commutative ring
`R`. -/
theorem twoDisk_not_isZero_H1_N_zero (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsZero ((singleParamPersistenceModule R 1 twoDiskBump₂).obj 0) :=
  not_isZero_H1_sublevel_coneBump_zero R twoDiskCenter₂

/-- Intended-domain non-vacuity witness at nonnegative threshold `(i, j) = (0, 0)`: over any
nontrivial commutative ring `R`, the intersection homology
`H_1(M_sublevel twoDiskBump₁ 0 ∩ N_sublevel twoDiskBump₂ 0; R)` is non-zero and decomposes
isomorphically as the direct sum of two non-zero homology modules via
`essentialSingleParamHomologyIso`. -/
theorem twoDisk_not_isZero_H1_inter_zero_zero (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).obj
        (TopCat.of ↥(M_sublevel twoDiskBump₁ 0 ∩ N_sublevel twoDiskBump₂ 0))) := by
  intro hzero
  have hbiprod : IsZero
      ((singleParamPersistenceModule R 1 twoDiskBump₁).obj 0 ⊞
        (singleParamPersistenceModule R 1 twoDiskBump₂).obj 0) :=
    hzero.of_iso
      (essentialSingleParamHomologyIso R isCompact_twoDiskM isCompact_twoDiskN
        disjoint_twoDiskM_twoDiskN (fun _ hx ↦ twoDiskBump₁_eq_zero_outside hx)
        (fun _ hx ↦ twoDiskBump₂_eq_zero_outside hx) le_rfl le_rfl le_rfl).symm
  have hN : IsZero ((singleParamPersistenceModule R 1 twoDiskBump₂).obj 0) := by
    rw [IsZero.iff_id_eq_zero,
      ← Limits.biprod.inr_snd (X := (singleParamPersistenceModule R 1 twoDiskBump₁).obj 0)]
    rw [hbiprod.eq_of_src Limits.biprod.snd 0, comp_zero]
  exact twoDisk_not_isZero_H1_N_zero R hN

/-- At threshold `j = 0`, the center `twoDiskCenter₂` does not belong to
`N_sublevel twoDiskBump₂ 0` since `twoDiskBump₂ twoDiskCenter₂ = 1 > 0`. -/
theorem twoDiskCenter₂_notMem_N_sublevel_zero :
    twoDiskCenter₂ ∉ N_sublevel twoDiskBump₂ 0 := by
  rw [mem_N_sublevel_iff, twoDiskBump₂, coneBump_self]
  norm_num

/-- Negative-threshold counterexample to the unrestricted covering claim
$\mathbb{R}^n = \mathcal{M}_i \cup \mathcal{N}_j$ for $i, j \in \mathbb{R}$: on the two-disk
configuration at `(i, j) = (-1, 0)`,
`M_sublevel twoDiskBump₁ (-1) ∪ N_sublevel twoDiskBump₂ 0 ≠ Set.univ`. -/
theorem twoDisk_union_ne_univ_at_neg_one_zero :
    M_sublevel twoDiskBump₁ (-1) ∪ N_sublevel twoDiskBump₂ 0 ≠ Set.univ := by
  have hempty : M_sublevel twoDiskBump₁ (-1) = ∅ :=
    M_sublevel_eq_empty_of_neg (fun x _ ↦ twoDiskBump₁_nonneg x)
      (fun _ hx ↦ twoDiskBump₁_eq_zero_outside hx) (by norm_num : (-1 : ℝ) < 0)
  rw [hempty, Set.empty_union]
  intro h
  exact twoDiskCenter₂_notMem_N_sublevel_zero (h.symm ▸ Set.mem_univ twoDiskCenter₂)

/-- At negative threshold `(i, j) = (-1, 0)`, the intersection
`M_sublevel twoDiskBump₁ (-1) ∩ N_sublevel twoDiskBump₂ 0` is empty, so its first singular homology
vanishes (`IsZero`). -/
theorem twoDisk_isZero_H1_inter_at_neg_one_zero (R : Type u) [CommRing R] :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).obj
        (TopCat.of ↥(M_sublevel twoDiskBump₁ (-1) ∩ N_sublevel twoDiskBump₂ 0))) := by
  have hemptyM : M_sublevel twoDiskBump₁ (-1) = ∅ :=
    M_sublevel_eq_empty_of_neg (fun x _ ↦ twoDiskBump₁_nonneg x)
      (fun _ hx ↦ twoDiskBump₁_eq_zero_outside hx) (by norm_num : (-1 : ℝ) < 0)
  have hempty : M_sublevel twoDiskBump₁ (-1) ∩ N_sublevel twoDiskBump₂ 0 = ∅ := by
    rw [hemptyM, Set.empty_inter]
  have : IsEmpty ↥(M_sublevel twoDiskBump₁ (-1) ∩ N_sublevel twoDiskBump₂ 0) :=
    Set.isEmpty_coe_sort.mpr hempty
  exact (TauCeti.isZero_reducedSingularHomologyFunctor_of_isEmpty (ModuleCat.of R R)
    (TopCat.of ↥(M_sublevel twoDiskBump₁ (-1) ∩ N_sublevel twoDiskBump₂ 0)) 1).of_iso
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) 0).app _).symm

/-- Negative-threshold counterexample to the unrestricted homology decomposition
$H_k(\mathcal{M}_i \cap \mathcal{N}_j) \cong H_k(\mathcal{M}_i) \oplus H_k(\mathcal{N}_j)$:
on the Figure 3 two-disk configuration at `(i, j) = (-1, 0)` and `k = 1`, over any nontrivial
commutative ring `R`, there is no isomorphism between
`H_1(M_sublevel twoDiskBump₁ (-1) ∩ N_sublevel twoDiskBump₂ 0; R)` and
`H_1(M_sublevel twoDiskBump₁ (-1); R) ⊞ H_1(N_sublevel twoDiskBump₂ 0; R)`. -/
theorem twoDisk_isEmpty_iso_at_neg_one_zero (R : Type u) [CommRing R] [Nontrivial R] :
    IsEmpty
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 1).obj
          (ModuleCat.of R R)).obj
            (TopCat.of ↥(M_sublevel twoDiskBump₁ (-1) ∩ N_sublevel twoDiskBump₂ 0))) ≅
        ((singleParamPersistenceModule R 1 twoDiskBump₁).obj (-1) ⊞
          (singleParamPersistenceModule R 1 twoDiskBump₂).obj 0)) := by
  refine ⟨fun e ↦ ?_⟩
  have hbiprod : IsZero
      ((singleParamPersistenceModule R 1 twoDiskBump₁).obj (-1) ⊞
        (singleParamPersistenceModule R 1 twoDiskBump₂).obj 0) :=
    (twoDisk_isZero_H1_inter_at_neg_one_zero R).of_iso e.symm
  have hN : IsZero ((singleParamPersistenceModule R 1 twoDiskBump₂).obj 0) := by
    rw [IsZero.iff_id_eq_zero,
      ← Limits.biprod.inr_snd (X := (singleParamPersistenceModule R 1 twoDiskBump₁).obj (-1))]
    rw [hbiprod.eq_of_src Limits.biprod.snd 0, comp_zero]
  exact twoDisk_not_isZero_H1_N_zero R hN

end TwoDiskInstanceAndCounterexample

end Papers.arxiv_2602_18329
