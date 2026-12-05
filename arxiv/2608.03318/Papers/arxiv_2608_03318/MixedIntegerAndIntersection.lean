module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Sebastian Pokutta, "Joint-Range
   Inequalities for Nonconvex QCQPs", arXiv:2608.03318, https://arxiv.org/abs/2608.03318.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2608_03318.Defs
import all Papers.arxiv_2608_03318.Defs

/-!
# Mixed-Integer Rounding Prototypes and Project-then-Lift Intersection Cuts

Formalization of Sections 2 and 3 of Liding Xu and Sebastian Pokutta,
*Joint-Range Inequalities for Nonconvex QCQPs* (`arXiv:2608.03318`).

## Main declarations

- `simpleMIR_valid`, `convexHull_simpleMISet`: validity of the simple mixed-integer rounding
  (MIR) inequality and exact convex hull description of $Y_{\mathrm{MI}}$ (Lemma `lem:MIR`).
- `mirAffineMap`, `mir_as_lifted_cone`, `alternativeMIR_valid`: project-then-lift derivation of
  the MIR inequality on $(\mathbb{R}^{n_N} \times \mathbb{Z}^{n_I}) \cap P$
  (Lemma `lem:alternative-mir` and Remark `rem:mir-projected`).
- `simpleRounding_valid`, `chvatal_rounding_valid`: specialization to $y_2 = 0$ yielding simple
  rounding and Chv\'atal inequalities (Remark `rem:mir-vs-chvatal`).
- `simplicialCone`, `simplicialRay`, `simplicialCone_eq_raySpan`, `intersectionCut_valid`:
  hyperplane and ray representations of simplicial cones and validity of intersection cuts
  (Section 3).
- `liftedIntersectionCut_valid`, `isSFree_preimage_of_surjective_affine`: project-then-lift
  intersection cuts and preimage $S$-freeness under surjective affine maps
  (Theorems `thm:lifted-intersection-cut` and `thm:preimage-free`).
- `mirInterval`, `mirSlackFreeSet`, `mir_as_liftedIntersectionCut`: slack-space intersection cut
  interpretation of the simple MIR inequality (Remark `rem:mir-as-lifted-intersection-cut`).

## Source correspondence

- `main.tex`, Sections 2–3 (`lem:MIR`, `eq:MIR`,
  `lem:alternative-mir`, `eq:alternative-mir-form`, `eq:alternative-mir`, `rem:mir-projected`,
  `eq:mir-affine-map`, `rem:mir-vs-chvatal`, `eq:rounding`, `eq:integer-set`,
  `eq:chvatal-inequality`, `eq:intersection-cone`, `eq:intersection-step-length`,
  `eq:intersection-cut`, `thm:lifted-intersection-cut`, `eq:lifted-intersection-cut`,
  `thm:preimage-free`, `rem:mir-as-lifted-intersection-cut`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_03318

open scoped InnerProductSpace RealInnerProductSpace ENNReal Matrix

noncomputable section

public section

/-! ### Section 2: Mixed-Integer Rounding Prototypes -/

/-- Decomposition $Y_{\mathrm{MI}} = (\mathbb{Z} \times \mathbb{R}) \cap K_{\mathrm{MI}}$. -/
theorem simpleMISet_eq_inter (π₀ : ℝ) :
    simpleMISet π₀ = {y : ℝ × ℝ | ∃ z : ℤ, (z : ℝ) = y.1} ∩ simpleMICone π₀ := by
  ext y
  simp only [mem_simpleMISet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_simpleMICone_iff]
  exact ⟨fun ⟨hz, hy2, hle⟩ ↦ ⟨hz, by linarith, hy2⟩,
    fun ⟨hz, hsub, hy2⟩ ↦ ⟨hz, hy2, by linarith⟩⟩

/-- Simple mixed-integer rounding (MIR) inequality `eq:MIR` (Lemma `lem:MIR`). -/
theorem simpleMIR_valid (π₀ : ℝ) {y : ℝ × ℝ} (hy : y ∈ simpleMISet π₀) :
    y.1 ≤ ↑⌊π₀⌋ + y.2 / (1 - (π₀ - ↑⌊π₀⌋)) := by
  rw [mem_simpleMISet_iff] at hy
  rcases hy with ⟨⟨z, hzEq⟩, hy2, hle⟩
  rw [← hzEq] at *
  have hf0_nonneg : 0 ≤ π₀ - ↑⌊π₀⌋ := sub_nonneg.mpr (Int.floor_le π₀)
  have hden_pos : 0 < 1 - (π₀ - ↑⌊π₀⌋) :=
    sub_pos.mpr (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one π₀))
  by_cases hz : z ≤ ⌊π₀⌋
  · have hzR : (z : ℝ) ≤ ↑⌊π₀⌋ := Int.cast_le.mpr hz
    linarith [div_nonneg hy2 hden_pos.le]
  · push Not at hz
    have hz1R : (↑⌊π₀⌋ : ℝ) + 1 ≤ (z : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hz
    rw [← sub_le_iff_le_add', le_div_iff₀ hden_pos]
    nlinarith

/-- Exact convex hull description of $Y_{\mathrm{MI}}$ (Lemma `lem:MIR`). -/
theorem convexHull_simpleMISet (π₀ : ℝ) :
    convexHull ℝ (simpleMISet π₀) =
      {y ∈ simpleMICone π₀ | y.1 ≤ ↑⌊π₀⌋ + y.2 / (1 - (π₀ - ↑⌊π₀⌋))} := by
  have hf0_nonneg : 0 ≤ π₀ - ↑⌊π₀⌋ := sub_nonneg.mpr (Int.floor_le π₀)
  have hden_pos : 0 < 1 - (π₀ - ↑⌊π₀⌋) :=
    sub_pos.mpr (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one π₀))
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro y hy
      refine ⟨?_, simpleMIR_valid π₀ hy⟩
      rw [simpleMISet_eq_inter] at hy
      exact hy.2
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, mem_simpleMICone_iff, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
      refine ⟨⟨by linarith [mul_le_mul_of_nonneg_left hx.1.1 ha,
          mul_le_mul_of_nonneg_left hy.1.1 hb,
          show a * π₀ + b * π₀ = π₀ by linear_combination π₀ * hab],
        by nlinarith [hx.1.2, hy.1.2]⟩, ?_⟩
      have hx2 := (le_div_iff₀ hden_pos).mp (sub_le_iff_le_add'.mpr hx.2)
      have hy2 := (le_div_iff₀ hden_pos).mp (sub_le_iff_le_add'.mpr hy.2)
      rw [← sub_le_iff_le_add', le_div_iff₀ hden_pos]
      linarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb,
        show (a * x.1 + b * y.1 - ↑⌊π₀⌋) * (1 - (π₀ - ↑⌊π₀⌋)) =
          a * ((x.1 - ↑⌊π₀⌋) * (1 - (π₀ - ↑⌊π₀⌋))) +
          b * ((y.1 - ↑⌊π₀⌋) * (1 - (π₀ - ↑⌊π₀⌋))) by
          linear_combination (↑⌊π₀⌋ * (1 - (π₀ - ↑⌊π₀⌋))) * hab]
  · rintro ⟨y1, y2⟩ ⟨hcone, hmir⟩
    rw [mem_simpleMICone_iff] at hcone
    rcases hcone with ⟨hcone1, hy2⟩
    dsimp only at hcone1 hy2 hmir
    by_cases hy1_lt : y1 < ↑⌊π₀⌋
    · set m : ℤ := ⌊y1⌋
      have hm_le : (m : ℝ) ≤ y1 := Int.floor_le y1
      have hm_lt : y1 < (m : ℝ) + 1 := Int.lt_floor_add_one y1
      have hm_lt_floor : m < ⌊π₀⌋ := Int.floor_lt.mpr hy1_lt
      have hm1_le : (m : ℝ) + 1 ≤ ↑⌊π₀⌋ := by
        exact_mod_cast Int.add_one_le_iff.mpr hm_lt_floor
      have hq0 : ((m : ℝ), y2) ∈ simpleMISet π₀ :=
        mem_simpleMISet_iff.mpr ⟨⟨m, rfl⟩, hy2, by linarith [Int.floor_le π₀]⟩
      have hq1 : ((m : ℝ) + 1, y2) ∈ simpleMISet π₀ :=
        mem_simpleMISet_iff.mpr ⟨⟨m + 1, by push_cast; rfl⟩, hy2, by linarith [Int.floor_le π₀]⟩
      refine segment_subset_convexHull hq0 hq1 ⟨1 - (y1 - m), y1 - m,
        by linarith, by linarith, by ring, ?_⟩
      ext <;> simp <;> ring
    · push Not at hy1_lt
      by_cases hy1_mid : y1 ≤ ↑⌊π₀⌋ + 1
      · set θ : ℝ := y1 - ↑⌊π₀⌋
        have hmir' := (le_div_iff₀ hden_pos).mp (sub_le_iff_le_add'.mpr hmir)
        set δ : ℝ := y2 - (1 - (π₀ - ↑⌊π₀⌋)) * θ
        have hδ : 0 ≤ δ := by
          have hδeq : δ = y2 - θ * (1 - (π₀ - ↑⌊π₀⌋)) := by dsimp [δ]; ring
          linarith
        have hq0 : ((↑⌊π₀⌋ : ℝ), δ) ∈ simpleMISet π₀ :=
          mem_simpleMISet_iff.mpr ⟨⟨⌊π₀⌋, rfl⟩, hδ, by linarith [Int.floor_le π₀]⟩
        have hq1 : ((↑⌊π₀⌋ : ℝ) + 1, 1 - (π₀ - ↑⌊π₀⌋) + δ) ∈ simpleMISet π₀ :=
          mem_simpleMISet_iff.mpr ⟨⟨⌊π₀⌋ + 1, by push_cast; rfl⟩, by linarith, by linarith⟩
        refine segment_subset_convexHull hq0 hq1 ⟨1 - θ, θ,
          by dsimp [θ]; linarith, by dsimp [θ]; linarith, by ring, ?_⟩
        ext <;> simp [θ, δ] <;> ring
      · push Not at hy1_mid
        set δ : ℝ := y2 - (y1 - π₀)
        have hδ : 0 ≤ δ := by dsimp [δ]; linarith
        set k : ℤ := ⌊y1⌋
        have hk_geR : (↑⌊π₀⌋ : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast (Int.le_floor.mpr (by push_cast; exact hy1_mid.le) : ⌊π₀⌋ + 1 ≤ k)
        have hk_le : (k : ℝ) ≤ y1 := Int.floor_le y1
        have hk_lt : y1 < (k : ℝ) + 1 := Int.lt_floor_add_one y1
        have hq0 : ((k : ℝ), (k : ℝ) - π₀ + δ) ∈ simpleMISet π₀ :=
          mem_simpleMISet_iff.mpr ⟨⟨k, rfl⟩, by linarith, by linarith⟩
        have hq1 : ((k : ℝ) + 1, (k : ℝ) + 1 - π₀ + δ) ∈ simpleMISet π₀ :=
          mem_simpleMISet_iff.mpr ⟨⟨k + 1, by push_cast; rfl⟩, by linarith, by linarith⟩
        refine segment_subset_convexHull hq0 hq1 ⟨1 - (y1 - k), y1 - k,
          by linarith, by linarith, by ring, ?_⟩
        ext <;> simp [δ] <;> ring

/-- Affine projection map $\mathcal{A}_{\mathrm{MI}}(x) = (\pi_I^\top x_I,\;
\mu_0 + \mu^\top x)$ (`eq:mir-affine-map`, Remark `rem:mir-projected`). -/
def mirAffineMap {nN nI : ℕ} (π_I : EuclideanSpace ℝ (Fin nI))
    (μ₀ : ℝ) (μ_N : EuclideanSpace ℝ (Fin nN)) (μ_I : EuclideanSpace ℝ (Fin nI)) :
    (EuclideanSpace ℝ (Fin nN) × EuclideanSpace ℝ (Fin nI)) →ᵃ[ℝ] ℝ × ℝ where
  toFun x := (inner ℝ π_I x.2, μ₀ + inner ℝ μ_N x.1 + inner ℝ μ_I x.2)
  linear :=
    { toFun := fun x ↦ (inner ℝ π_I x.2, inner ℝ μ_N x.1 + inner ℝ μ_I x.2)
      map_add' := fun x y ↦ by
        ext <;> simp [inner_add_right, add_assoc, add_left_comm]
      map_smul' := fun c x ↦ by
        ext <;> simp [inner_smul_right, mul_add] }
  map_vadd' := fun v x ↦ by
    ext <;> simp [inner_add_right]; ring

@[simp]
theorem mirAffineMap_apply {nN nI : ℕ} (π_I : EuclideanSpace ℝ (Fin nI))
    (μ₀ : ℝ) (μ_N : EuclideanSpace ℝ (Fin nN)) (μ_I : EuclideanSpace ℝ (Fin nI))
    (x : EuclideanSpace ℝ (Fin nN) × EuclideanSpace ℝ (Fin nI)) :
    mirAffineMap π_I μ₀ μ_N μ_I x =
      (inner ℝ π_I x.2, μ₀ + inner ℝ μ_N x.1 + inner ℝ μ_I x.2) := by
  delta mirAffineMap; rfl

/-- Project-then-lift cone inclusion and exact lifting identity for MIR inequalities
(Remark `rem:mir-projected`). -/
theorem mir_as_lifted_cone {nN nI : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin nN) × EuclideanSpace ℝ (Fin nI))}
    {π_I : EuclideanSpace ℝ (Fin nI)} {μ₀ : ℝ}
    {μ_N : EuclideanSpace ℝ (Fin nN)} {μ_I : EuclideanSpace ℝ (Fin nI)} {π₀ : ℝ}
    (hπ : ∀ i : Fin nI, ∃ z : ℤ, (z : ℝ) = π_I.ofLp i)
    (hBase : ∀ x ∈ P,
      inner ℝ π_I x.2 - (μ₀ + inner ℝ μ_N x.1 + inner ℝ μ_I x.2) ≤ π₀)
    (hNonneg : ∀ x ∈ P, 0 ≤ μ₀ + inner ℝ μ_N x.1 + inner ℝ μ_I x.2) :
    mirAffineMap π_I μ₀ μ_N μ_I '' P ⊆ simpleMICone π₀ ∧
      mirAffineMap π_I μ₀ μ_N μ_I '' miSet P ⊆ simpleMISet π₀ ∧
      ∀ x : EuclideanSpace ℝ (Fin nN) × EuclideanSpace ℝ (Fin nI),
        ((mirAffineMap π_I μ₀ μ_N μ_I x).1 ≤
          ↑⌊π₀⌋ + (mirAffineMap π_I μ₀ μ_N μ_I x).2 / (1 - (π₀ - ↑⌊π₀⌋)) ↔
        inner ℝ π_I x.2 -
          (1 / (1 - (π₀ - ↑⌊π₀⌋))) * (μ₀ + inner ℝ μ_N x.1 + inner ℝ μ_I x.2) ≤ ↑⌊π₀⌋) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hxP, rfl⟩
    exact mem_simpleMICone_iff.mpr ⟨hBase x hxP, hNonneg x hxP⟩
  · rintro _ ⟨x, hxMI, rfl⟩
    rcases hxMI with ⟨hxP, hxI⟩
    simp only [mirAffineMap_apply]
    refine mem_simpleMISet_iff.mpr ⟨?_, hNonneg x hxP, by linarith [hBase x hxP]⟩
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    choose a ha using hπ
    choose b hb using hxI
    refine ⟨∑ i : Fin nI, a i * b i, ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i, hb i, mul_comm]
  · intro x
    simp only [mirAffineMap_apply, one_div]
    constructor <;> intro h <;>
      linarith [div_eq_inv_mul (μ₀ + inner ℝ μ_N x.1 + inner ℝ μ_I x.2) (1 - (π₀ - ↑⌊π₀⌋))]

/-- Alternative MIR inequality `eq:alternative-mir` valid on $\mathcal{X}_{\mathrm{MI}}$
(Lemma `lem:alternative-mir`). -/
theorem alternativeMIR_valid {nN nI : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin nN) × EuclideanSpace ℝ (Fin nI))}
    {π_I : EuclideanSpace ℝ (Fin nI)} {μ₀ : ℝ}
    {μ_N : EuclideanSpace ℝ (Fin nN)} {μ_I : EuclideanSpace ℝ (Fin nI)} {π₀ : ℝ}
    (hπ : ∀ i : Fin nI, ∃ z : ℤ, (z : ℝ) = π_I.ofLp i)
    (hBase : ∀ x ∈ P,
      inner ℝ π_I x.2 - (μ₀ + inner ℝ μ_N x.1 + inner ℝ μ_I x.2) ≤ π₀)
    (hNonneg : ∀ x ∈ P, 0 ≤ μ₀ + inner ℝ μ_N x.1 + inner ℝ μ_I x.2)
    {x : EuclideanSpace ℝ (Fin nN) × EuclideanSpace ℝ (Fin nI)}
    (hx : x ∈ miSet P) :
    inner ℝ π_I x.2 -
      (1 / (1 - (π₀ - ↑⌊π₀⌋))) * (μ₀ + inner ℝ μ_N x.1 + inner ℝ μ_I x.2) ≤ ↑⌊π₀⌋ := by
  obtain ⟨_, hImg, hLift⟩ := mir_as_lifted_cone hπ hBase hNonneg
  exact (hLift x).mp (simpleMIR_valid π₀ (hImg ⟨x, hx, rfl⟩))

/-- Simple rounding inequality $y_1 \le \lfloor \pi_0 \rfloor$ for $\{y_1 \in \mathbb{Z} :
y_1 \le \pi_0\}$ (`eq:rounding`, Remark `rem:mir-vs-chvatal`). -/
theorem simpleRounding_valid (π₀ y₁ : ℝ) (hz : ∃ z : ℤ, (z : ℝ) = y₁) (hle : y₁ ≤ π₀) :
    y₁ ≤ ↑⌊π₀⌋ := by
  simpa using simpleMIR_valid π₀ (y := (y₁, 0)) (mem_simpleMISet_iff.mpr ⟨hz, le_rfl, by linarith⟩)

/-- Chv\'atal inequality $\pi_I^\top x_I \le \lfloor \pi_0 \rfloor$ as the $y_2 = 0$
specialization of MIR (`eq:chvatal-inequality`, Remark `rem:mir-vs-chvatal`). -/
theorem chvatal_rounding_valid {nN nI : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin nN) × EuclideanSpace ℝ (Fin nI))}
    {π_I : EuclideanSpace ℝ (Fin nI)} {π₀ : ℝ}
    (hπ : ∀ i : Fin nI, ∃ z : ℤ, (z : ℝ) = π_I.ofLp i)
    (hBase : ∀ x ∈ P, inner ℝ π_I x.2 ≤ π₀)
    {x : EuclideanSpace ℝ (Fin nN) × EuclideanSpace ℝ (Fin nI)} (hx : x ∈ miSet P) :
    inner ℝ π_I x.2 ≤ ↑⌊π₀⌋ := by
  simpa using alternativeMIR_valid (μ₀ := 0) (μ_N := 0) (μ_I := 0) hπ
    (fun z hz ↦ by simpa using hBase z hz) (fun _ _ ↦ by simp) hx

/-! ### Section 3: Project-then-Lift and Intersection Cuts -/

/-- Simplicial cone $K = \{y \in \mathbb{R}^p : B(y - y') \le 0\}$ (`eq:intersection-cone`). -/
def simplicialCone {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (y' : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin p)) :=
  {y | ∀ j, (B *ᵥ (y.ofLp - y'.ofLp)) j ≤ 0}

theorem mem_simplicialCone_iff {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    {y' y : EuclideanSpace ℝ (Fin p)} :
    y ∈ simplicialCone B y' ↔ ∀ j, (B *ᵥ (y.ofLp - y'.ofLp)) j ≤ 0 := by
  delta simplicialCone; rfl

/-- $j$-th extreme ray direction $r_j$ given by the $j$-th column of $-B^{-1}$
(`eq:intersection-cone`). -/
def simplicialRay {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ -B⁻¹ i j)

theorem simplicialRay_ofLp {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (j i : Fin p) :
    (simplicialRay B j).ofLp i = -B⁻¹ i j := by
  delta simplicialRay; rfl

/-- Ray coefficient identity $\eta_j = -B_j(y - y')$ for $y = y' + \sum_j \eta_j r_j$. -/
theorem simplicialCone_coord_eq {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : IsUnit B) (y' : EuclideanSpace ℝ (Fin p)) (η : Fin p → ℝ) (j : Fin p) :
    -(B *ᵥ ((y' + ∑ k : Fin p, η k • simplicialRay B k).ofLp - y'.ofLp)) j = η j := by
  have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hvec : ((y' + ∑ k : Fin p, η k • simplicialRay B k).ofLp - y'.ofLp) = -(B⁻¹ *ᵥ η) := by
    ext i; simp [simplicialRay_ofLp, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_neg_distrib]
  rw [hvec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]; simp

/-- Equivalence between hyperplane and ray representations of a simplicial cone
(`eq:intersection-cone`). -/
theorem simplicialCone_eq_raySpan {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : IsUnit B) (y' : EuclideanSpace ℝ (Fin p)) :
    simplicialCone B y' =
      {y | ∃ η : Fin p → ℝ, (∀ j, 0 ≤ η j) ∧
        y = y' + ∑ j : Fin p, η j • simplicialRay B j} := by
  have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  ext y; rw [mem_simplicialCone_iff]; constructor
  · intro hy
    refine ⟨fun j ↦ -(B *ᵥ (y.ofLp - y'.ofLp)) j, fun j ↦ neg_nonneg.mpr (hy j), ?_⟩
    apply WithLp.ofLp_injective; ext i
    have h1 : (y' + ∑ j : Fin p, (-(B *ᵥ (y.ofLp - y'.ofLp)) j) • simplicialRay B j).ofLp i =
        y'.ofLp i + ((B⁻¹ * B) *ᵥ (y.ofLp - y'.ofLp)) i := by
      rw [← Matrix.mulVec_mulVec]; simp [simplicialRay_ofLp, Matrix.mulVec, dotProduct, mul_comm]
    rw [h1, hinv, Matrix.one_mulVec]; simp
  · rintro ⟨η, hη, rfl⟩ j; linarith [simplicialCone_coord_eq hB y' η j, hη j]

/-- Standard intersection cut `eq:intersection-cut` valid for $\conv(K \setminus \inter(C))$
for any convex set $C$ with $y' \in \inter(C)$. -/
theorem intersectionCut_valid {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    {y' : EuclideanSpace ℝ (Fin p)} {C : Set (EuclideanSpace ℝ (Fin p))}
    (hconv : Convex ℝ C) (hy' : y' ∈ interior C)
    (hB : IsUnit B) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ convexHull ℝ (simplicialCone B y' \ interior C)) :
    ∑ j : Fin p, ((rayStepLength C y' (simplicialRay B j))⁻¹).toReal *
      (B *ᵥ (y.ofLp - y'.ofLp)) j ≤ -1 := by
  let α : Fin p → ℝ := fun j ↦ ((rayStepLength C y' (simplicialRay B j))⁻¹).toReal
  have hconvHalf : Convex ℝ {z : EuclideanSpace ℝ (Fin p) |
      ∑ j : Fin p, α j * (B *ᵥ (z.ofLp - y'.ofLp)) j ≤ -1} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    have hsub : (a • u + b • v).ofLp - y'.ofLp =
        a • (u.ofLp - y'.ofLp) + b • (v.ofLp - y'.ofLp) := by
      ext i
      have h1 : y'.ofLp i = (a + b) * y'.ofLp i := by rw [hab, one_mul]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      linarith
    have hlin : ∑ j : Fin p, α j * (B *ᵥ ((a • u + b • v).ofLp - y'.ofLp)) j =
        a * ∑ j : Fin p, α j * (B *ᵥ (u.ofLp - y'.ofLp)) j +
        b * ∑ j : Fin p, α j * (B *ᵥ (v.ofLp - y'.ofLp)) j := by
      rw [hsub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin]
    nlinarith
  refine convexHull_min ?_ hconvHalf hy
  rintro z ⟨hzCone, hzNotInt⟩
  rw [simplicialCone_eq_raySpan hB] at hzCone
  rcases hzCone with ⟨η, hη, rfl⟩
  have hcoord : ∀ j, (B *ᵥ ((y' + ∑ k : Fin p, η k • simplicialRay B k).ofLp - y'.ofLp)) j =
      -η j := fun j ↦ by linarith [simplicialCone_coord_eq hB y' η j]
  simp only [Set.mem_ofPred_eq, hcoord, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
  by_contra hlt
  push Not at hlt
  set s : ℝ := ∑ j : Fin p, α j * η j
  by_cases hAllZero : ∀ j : Fin p, η j = 0
  · exact hzNotInt (by simpa [hAllZero] using hy')
  · push Not at hAllZero
    set θ : ℝ := (s + 1) / 2
    have hs_lt_θ : s < θ := by dsimp [θ]; linarith
    have hp1 : (0 : ℝ) < (p + 1 : ℝ) := by positivity
    let β : Fin p → ℝ := fun j ↦ α j + (θ - s) / ((p + 1 : ℝ) * η j)
    have hstep : ∀ j : Fin p, 0 < η j → y' + (1 / β j) • simplicialRay B j ∈ C := by
      intro j hjPos
      have hα_lt_β : α j < β j :=
        lt_add_of_pos_right _ (div_pos (sub_pos.mpr hs_lt_θ) (mul_pos hp1 hjPos))
      have hβ_pos : 0 < β j := lt_of_le_of_lt ENNReal.toReal_nonneg hα_lt_β
      set t : ℝ := 1 / β j
      have ht_pos : 0 < t := one_div_pos.mpr hβ_pos
      have hexists : ∃ u : ℝ, t ≤ u ∧ y' + u • simplicialRay B j ∈ C := by
        cases htop : rayStepLength C y' (simplicialRay B j) with
        | top =>
          have htop' : sSup ((fun c : NNReal ↦ (c : ENNReal)) ''
              {c : NNReal | y' + (c : ℝ) • simplicialRay B j ∈ C}) = ⊤ := by
            simpa [rayStepLength_def] using htop
          obtain ⟨_, ⟨c, hcC, rfl⟩, hcgt⟩ :=
            (sSup_eq_top.mp htop') (ENNReal.ofReal t) ENNReal.ofReal_lt_top
          have hle' : ENNReal.ofReal t ≤ ENNReal.ofReal (c : ℝ) := by
            simpa [ENNReal.ofReal_coe_nnreal] using hcgt.le
          exact ⟨(c : ℝ), (ENNReal.ofReal_le_ofReal_iff c.coe_nonneg).mp hle', hcC⟩
        | coe c =>
          have hc_pos : 0 < (c : ℝ) := by
            by_contra hc0
            have hc_zero : (c : ℝ) = 0 := le_antisymm (not_lt.mp hc0) c.coe_nonneg
            have hcont : Continuous (fun u : ℝ ↦ y' + u • simplicialRay B j) :=
              continuous_const.add (continuous_id.smul continuous_const)
            have hy0 : C ∈ nhds ((fun u : ℝ ↦ y' + u • simplicialRay B j) 0) := by
              simpa using mem_interior_iff_mem_nhds.mp hy'
            obtain ⟨ε, hεPos, hεMem⟩ :=
              Metric.eventually_nhds_iff.mp (hcont.continuousAt.preimage_mem_nhds hy0)
            have hhalf : Real.toNNReal (ε / 2) ∈
                {u : NNReal | y' + (u : ℝ) • simplicialRay B j ∈ C} := by
              apply hεMem
              rw [Real.dist_eq, Real.coe_toNNReal _ (by linarith), sub_zero,
                abs_of_pos (half_pos hεPos)]
              exact half_lt_self hεPos
            have hle := coe_le_rayStepLength hhalf
            rw [htop] at hle
            have hle' : (Real.toNNReal (ε / 2) : ℝ) ≤ (c : ℝ) :=
              NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hle)
            rw [Real.coe_toNNReal _ (by linarith : 0 ≤ ε / 2)] at hle'
            linarith
          have hα_eq : α j = (c : ℝ)⁻¹ := by simp [α, htop, ENNReal.toReal_inv]
          have ht_lt_c : t < (c : ℝ) := by
            have h1 : (β j)⁻¹ < (c : ℝ) := (inv_lt_comm₀ hc_pos hβ_pos).mp (hα_eq ▸ hα_lt_β)
            simpa [t, one_div] using h1
          have htop' : sSup ((fun u : NNReal ↦ (u : ENNReal)) ''
              {u : NNReal | y' + (u : ℝ) • simplicialRay B j ∈ C}) = (c : ENNReal) := by
            simpa [rayStepLength_def] using htop
          have hlt_sup : ENNReal.ofReal t < sSup ((fun u : NNReal ↦ (u : ENNReal)) ''
              {u : NNReal | y' + (u : ℝ) • simplicialRay B j ∈ C}) := by
            rw [htop', ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hc_pos]
            exact ht_lt_c
          obtain ⟨_, ⟨u, huC, rfl⟩, hugt⟩ := lt_sSup_iff.mp hlt_sup
          have hle' : ENNReal.ofReal t ≤ ENNReal.ofReal (u : ℝ) := by
            simpa [ENNReal.ofReal_coe_nnreal] using hugt.le
          exact ⟨(u : ℝ), (ENNReal.ofReal_le_ofReal_iff u.coe_nonneg).mp hle', huC⟩
      obtain ⟨u, htu, huC⟩ := hexists
      have hu_pos : 0 < u := lt_of_lt_of_le ht_pos htu
      have hcombo := hconv (interior_subset hy') huC (a := 1 - t / u) (b := t / u)
        (sub_nonneg.mpr ((div_le_one hu_pos).mpr htu))
        (div_nonneg ht_pos.le hu_pos.le) (sub_add_cancel 1 (t / u))
      have hpt : (1 - t / u) • y' + (t / u) • (y' + u • simplicialRay B j) =
          y' + t • simplicialRay B j := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
          div_mul_cancel₀ _ hu_pos.ne']
      rwa [hpt] at hcombo
    let Spos : Finset (Fin p) := Finset.univ.filter (fun j ↦ 0 < η j)
    have hSpos_nonempty : Spos.Nonempty := by
      obtain ⟨j, hjne⟩ := hAllZero
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne (hη j) (Ne.symm hjne)⟩⟩
    let w : Fin p → ℝ := fun j ↦ β j * η j
    have hw_pos : ∀ j ∈ Spos, 0 < w j := by
      intro j hj
      have hjPos : 0 < η j := (Finset.mem_filter.mp hj).2
      exact mul_pos (lt_of_le_of_lt ENNReal.toReal_nonneg
        (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hs_lt_θ) (mul_pos hp1 hjPos)))) hjPos
    set W : ℝ := ∑ j ∈ Spos, w j
    have hW_pos : 0 < W := Finset.sum_pos hw_pos hSpos_nonempty
    have hW_lt_θ : W < θ := by
      have hterm : ∀ j ∈ Spos, w j = α j * η j + (θ - s) / (p + 1 : ℝ) := by
        intro j hj
        have hjPos : 0 < η j := (Finset.mem_filter.mp hj).2
        dsimp [w, β]; rw [add_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hjPos.ne']
      have hsum_α : ∑ j ∈ Spos, α j * η j = s := by
        refine Finset.sum_subset (Finset.subset_univ Spos) fun j _ hjNot ↦ ?_
        have hj0 : η j = 0 := le_antisymm (not_lt.mp fun h ↦
          hjNot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)) (hη j)
        simp [hj0]
      have hcard_le : (Spos.card : ℝ) ≤ p := by
        simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ Spos)
      have hfrac : (p : ℝ) / (p + 1 : ℝ) * (θ - s) < 1 * (θ - s) :=
        mul_lt_mul_of_pos_right ((div_lt_one hp1).mpr (by linarith)) (sub_pos.mpr hs_lt_θ)
      calc W = ∑ j ∈ Spos, (α j * η j + (θ - s) / (p + 1 : ℝ)) := Finset.sum_congr rfl hterm
        _ = (∑ j ∈ Spos, α j * η j) + (Spos.card : ℝ) * ((θ - s) / (p + 1 : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ s + (p : ℝ) * ((θ - s) / (p + 1 : ℝ)) := by rw [hsum_α]; gcongr
        _ < θ := by
            linarith [show (p : ℝ) * ((θ - s) / (p + 1 : ℝ)) =
              (p : ℝ) / (p + 1 : ℝ) * (θ - s) by ring]
    let zAvg : EuclideanSpace ℝ (Fin p) :=
      ∑ j ∈ Spos, (w j / W) • (y' + (1 / β j) • simplicialRay B j)
    have hzAvg_mem : zAvg ∈ C := by
      refine hconv.sum_mem (fun j hj ↦ div_nonneg (hw_pos j hj).le hW_pos.le) ?_ ?_
      · rw [← Finset.sum_div, div_self hW_pos.ne']
      · exact fun j hj ↦ hstep j (Finset.mem_filter.mp hj).2
    have hy_decomp : (1 - W) • y' + W • zAvg = y' + ∑ j : Fin p, η j • simplicialRay B j := by
      have hsmul : W • zAvg = ∑ j ∈ Spos, w j • (y' + (1 / β j) • simplicialRay B j) := by
        dsimp [zAvg]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hW_pos.ne']
      rw [hsmul]
      have hsplit : ∑ j ∈ Spos, w j • (y' + (1 / β j) • simplicialRay B j) =
          W • y' + ∑ j ∈ Spos, η j • simplicialRay B j := by
        simp_rw [smul_add, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_smul]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjPos : 0 < η j := (Finset.mem_filter.mp hj).2
          have hβ_pos : 0 < β j := lt_of_le_of_lt ENNReal.toReal_nonneg
            (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hs_lt_θ) (mul_pos hp1 hjPos)))
          rw [smul_smul]; congr 1; dsimp [w]; field_simp [hβ_pos.ne']
      rw [hsplit, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      congr 1
      refine Finset.sum_subset (Finset.subset_univ Spos) fun j _ hjNot ↦ ?_
      have hj0 : η j = 0 := le_antisymm (not_lt.mp fun h ↦
        hjNot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)) (hη j)
      simp [hj0]
    apply hzNotInt
    rw [← hy_decomp]
    exact hconv.combo_interior_self_mem_interior hy' hzAvg_mem (by dsimp [θ] at hW_lt_θ; linarith)
      hW_pos.le (sub_add_cancel 1 W)

/-- Project-then-lift intersection cut `eq:lifted-intersection-cut`
(Theorem `thm:lifted-intersection-cut`). -/
theorem liftedIntersectionCut_valid {n p : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin p)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {S C : Set (EuclideanSpace ℝ (Fin p))}
    {B : Matrix (Fin p) (Fin p) ℝ} {y' : EuclideanSpace ℝ (Fin p)}
    (hXS : A '' X ⊆ S) (hC : IsSFree C S) (hXK : A '' X ⊆ simplicialCone B y')
    (hy' : y' ∈ interior C) (hB : IsUnit B)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    ∑ j : Fin p, ((rayStepLength C y' (simplicialRay B j))⁻¹).toReal *
      (B *ᵥ ((A x).ofLp - y'.ofLp)) j ≤ -1 := by
  rw [isSFree_def] at hC
  have hAxNotInt : A x ∉ interior C := Set.disjoint_right.mp hC.2.2 (hXS ⟨x, hx, rfl⟩)
  exact intersectionCut_valid hC.2.1 hy' hB
    (subset_convexHull ℝ _ ⟨hXK ⟨x, hx, rfl⟩, hAxNotInt⟩)

/-- Preimage of an $\mathcal{A}(\mathcal{X})$-free set under a surjective affine map is
$\mathcal{X}$-free (Theorem `thm:preimage-free`). -/
theorem isSFree_preimage_of_surjective_affine {n p : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin p)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {C : Set (EuclideanSpace ℝ (Fin p))}
    (hA : Function.Surjective A) (hC : IsSFree C (A '' X)) :
    IsSFree (A ⁻¹' C) X := by
  rw [isSFree_def] at hC ⊢
  refine ⟨hC.1.preimage A.continuous_of_finiteDimensional, hC.2.1.affine_preimage A, ?_⟩
  have hmap : ∀ x : EuclideanSpace ℝ (Fin n), A x = A.linear x + A 0 := by
    intro x
    have hv := A.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at hv
    exact hv
  have hlinSurj : Function.Surjective A.linear := by
    intro w
    obtain ⟨x, hx⟩ := hA (w + A 0)
    refine ⟨x, ?_⟩
    rw [hmap] at hx
    exact add_right_cancel hx
  have hopen : IsOpenMap A := by
    have hfun : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) =
        fun x ↦ A.linear x + A 0 := funext hmap
    rw [hfun]
    exact (isOpenMap_add_right (A 0)).comp (A.linear.isOpenMap_of_finiteDimensional hlinSurj)
  have himgInt : A '' interior (A ⁻¹' C) ⊆ interior C :=
    interior_maximal
      (Set.Subset.trans (Set.image_mono interior_subset) (Set.image_preimage_subset A C))
      (hopen _ isOpen_interior)
  rw [Set.disjoint_left]
  intro x hxInt hxX
  exact Set.disjoint_left.mp hC.2.2 (himgInt ⟨x, hxInt, rfl⟩) ⟨x, hxX, rfl⟩

/-- $\mathbb{Z}$-free interval $C_{\mathbb{I}} = [\lfloor \pi_0 \rfloor, \lfloor \pi_0 \rfloor + 1]$
(Remark `rem:mir-as-lifted-intersection-cut`). -/
def mirInterval (π₀ : ℝ) : Set ℝ :=
  Set.Icc (↑⌊π₀⌋) (↑⌊π₀⌋ + 1)

/-- Slack-space preimage $C_{\mathrm{MI}} = \{\eta \in \mathbb{R}^2 :
\pi_0 + \eta_1 - \eta_2 \in C_{\mathbb{I}}\}$ (Remark `rem:mir-as-lifted-intersection-cut`). -/
def mirSlackFreeSet (π₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {η | π₀ + η.ofLp 0 - η.ofLp 1 ∈ mirInterval π₀}

/-- $C_{\mathbb{I}}$ is $\mathbb{Z}$-free and contains $\pi_0$ in its interior when
$f_0 \in (0, 1)$ (Remark `rem:mir-as-lifted-intersection-cut`). -/
theorem isSFree_mirInterval {π₀ : ℝ} (hfrac : (↑⌊π₀⌋ : ℝ) < π₀) :
    IsSFree (mirInterval π₀) (Set.range (Int.cast : ℤ → ℝ)) ∧
      π₀ ∈ interior (mirInterval π₀) := by
  rw [isSFree_def, mirInterval, interior_Icc]
  refine ⟨⟨isClosed_Icc, convex_Icc _ _, ?_⟩, ⟨hfrac, Int.lt_floor_add_one π₀⟩⟩
  rw [Set.disjoint_left]
  rintro _ ⟨hlo, hhi⟩ ⟨z, rfl⟩
  have hz1 : ⌊π₀⌋ < z := Int.cast_lt.mp hlo
  have hz2 : z < ⌊π₀⌋ + 1 := by exact_mod_cast hhi
  omega

/-- Step lengths $\eta_1^* = 1 - f_0$ and $\eta_2^* = f_0$ along the slack-space rays
(Remark `rem:mir-as-lifted-intersection-cut`). -/
theorem rayStepLength_mirSlackFreeSet {π₀ : ℝ} (hfrac : (↑⌊π₀⌋ : ℝ) < π₀) :
    rayStepLength (mirSlackFreeSet π₀) 0 (simplicialRay (-1) 0) =
      ENNReal.ofReal (1 - (π₀ - ↑⌊π₀⌋)) ∧
    rayStepLength (mirSlackFreeSet π₀) 0 (simplicialRay (-1) 1) =
      ENNReal.ofReal (π₀ - ↑⌊π₀⌋) := by
  have hf0_lt_one : π₀ - ↑⌊π₀⌋ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one π₀)
  have h1_nonneg : 0 ≤ 1 - (π₀ - ↑⌊π₀⌋) := by linarith
  have h2_nonneg : 0 ≤ π₀ - ↑⌊π₀⌋ := by linarith
  have hinv1 : (-1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = -1 := Matrix.inv_eq_right_inv (by simp)
  have hray : ∀ j i : Fin 2,
      (simplicialRay (-1 : Matrix (Fin 2) (Fin 2) ℝ) j).ofLp i = if i = j then 1 else 0 := by
    intro j i; rw [simplicialRay_ofLp, hinv1]; simp [Matrix.one_apply]
  have hmem0 : ∀ c : ℝ, (0 : EuclideanSpace ℝ (Fin 2)) + c • simplicialRay (-1) 0 ∈
      mirSlackFreeSet π₀ ↔ ↑⌊π₀⌋ ≤ π₀ + c ∧ π₀ + c ≤ ↑⌊π₀⌋ + 1 := by
    intro c
    simp [mirSlackFreeSet, mirInterval, hray]
  have hmem1 : ∀ c : ℝ, (0 : EuclideanSpace ℝ (Fin 2)) + c • simplicialRay (-1) 1 ∈
      mirSlackFreeSet π₀ ↔ ↑⌊π₀⌋ ≤ π₀ - c ∧ π₀ - c ≤ ↑⌊π₀⌋ + 1 := by
    intro c
    simp [mirSlackFreeSet, mirInterval, hray]
  refine ⟨?_, ?_⟩
  · rw [rayStepLength_def]
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨Real.toNNReal (1 - (π₀ - ↑⌊π₀⌋)), ?_, rfl⟩)
    · rintro _ ⟨c, hc, rfl⟩
      have hle' : ENNReal.ofReal (c : ℝ) ≤ ENNReal.ofReal (1 - (π₀ - ↑⌊π₀⌋)) :=
        ENNReal.ofReal_le_ofReal (by linarith [((hmem0 c).mp hc).2])
      simpa [ENNReal.ofReal_coe_nnreal] using hle'
    · rw [Set.mem_ofPred_eq, hmem0, Real.coe_toNNReal _ h1_nonneg]
      exact ⟨by linarith, by linarith⟩
  · rw [rayStepLength_def]
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨Real.toNNReal (π₀ - ↑⌊π₀⌋), ?_, rfl⟩)
    · rintro _ ⟨c, hc, rfl⟩
      have hle' : ENNReal.ofReal (c : ℝ) ≤ ENNReal.ofReal (π₀ - ↑⌊π₀⌋) :=
        ENNReal.ofReal_le_ofReal (by linarith [((hmem1 c).mp hc).1])
      simpa [ENNReal.ofReal_coe_nnreal] using hle'
    · rw [Set.mem_ofPred_eq, hmem1, Real.coe_toNNReal _ h2_nonneg]
      exact ⟨by linarith, by linarith⟩

/-- Equivalence between the slack-space intersection cut and the simple MIR inequality for
$f_0 \in (0, 1)$ (Remark `rem:mir-as-lifted-intersection-cut`). -/
theorem mir_as_liftedIntersectionCut {π₀ : ℝ} (hfrac : (↑⌊π₀⌋ : ℝ) < π₀) (y : ℝ × ℝ) :
    let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y.2, π₀ + y.2 - y.1]
    (∑ j : Fin 2, ((rayStepLength (mirSlackFreeSet π₀) 0 (simplicialRay (-1) j))⁻¹).toReal *
      ((-1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (η.ofLp - (0 : EuclideanSpace ℝ (Fin 2)).ofLp)) j ≤ -1 ↔
      y.2 / (1 - (π₀ - ↑⌊π₀⌋)) + (π₀ + y.2 - y.1) / (π₀ - ↑⌊π₀⌋) ≥ 1) ∧
    (y.2 / (1 - (π₀ - ↑⌊π₀⌋)) + (π₀ + y.2 - y.1) / (π₀ - ↑⌊π₀⌋) ≥ 1 ↔
      y.1 ≤ ↑⌊π₀⌋ + y.2 / (1 - (π₀ - ↑⌊π₀⌋))) := by
  intro η
  have hf0_pos : 0 < π₀ - ↑⌊π₀⌋ := sub_pos.mpr hfrac
  have hden_pos : 0 < 1 - (π₀ - ↑⌊π₀⌋) :=
    sub_pos.mpr (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one π₀))
  obtain ⟨hstep0, hstep1⟩ := rayStepLength_mirSlackFreeSet hfrac
  have hsum : ∑ j : Fin 2,
      ((rayStepLength (mirSlackFreeSet π₀) 0 (simplicialRay (-1) j))⁻¹).toReal *
        ((-1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (η.ofLp - (0 : EuclideanSpace ℝ (Fin 2)).ofLp)) j =
      -(y.2 / (1 - (π₀ - ↑⌊π₀⌋)) + (π₀ + y.2 - y.1) / (π₀ - ↑⌊π₀⌋)) := by
    rw [Fin.sum_univ_two, hstep0, hstep1, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hden_pos.le, ENNReal.toReal_ofReal hf0_pos.le]
    simp only [η, WithLp.ofLp_zero, sub_zero, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨by rw [hsum]; constructor <;> intro h <;> linarith, ?_⟩
  have hprod_pos : 0 < (1 - (π₀ - ↑⌊π₀⌋)) * (π₀ - ↑⌊π₀⌋) := mul_pos hden_pos hf0_pos
  have h1 : (y.2 / (1 - (π₀ - ↑⌊π₀⌋)) + (π₀ + y.2 - y.1) / (π₀ - ↑⌊π₀⌋)) *
      ((1 - (π₀ - ↑⌊π₀⌋)) * (π₀ - ↑⌊π₀⌋)) =
      (π₀ - ↑⌊π₀⌋) * y.2 + (1 - (π₀ - ↑⌊π₀⌋)) * (π₀ + y.2 - y.1) := by
    field_simp [hden_pos.ne', hf0_pos.ne']
  have h2 : (↑⌊π₀⌋ + y.2 / (1 - (π₀ - ↑⌊π₀⌋))) * (1 - (π₀ - ↑⌊π₀⌋)) =
      (1 - (π₀ - ↑⌊π₀⌋)) * ↑⌊π₀⌋ + y.2 := by
    field_simp [hden_pos.ne']
  rw [ge_iff_le, ← mul_le_mul_iff_left₀ hprod_pos, h1]
  refine Iff.trans ?_ (mul_le_mul_iff_left₀ hden_pos)
  rw [h2]
  constructor <;> intro h <;> nlinarith

end

end

end Papers.arxiv_2608_03318
