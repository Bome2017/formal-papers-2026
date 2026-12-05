module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolaj M. Glazunov, "On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn
parameterization", arXiv:2604.23871, https://arxiv.org/abs/2604.23871. Original paper copyright
(c) 2026 Nikolaj M. Glazunov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Geometry.Manifold.Instances.Real
public import Papers.arxiv_2604_23871.EuclideanRectangles

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Open Cells and Smooth Manifolds (`arXiv:2604.23871`, §1.1)

Formalization of open unit balls, open cells, and countable open-cell smooth manifold atlases in
Section 1.1 of Nikolaj M. Glazunov, *"On optimization on ravine functions. Minkowski-Cohn moduli
surface in Cohn parameterization"*, `arXiv:2604.23871` (lines 120–136).

## Main declarations

- **Open unit ball and homeomorphisms**: `openUnitBall`, `openUnitBall_def`,
  `mem_openUnitBall_iff_sum_sq_lt_one`, `isOpen_openUnitBall`, `zero_mem_openUnitBall`,
  `convex_openUnitBall`, `openUnitBallHomeomorphEuclidean`, `openIooHomeomorphReal`,
  `openRectangleHomeomorphEuclidean`.
- **Open cells**: `IsOpenCell`, `isOpenCell_def`, `isOpenCell_openUnitBall`,
  `isOpenCell_openRectangle`, `isOpenCell_ball`, `IsOpenCell.isOpen`.
- **Smooth manifold equivalence**: `exists_isManifold_of_openCell_cover`,
  `exists_countable_openCell_cover_of_isManifold`.

## Source correspondence

All references are to Section 1.1 of
`Revine_Functions_Preprint1_v2.tex` (`arXiv:2604.23871`):
- Open unit ball `\label{oeb}` and open cells (lines 120–125): `openUnitBall`,
  `mem_openUnitBall_iff_sum_sq_lt_one`, `IsOpenCell`, `IsOpenCell.isOpen`.
- Smooth $n$-manifold atlas definition (lines 126–136): `exists_isManifold_of_openCell_cover`,
  `exists_countable_openCell_cover_of_isManifold`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2604_23871

/-- The open unit ball $B^n = \{x \in \mathbb{R}^n \mid \|x\| < 1\}$. -/
def openUnitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball 0 1

/-- Definitional unfolding of `openUnitBall`. -/
lemma openUnitBall_def (n : ℕ) : openUnitBall n = Metric.ball 0 1 := rfl

/-- Sum-of-squares characterization of `openUnitBall`:
$x \in B^n \iff x_1^2 + \cdots + x_n^2 < 1$. -/
@[simp, grind =]
lemma mem_openUnitBall_iff_sum_sq_lt_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openUnitBall n ↔ ∑ i : Fin n, (x i) ^ 2 < 1 := by
  rw [openUnitBall_def, Metric.mem_ball, dist_zero_right]
  constructor
  · intro hx
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    simpa [EuclideanSpace.norm_sq_eq] using hsq
  · intro hsum
    have hsq : ‖x‖ ^ 2 < 1 ^ 2 := by
      simpa [EuclideanSpace.norm_sq_eq] using hsum
    exact (abs_lt_of_sq_lt_sq' hsq zero_le_one).2

/-- `openUnitBall n` is open in $\mathbb{R}^n$. -/
lemma isOpen_openUnitBall (n : ℕ) : IsOpen (openUnitBall n) :=
  Metric.isOpen_ball

/-- The origin $0$ lies in `openUnitBall n`. -/
lemma zero_mem_openUnitBall (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ openUnitBall n :=
  Metric.mem_ball_self zero_lt_one

/-- `openUnitBall n` is convex. -/
lemma convex_openUnitBall (n : ℕ) : Convex ℝ (openUnitBall n) :=
  convex_ball 0 1

/-- Explicit radial homeomorphism $B^n \simeq_t \mathbb{R}^n$ given by
$x \mapsto (1 - \|x\|)^{-1} x$ with inverse $y \mapsto (1 + \|y\|)^{-1} y$. -/
def openUnitBallHomeomorphEuclidean (n : ℕ) :
    ↥(openUnitBall n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun x := (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖)⁻¹ • (x : EuclideanSpace ℝ (Fin n))
  invFun y := ⟨(1 + ‖y‖)⁻¹ • y, by
    rw [openUnitBall_def, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (by linarith [norm_nonneg y])), inv_mul_lt_iff₀
      (by linarith [norm_nonneg y])]
    linarith⟩
  left_inv x := by
    ext1
    have hx₀ : (x : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 1 := x.2
    rw [Metric.mem_ball, dist_zero_right] at hx₀
    have hpos : 0 < 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ := sub_pos.mpr hx₀
    have hnorm : ‖(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖)⁻¹ • (x : EuclideanSpace ℝ (Fin n))‖ =
        ‖(x : EuclideanSpace ℝ (Fin n))‖ / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
    have h1 : 1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖) =
        (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖)⁻¹ := by
      field_simp [hpos.ne']
      ring
    dsimp only
    rw [hnorm, h1, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  right_inv y := by
    have hpos : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
    have hnorm : ‖(1 + ‖y‖)⁻¹ • y‖ = ‖y‖ / (1 + ‖y‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
    have h1 : 1 - ‖y‖ / (1 + ‖y‖) = (1 + ‖y‖)⁻¹ := by
      field_simp [hpos.ne']
      ring
    dsimp only
    rw [hnorm, h1, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := by
    have hne : ∀ x : ↥(openUnitBall n), 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := fun x ↦ by
      have hx₀ : (x : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 1 := x.2
      rw [Metric.mem_ball, dist_zero_right] at hx₀
      linarith
    exact ((continuous_const.sub continuous_subtype_val.norm).inv₀ hne).smul continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk
    (((continuous_const.add continuous_norm).inv₀
      (fun y ↦ by dsimp; linarith [norm_nonneg y])).smul continuous_id) _

/-- Explicit homeomorphism $(a, b) \simeq_t \mathbb{R}$ for $a < b$. -/
def openIooHomeomorphReal {a b : ℝ} (hab : a < b) :
    ↥(Set.Ioo a b) ≃ₜ ℝ :=
  let m : ℝ := (a + b) / 2
  let r : ℝ := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  { toFun := fun x ↦
      let u := (x.1 - m) / r
      u / (1 - |u|)
    invFun := fun y ↦
      let u := y / (1 + |y|)
      ⟨m + r * u, by
        have hden : 0 < 1 + |y| := by linarith [abs_nonneg y]
        have hu : |u| < 1 := by
          dsimp [u]
          rw [abs_div, abs_of_pos hden, div_lt_one hden]
          linarith
        rcases abs_lt.mp hu with ⟨h1, h2⟩
        have hlo : a < m + r * u := by
          have ham : a = m - r := by dsimp [m, r]; ring
          have h1u : 0 < r * (1 + u) := mul_pos hr (by linarith)
          linarith
        have hhi : m + r * u < b := by
          have hbm : b = m + r := by dsimp [m, r]; ring
          have h2u : 0 < r * (1 - u) := mul_pos hr (by linarith)
          linarith
        exact ⟨hlo, hhi⟩⟩
    left_inv := fun x ↦ by
      ext1
      have h1' : -r < x.1 - m := by have := x.2.1; dsimp [m, r]; linarith
      have h2' : x.1 - m < r := by have := x.2.2; dsimp [m, r]; linarith
      have hx : |(x.1 - m) / r| < 1 := abs_lt.mpr
        ⟨(lt_div_iff₀ hr).mpr (by linarith), (div_lt_iff₀ hr).mpr (by linarith)⟩
      have hpos : 0 < 1 - |(x.1 - m) / r| := sub_pos.mpr hx
      have habs : |(x.1 - m) / r / (1 - |(x.1 - m) / r|)| =
          |(x.1 - m) / r| / (1 - |(x.1 - m) / r|) := by
        rw [abs_div, abs_of_pos hpos]
      have hden : 1 + |(x.1 - m) / r| / (1 - |(x.1 - m) / r|) =
          (1 - |(x.1 - m) / r|)⁻¹ := by
        field_simp [hpos.ne']; ring
      dsimp only
      rw [habs, hden]
      have hu : ((x.1 - m) / r / (1 - |(x.1 - m) / r|)) / (1 - |(x.1 - m) / r|)⁻¹ =
          (x.1 - m) / r := by
        field_simp [hpos.ne']
      rw [hu]
      field_simp [hr.ne']; ring
    right_inv := fun y ↦ by
      have hpos : 0 < 1 + |y| := by linarith [abs_nonneg y]
      have habs : |y / (1 + |y|)| = |y| / (1 + |y|) := by rw [abs_div, abs_of_pos hpos]
      have hnum : (m + r * (y / (1 + |y|)) - m) / r = y / (1 + |y|) := by
        field_simp [hr.ne']; ring
      dsimp only
      rw [hnum, habs]
      have hden : 1 - |y| / (1 + |y|) = (1 + |y|)⁻¹ := by field_simp [hpos.ne']; ring
      rw [hden]
      field_simp [hpos.ne']
    continuous_toFun := by
      have hne : ∀ x : ↥(Set.Ioo a b), 1 - |(x.1 - m) / r| ≠ 0 := fun x ↦ by
        have h1' : -r < x.1 - m := by have := x.2.1; dsimp [m, r]; linarith
        have h2' : x.1 - m < r := by have := x.2.2; dsimp [m, r]; linarith
        have hlt : |(x.1 - m) / r| < 1 := abs_lt.mpr
          ⟨(lt_div_iff₀ hr).mpr (by linarith), (div_lt_iff₀ hr).mpr (by linarith)⟩
        linarith
      exact ((continuous_subtype_val.sub continuous_const).div_const r).div
        (continuous_const.sub ((continuous_subtype_val.sub continuous_const).div_const r).abs) hne
    continuous_invFun := Continuous.subtype_mk
      (continuous_const.add (continuous_const.mul (continuous_id.div
        (continuous_const.add continuous_abs) fun y ↦ by dsimp; linarith [abs_nonneg y]))) _ }

/-- Explicit homeomorphism from any nonempty `openRectangle a b` onto $\mathbb{R}^n$. -/
def openRectangleHomeomorphEuclidean {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) :
    ↥(openRectangle a b) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  let e1 : ↥(openRectangle a b) ≃ₜ (∀ i : Fin n, ↥(Set.Ioo (a i) (b i))) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i⟩
      invFun := fun y ↦ ⟨WithLp.toLp 2 fun i ↦ (y i).1, fun i ↦ (y i).2⟩
      left_inv := fun x ↦ by ext1; ext i; rfl
      right_inv := fun y ↦ by ext i; rfl
      continuous_toFun := continuous_pi fun i ↦ Continuous.subtype_mk
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))) _ }
  e1.trans ((Homeomorph.piCongrRight fun i ↦ openIooHomeomorphReal (hab i)).trans
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph)

/-- A subset $W \subseteq \mathbb{R}^n$ is an open cell if it is homeomorphic to the open unit
ball $B^n$. -/
def IsOpenCell {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Nonempty (↥W ≃ₜ ↥(openUnitBall n))

/-- Definitional unfolding of `IsOpenCell`. -/
lemma isOpenCell_def {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n))) :
    IsOpenCell W = Nonempty (↥W ≃ₜ ↥(openUnitBall n)) := rfl

/-- The open unit ball `openUnitBall n` is an open cell. -/
lemma isOpenCell_openUnitBall (n : ℕ) : IsOpenCell (openUnitBall n) :=
  ⟨Homeomorph.refl _⟩

/-- Every nonempty `openRectangle a b` (`∀ i, a i < b i`) is an open cell. -/
lemma isOpenCell_openRectangle {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    IsOpenCell (openRectangle a b) :=
  ⟨(openRectangleHomeomorphEuclidean hab).trans (openUnitBallHomeomorphEuclidean n).symm⟩

/-- Every Euclidean open ball `Metric.ball c r` with $r > 0$ is an open cell. -/
lemma isOpenCell_ball {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsOpenCell (Metric.ball c r) := by
  refine ⟨{
    toFun := fun x ↦ ⟨r⁻¹ • (x.1 - c), by
      rw [openUnitBall_def, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
      have hx₀ : x.1 ∈ Metric.ball c r := x.2
      rw [Metric.mem_ball, dist_eq_norm] at hx₀
      exact hx₀⟩
    invFun := fun y ↦ ⟨c + r • y.1, by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
      have hy₀ : y.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := y.2
      rw [Metric.mem_ball, dist_zero_right] at hy₀
      nlinarith⟩
    left_inv := fun x ↦ by ext1; simp [smul_smul, hr.ne']
    right_inv := fun y ↦ by ext1; simp [smul_smul, hr.ne']
    continuous_toFun := Continuous.subtype_mk
      (f := fun x : ↥(Metric.ball c r) ↦ r⁻¹ • (x.1 - c))
      ((continuous_const (y := r⁻¹)).smul (continuous_subtype_val.sub continuous_const))
      fun x ↦ by
        rw [openUnitBall_def, Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
        have hx₀ : x.1 ∈ Metric.ball c r := x.2
        rw [Metric.mem_ball, dist_eq_norm] at hx₀
        exact hx₀
    continuous_invFun := Continuous.subtype_mk
      (f := fun y : ↥(openUnitBall n) ↦ c + r • y.1)
      (continuous_const.add ((continuous_const (y := r)).smul continuous_subtype_val)) fun y ↦ by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
        have hy₀ : y.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := y.2
        rw [Metric.mem_ball, dist_zero_right] at hy₀
        nlinarith }⟩

/-- By Brouwer's invariance of domain, every open cell $W \subseteq \mathbb{R}^n$ is an open
subset of $\mathbb{R}^n$. -/
theorem IsOpenCell.isOpen {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpenCell W) :
    IsOpen W := by
  classical
  obtain ⟨e⟩ := hW
  rcases Set.eq_empty_or_nonempty (openUnitBall n) with h_empty | ⟨_, _⟩
  · have : IsEmpty ↥W := ⟨fun w ↦ by
      have hm : (e w).1 ∈ (∅ : Set (EuclideanSpace ℝ (Fin n))) := h_empty ▸ (e w).2
      exact hm⟩
    have hWe : W = ∅ := Set.isEmpty_coe_sort.mp this
    rw [hWe]; exact isOpen_empty
  · let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦
      if hz : z ∈ openUnitBall n then (e.symm ⟨z, hz⟩ : EuclideanSpace ℝ (Fin n)) else z
    have hg_cont : ContinuousOn g (openUnitBall n) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (openUnitBall n).domRestrict g =
          fun z : ↥(openUnitBall n) ↦ (e.symm z : EuclideanSpace ℝ (Fin n)) := by
        ext1 z; simp only [Set.domRestrict_apply, g, z.2, ↓reduceDIte]
      rw [heq]; exact continuous_subtype_val.comp e.symm.continuous
    have hg_inj : Set.InjOn g (openUnitBall n) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 : g z₁ = (e.symm ⟨z₁, hz₁⟩ : EuclideanSpace ℝ (Fin n)) := by
        simp only [g, hz₁, ↓reduceDIte]
      have h2 : g z₂ = (e.symm ⟨z₂, hz₂⟩ : EuclideanSpace ℝ (Fin n)) := by
        simp only [g, hz₂, ↓reduceDIte]
      rw [h1, h2] at heq
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    have himg : g '' openUnitBall n = W := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        simp only [g, hz, ↓reduceDIte]
        exact (e.symm ⟨z, hz⟩).2
      · intro hw
        refine ⟨(e ⟨w, hw⟩ : EuclideanSpace ℝ (Fin n)), (e ⟨w, hw⟩).2, ?_⟩
        simp only [g, (e ⟨w, hw⟩).2, ↓reduceDIte]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨w, hw⟩)
    rw [← himg]
    exact IsOpen.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n)) (isOpen_openUnitBall n) hg_cont hg_inj rfl

/-- **Paper smooth $n$-manifold definition implies Mathlib manifold structure**: a space covered
by countably many open sets $U_i$ homeomorphic via $\varphi_i : U_i \to W_i$ to open cells with
smooth transition maps admits a `ChartedSpace (EuclideanSpace ℝ (Fin n)) M` structure making $M$
a smooth $n$-manifold (`IsManifold (𝓡 n) ∞ M`) and `SecondCountableTopology M`. -/
theorem exists_isManifold_of_openCell_cover {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι : Type*} [Countable ι]
    (U : ι → Set M) (W : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hU_open : ∀ i, IsOpen (U i)) (hU_cover : ⋃ i, U i = Set.univ)
    (hW_cell : ∀ i, IsOpenCell (W i)) (φ : ∀ i, ↥(U i) ≃ₜ ↥(W i))
    (htrans : ∀ i j, ∃ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ∞ F {z | ∃ hz : z ∈ W i, ((φ i).symm ⟨z, hz⟩ : M) ∈ U j} ∧
        ∀ (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ W i)
          (huj : ((φ i).symm ⟨z, hz⟩ : M) ∈ U j),
          F z = (φ j ⟨((φ i).symm ⟨z, hz⟩ : M), huj⟩ : EuclideanSpace ℝ (Fin n))) :
    ∃ _cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) M,
      IsManifold (𝓡 n) ∞ M ∧ SecondCountableTopology M := by
  classical
  have hsc : SecondCountableTopology M := by
    have : ∀ i : ι, SecondCountableTopology ↥(U i) := fun i ↦
      (φ i).isEmbedding.secondCountableTopology
    exact TopologicalSpace.secondCountableTopology_of_countable_cover hU_open hU_cover
  rcases isEmpty_or_nonempty M with h_empty | ⟨⟨x₀⟩⟩
  · let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
      { atlas := ∅
        chartAt := fun x ↦ h_empty.elim x
        mem_chart_source := fun x ↦ h_empty.elim x
        chart_mem_atlas := fun x ↦ h_empty.elim x }
    have hman : @IsManifold ℝ _ (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _
        (𝓡 n) ∞ M _ cs := by
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M := cs
      exact isManifold_of_contDiffOn (𝓡 n) ∞ M fun _ _ he₁ _ ↦ False.elim he₁
    exact ⟨cs, hman, hsc⟩
  · let e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) := fun i ↦
      { toFun := fun x ↦ if hx : x ∈ U i then (φ i ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)) else 0
        invFun := fun z ↦ if hz : z ∈ W i then ((φ i).symm ⟨z, hz⟩ : M) else x₀
        source := U i
        target := W i
        map_source' := fun x hx ↦ by
          simp only [hx, ↓reduceDIte]
          exact (φ i ⟨x, hx⟩).2
        map_target' := fun z hz ↦ by
          simp only [hz, ↓reduceDIte]
          exact ((φ i).symm ⟨z, hz⟩).2
        left_inv' := fun x hx ↦ by
          simp only [hx, (φ i ⟨x, hx⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val ((φ i).symm_apply_apply ⟨x, hx⟩)
        right_inv' := fun z hz ↦ by
          simp only [hz, ((φ i).symm ⟨z, hz⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val ((φ i).apply_symm_apply ⟨z, hz⟩)
        open_source := hU_open i
        open_target := (hW_cell i).isOpen
        continuousOn_toFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have heq : (U i).domRestrict
              (fun x ↦ if hx : x ∈ U i then (φ i ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)) else 0) =
              fun x : ↥(U i) ↦ (φ i x : EuclideanSpace ℝ (Fin n)) := by
            ext1 x; simp only [Set.domRestrict_apply, x.2, ↓reduceDIte]
          rw [heq]; exact continuous_subtype_val.comp (φ i).continuous
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have heq : (W i).domRestrict
              (fun z ↦ if hz : z ∈ W i then ((φ i).symm ⟨z, hz⟩ : M) else x₀) =
              fun z : ↥(W i) ↦ ((φ i).symm z : M) := by
            ext1 z; simp only [Set.domRestrict_apply, z.2, ↓reduceDIte]
          rw [heq]; exact continuous_subtype_val.comp (φ i).symm.continuous }
    have hmem : ∀ x : M, ∃ i : ι, x ∈ (e i).source := fun x ↦ by
      have hx : x ∈ ⋃ i, U i := hU_cover ▸ Set.mem_univ x
      exact Set.mem_iUnion.mp hx
    let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
      { atlas := Set.range e
        chartAt := fun x ↦ e (Classical.choose (hmem x))
        mem_chart_source := fun x ↦ Classical.choose_spec (hmem x)
        chart_mem_atlas := fun x ↦ ⟨Classical.choose (hmem x), rfl⟩ }
    have hman : @IsManifold ℝ _ (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _
        (𝓡 n) ∞ M _ cs := by
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M := cs
      refine isManifold_of_contDiffOn (𝓡 n) ∞ M fun e₁ e₂ he₁ he₂ ↦ ?_
      rcases he₁ with ⟨i, rfl⟩
      rcases he₂ with ⟨j, rfl⟩
      obtain ⟨F, hF_cd, hF_eq⟩ := htrans i j
      let S : Set (EuclideanSpace ℝ (Fin n)) :=
        {z | ∃ hz : z ∈ W i, ((φ i).symm ⟨z, hz⟩ : M) ∈ U j}
      have heq_set : (𝓡 n).symm ⁻¹' ((e i).symm ≫ₕ e j).source ∩ Set.range (𝓡 n) = S := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source, modelWithCornersSelf_coe_symm, id_eq,
          ModelWithCorners.range_eq_univ, Set.mem_univ, and_true, S, Set.mem_ofPred_eq]
        have hsrc_i : (e i).target = W i := rfl
        have hsrc_j : (e j).source = U j := rfl
        rw [hsrc_i, hsrc_j]
        by_cases hzW : z ∈ W i
        · have him : (e i).symm z = ((φ i).symm ⟨z, hzW⟩ : M) := by
            change (if hz : z ∈ W i then ((φ i).symm ⟨z, hz⟩ : M) else x₀) = _
            simp only [hzW, ↓reduceDIte]
          constructor
          · rintro ⟨_, hzu⟩; rw [him] at hzu; exact ⟨hzW, hzu⟩
          · rintro ⟨_, hzu⟩; rw [him]; exact ⟨hzW, hzu⟩
        · constructor
          · rintro ⟨h, _⟩; exact False.elim (hzW h)
          · rintro ⟨h, _⟩; exact False.elim (hzW h)
      rw [heq_set]
      refine hF_cd.congr fun z hz ↦ ?_
      rcases hz with ⟨hzW, hzu⟩
      have h1 : (e i).symm ((𝓡 n).symm z) = ((φ i).symm ⟨z, hzW⟩ : M) := by
        change (if hz : z ∈ W i then ((φ i).symm ⟨z, hz⟩ : M) else x₀) = _
        simp only [hzW, ↓reduceDIte]
      have h2 : (𝓡 n) ((e j) ((e i).symm ((𝓡 n).symm z))) =
          (φ j ⟨((φ i).symm ⟨z, hzW⟩ : M), hzu⟩ : EuclideanSpace ℝ (Fin n)) := by
        rw [h1]
        change (if hx : ((φ i).symm ⟨z, hzW⟩ : M) ∈ U j then _ else 0) = _
        simp only [hzu, ↓reduceDIte]
      change (𝓡 n) ((e j) ((e i).symm ((𝓡 n).symm z))) = F z
      rw [h2]
      exact (hF_eq z hzW hzu).symm
    exact ⟨cs, hman, hsc⟩

universe u in
/-- Conversely, every second-countable smooth $n$-manifold admits a countable open cover by domains
of homeomorphisms onto open cells (`IsOpenCell`) with smooth transition maps. -/
theorem exists_countable_openCell_cover_of_isManifold {n : ℕ} {M : Type u} [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] :
    ∃ (ι : Type u) (_ : Countable ι) (U : ι → Set M) (W : ι → Set (EuclideanSpace ℝ (Fin n)))
      (φ : ∀ i, ↥(U i) ≃ₜ ↥(W i)),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = Set.univ) ∧ (∀ i, IsOpenCell (W i)) ∧
        (∀ i j, ∃ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ ∞ F {z | ∃ hz : z ∈ W i, ((φ i).symm ⟨z, hz⟩ : M) ∈ U j} ∧
            ∀ (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ W i)
              (huj : ((φ i).symm ⟨z, hz⟩ : M) ∈ U j),
              F z = (φ j ⟨((φ i).symm ⟨z, hz⟩ : M), huj⟩ : EuclideanSpace ℝ (Fin n))) := by
  have hrad : ∀ x : M, ∃ r > 0,
      Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) x x) r ⊆
        (chartAt (EuclideanSpace ℝ (Fin n)) x).target := by
    intro x
    let e := chartAt (EuclideanSpace ℝ (Fin n)) x
    exact Metric.isOpen_iff.mp e.open_target (e x) (e.map_source (mem_chart_source _ x))
  choose r hr_pos hr_sub using hrad
  let U₀ : M → Set M := fun x ↦
    (chartAt (EuclideanSpace ℝ (Fin n)) x) ⁻¹'
      Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) x x) (r x) ∩
      (chartAt (EuclideanSpace ℝ (Fin n)) x).source
  let W₀ : M → Set (EuclideanSpace ℝ (Fin n)) := fun x ↦
    Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) x x) (r x)
  have hU₀_open : ∀ x : M, IsOpen (U₀ x) := fun x ↦ by
    let e := chartAt (EuclideanSpace ℝ (Fin n)) x
    dsimp only [U₀]; rw [Set.inter_comm]
    exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hx_mem : ∀ x : M, x ∈ U₀ x := fun x ↦
    ⟨Metric.mem_ball_self (hr_pos x), mem_chart_source _ x⟩
  have hU₀_univ : (⋃ x : M, U₀ x) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hx_mem x⟩
  obtain ⟨T, hT_cnt, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U₀ hU₀_open
  have hT_univ : (⋃ x ∈ T, U₀ x) = Set.univ := hT_cov.trans hU₀_univ
  have hT_sub : Countable ↥T := hT_cnt.to_subtype
  let φ₀ : ∀ x : M, ↥(U₀ x) ≃ₜ ↥(W₀ x) := fun x ↦
    { toFun := fun y ↦ ⟨chartAt (EuclideanSpace ℝ (Fin n)) x y.1, y.2.1⟩
      invFun := fun z ↦ ⟨(chartAt (EuclideanSpace ℝ (Fin n)) x).symm z.1, by
        have hz : z.1 ∈ W₀ x := z.2
        have hzt : z.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target := hr_sub x hz
        refine ⟨?_, (chartAt (EuclideanSpace ℝ (Fin n)) x).map_target hzt⟩
        rw [Set.mem_preimage, (chartAt (EuclideanSpace ℝ (Fin n)) x).right_inv hzt]
        exact hz⟩
      left_inv := fun y ↦ Subtype.ext ((chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv y.2.2)
      right_inv := fun z ↦
        Subtype.ext ((chartAt (EuclideanSpace ℝ (Fin n)) x).right_inv (hr_sub x z.2))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuousOn_iff_continuous_domRestrict.mp
          ((chartAt (EuclideanSpace ℝ (Fin n)) x).continuousOn.mono Set.inter_subset_right)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuousOn_iff_continuous_domRestrict.mp
          ((chartAt (EuclideanSpace ℝ (Fin n)) x).continuousOn_symm.mono (hr_sub x)) }
  refine ⟨↥T, hT_sub, fun i ↦ U₀ i.1, fun i ↦ W₀ i.1, fun i ↦ φ₀ i.1, fun i ↦ hU₀_open i.1, ?_,
    fun i ↦ isOpenCell_ball _ (hr_pos i.1), fun i j ↦ ?_⟩
  · simpa only [Set.iUnion_coe_set] using hT_univ
  · let e₁ := chartAt (EuclideanSpace ℝ (Fin n)) i.1
    let e₂ := chartAt (EuclideanSpace ℝ (Fin n)) j.1
    refine ⟨fun z ↦ e₂ (e₁.symm z), ?_, fun z hz huj ↦ rfl⟩
    have hcompat := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 n))
      (chart_mem_atlas _ i.1) (chart_mem_atlas _ j.1)).1
    refine hcompat.mono fun z hz ↦ ?_
    rcases hz with ⟨hzW, hzu⟩
    exact ⟨⟨hr_sub i.1 hzW, hzu.2⟩, ModelWithCorners.range_eq_univ (𝓡 n) ▸ Set.mem_univ z⟩

end Papers.arxiv_2604_23871
