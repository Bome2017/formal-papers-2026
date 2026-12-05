module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Nonlinear Lipschitz Operators, Lip Numbers, and Dahlquist Numbers

This module formalizes restricted Lipschitz constants `L_D(T)` and `\ell_D(T)`, the Lip number
`Lip_D(T)`, Fekete convergence, strong metric equivalence invariance, explicit contraction
renorming, the Banach fixed-point theorem under `Lip_D(T) < 1`, and the Dahlquist number `m_D(T)`
for `arXiv:2604.24037v1` in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.24037».IsLipschitzOn`, `Papers.«arxiv-2604.24037».IsLipschitzSelfMap`,
  `Papers.«arxiv-2604.24037».lubLip`, `Papers.«arxiv-2604.24037».glbLip`: restricted
  lub-Lipschitz and glb-Lipschitz constants `L_D(T)` and `\ell_D(T)`.
- `Papers.«arxiv-2604.24037».lipNumber`,
  `Papers.«arxiv-2604.24037».tendsto_lubLip_iterate_rpow`,
  `Papers.«arxiv-2604.24037».lipNumber_eq_of_stronglyEquivalent_dist`: Lip number `Lip_D(T)`,
  Fekete convergence, iterate homogeneity, and invariance under strong metric equivalence.
- `Papers.«arxiv-2604.24037».renormedDist`,
  `Papers.«arxiv-2604.24037».renormedDist_stronglyEquivalent`,
  `Papers.«arxiv-2604.24037».renormedDist_apply_le`,
  `Papers.«arxiv-2604.24037».existsUnique_fixedPt_of_lipNumber_lt_one`: explicit strongly
  equivalent metric renorming and Banach fixed point theorem when `Lip_D(T) < 1`.
- `Papers.«arxiv-2604.24037».dahlquistNumber`,
  `Papers.«arxiv-2604.24037».tendsto_dahlquist_quotient`: Dahlquist number `m_D(T)` via
  antitone convergence of `(1 - L_D(I - h T)) / h` on `(0, ∞)`.

## Source correspondence

Corresponds to `LLMlimit.tex` (`arXiv:2604.24037v1`):
- `\label{lips}` (lines 698–755): `IsLipschitzOn`, `IsLipschitzSelfMap`, `lubLip`, `glbLip`,
  `lipNumber`, `tendsto_lubLip_iterate_rpow`, `lipNumber_eq_of_stronglyEquivalent_dist`,
  `dahlquistNumber`, `tendsto_dahlquist_quotient`.
- Appendix A.1 (`\label{secA2}`): `renormedDist`, `renormedDist_apply_le`,
  `existsUnique_fixedPt_of_lipNumber_lt_one`.
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2604_24037

/-! ## 1. Lub-Lipschitz and Glb-Lipschitz Constants -/

section LubAndGlb

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `T : X → Y` is Lipschitz on a subset `D : Set X` if it admits a finite nonnegative
Lipschitz constant on `D`. -/
def IsLipschitzOn (D : Set X) (T : X → Y) : Prop :=
  ∃ K : ℝ≥0, LipschitzOnWith K T D

/-- A map `T : X → X` is a Lipschitz self-map on `D : Set X` if `T` maps `D` into `D` and is
Lipschitz on `D`. -/
def IsLipschitzSelfMap (D : Set X) (T : X → X) : Prop :=
  MapsTo T D D ∧ IsLipschitzOn D T

/-- Unfolding lemma for `IsLipschitzOn`. -/
lemma isLipschitzOn_def (D : Set X) (T : X → Y) :
    IsLipschitzOn D T = ∃ K : ℝ≥0, LipschitzOnWith K T D :=
  rfl

/-- Unfolding lemma for `IsLipschitzSelfMap`. -/
lemma isLipschitzSelfMap_def (D : Set X) (T : X → X) :
    IsLipschitzSelfMap D T = (MapsTo T D D ∧ IsLipschitzOn D T) :=
  rfl

/-- Equivalence between `IsLipschitzOn D T` and `Metric.IsLipschitz` of the restriction to `D`. -/
theorem isLipschitzOn_iff_isLipschitz_restrict (D : Set X) (T : X → Y) :
    IsLipschitzOn D T ↔ Metric.IsLipschitz (fun x : D ↦ T x.1) := by
  simp only [IsLipschitzOn, Metric.isLipschitz_iff, lipschitzOnWith_iff_dist_le_mul,
    lipschitzWith_iff_dist_le_mul, Subtype.forall, Subtype.dist_eq]

/-- Equivalence between `IsLipschitzOn D T` and existence of a real Lipschitz bound on `D`. -/
theorem isLipschitzOn_iff_exists_real (D : Set X) (T : X → Y) :
    IsLipschitzOn D T ↔
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ D, ∀ y ∈ D, dist (T x) (T y) ≤ L * dist x y := by
  rw [isLipschitzOn_iff_isLipschitz_restrict, Metric.isLipschitz_iff_exists_real]
  simp only [Subtype.forall, Subtype.dist_eq]

/-- Composition of Lipschitz maps on subsets is Lipschitz. -/
theorem IsLipschitzOn.comp {Z : Type*} [PseudoMetricSpace Z] {D : Set X} {E : Set Y}
    {g : Y → Z} {f : X → Y} (hg : IsLipschitzOn E g) (hf : IsLipschitzOn D f)
    (hmap : MapsTo f D E) : IsLipschitzOn D (g ∘ f) := by
  rcases hg with ⟨Kg, hKg⟩
  rcases hf with ⟨Kf, hKf⟩
  exact ⟨Kg * Kf, hKg.comp hKf hmap⟩

/-- Iterates of a Lipschitz self-map on `D` are Lipschitz self-maps on `D`. -/
theorem IsLipschitzSelfMap.iterate {D : Set X} {T : X → X} (hT : IsLipschitzSelfMap D T)
    (n : ℕ) : IsLipschitzSelfMap D (T^[n]) := by
  induction n with
  | zero => exact ⟨mapsTo_id D, ⟨1, LipschitzWith.id.lipschitzOnWith⟩⟩
  | succ n ih =>
    rw [Function.iterate_succ']
    exact ⟨hT.1.comp ih.1, hT.2.comp ih.2 ih.1⟩

/-- The lub-Lipschitz constant `L_D(T)` of `T : X → Y` on `D : Set X`, defined via
`Metric.lipschitzSeminorm` of the restricted map `D → Y`. -/
noncomputable def lubLip (D : Set X) (T : X → Y) : ℝ :=
  Metric.lipschitzSeminorm (fun x : D ↦ T x.1)

/-- Explicit equational unfolding of `lubLip`. -/
lemma lubLip_def (D : Set X) (T : X → Y) :
    lubLip D T = Metric.lipschitzSeminorm (fun x : D ↦ T x.1) :=
  rfl

/-- `lubLip D T` is always nonnegative. -/
theorem lubLip_nonneg (D : Set X) (T : X → Y) : 0 ≤ lubLip D T :=
  Metric.lipschitzSeminorm_nonneg _

/-- Congruence of `lubLip` under agreement on `D`. -/
theorem lubLip_congr {D : Set X} {T S : X → Y} (h : EqOn T S D) :
    lubLip D T = lubLip D S :=
  Metric.lipschitzSeminorm_congr fun x ↦ h x.2

/-- Totalized-value guard: if `T` is not Lipschitz on `D`, `lubLip D T = 0`. -/
theorem lubLip_eq_zero_of_not_isLipschitzOn {D : Set X} {T : X → Y}
    (h : ¬ IsLipschitzOn D T) : lubLip D T = 0 :=
  Metric.lipschitzSeminorm_eq_zero_of_not_isLipschitz
    (mt (isLipschitzOn_iff_isLipschitz_restrict D T).mpr h)

/-- Optimal restricted Lipschitz bound: `dist (T x) (T y) ≤ lubLip D T * dist x y` for `x, y ∈ D`
whenever `IsLipschitzOn D T`. -/
theorem dist_le_lubLip_mul_dist {D : Set X} {T : X → Y} (hT : IsLipschitzOn D T)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    dist (T x) (T y) ≤ lubLip D T * dist x y := by
  have h := Metric.dist_le_lipschitzSeminorm_mul_dist
    ((isLipschitzOn_iff_isLipschitz_restrict D T).mp hT) ⟨x, hx⟩ ⟨y, hy⟩
  simpa only [lubLip_def, Subtype.dist_eq] using h

/-- Characterization of `lubLip D T ≤ L` for `0 ≤ L` and `IsLipschitzOn D T`. -/
theorem lubLip_le_iff {D : Set X} {T : X → Y} (hT : IsLipschitzOn D T) {L : ℝ} (hL : 0 ≤ L) :
    lubLip D T ≤ L ↔ ∀ x ∈ D, ∀ y ∈ D, dist (T x) (T y) ≤ L * dist x y := by
  rw [lubLip_def, Metric.lipschitzSeminorm_le_iff
    ((isLipschitzOn_iff_isLipschitz_restrict D T).mp hT) hL]
  simp only [Subtype.forall, Subtype.dist_eq]

/-- Any uniform Lipschitz bound on `D` bounds `lubLip D T` from above. -/
theorem lubLip_le_of_forall {D : Set X} {T : X → Y} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ D, ∀ y ∈ D, dist (T x) (T y) ≤ L * dist x y) : lubLip D T ≤ L :=
  Metric.lipschitzSeminorm_le_of_forall hL fun x y ↦ h x.1 x.2 y.1 y.2

/-- Lower bound on `lubLip D T` from a single separated pair in `D`. -/
theorem le_lubLip_of_mul_dist_le {D : Set X} {T : X → Y} (hT : IsLipschitzOn D T)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) {M : ℝ} (hxy : 0 < dist x y)
    (hM : M * dist x y ≤ dist (T x) (T y)) : M ≤ lubLip D T :=
  Metric.le_lipschitzSeminorm_of_mul_dist_le
    ((isLipschitzOn_iff_isLipschitz_restrict D T).mp hT) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy hM

end LubAndGlb

section LubLipRatio

variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- Equivalence between `lubLip D T` and the supremum of difference-quotient ratios on `D`
when `D` is nontrivial in a metric space. -/
theorem lubLip_eq_sSup_ratio {D : Set X} {T : X → Y} (hD : D.Nontrivial) (hT : IsLipschitzOn D T) :
    lubLip D T = sSup { r : ℝ | ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ r = dist (T x) (T y) / dist x y } := by
  let S : Set ℝ := { r : ℝ | ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ r = dist (T x) (T y) / dist x y }
  obtain ⟨x₀, hx₀, y₀, hy₀, hne₀⟩ := hD
  have hS_ne : S.Nonempty := ⟨dist (T x₀) (T y₀) / dist x₀ y₀, x₀, hx₀, y₀, hy₀, hne₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨lubLip D T, ?_⟩
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (dist_le_lubLip_mul_dist hT hx hy)
  refine le_antisymm ?_ ?_
  · refine lubLip_le_of_forall (le_trans (div_nonneg dist_nonneg dist_nonneg)
      (le_csSup hS_bdd ⟨x₀, hx₀, y₀, hy₀, hne₀, rfl⟩)) fun x hx y hy ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (div_le_iff₀ (dist_pos.mpr hxy)).mp
        (le_csSup hS_bdd ⟨x, hx, y, hy, hxy, rfl⟩)
  · refine csSup_le hS_ne ?_
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (dist_le_lubLip_mul_dist hT hx hy)

end LubLipRatio

section LubAndGlbMore

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Restriction monotonicity of `lubLip`. -/
theorem lubLip_mono {D₁ D₂ : Set X} {T : X → Y} (hsub : D₁ ⊆ D₂) (hT : IsLipschitzOn D₂ T) :
    lubLip D₁ T ≤ lubLip D₂ T :=
  lubLip_le_of_forall (lubLip_nonneg D₂ T) fun _ hx _ hy ↦
    dist_le_lubLip_mul_dist hT (hsub hx) (hsub hy)

/-- Submultiplicativity of `lubLip` under composition. -/
theorem lubLip_comp_le {Z : Type*} [PseudoMetricSpace Z] {D : Set X} {E : Set Y}
    {g : Y → Z} {f : X → Y} (hg : IsLipschitzOn E g) (hf : IsLipschitzOn D f)
    (hmap : MapsTo f D E) :
    lubLip D (g ∘ f) ≤ lubLip E g * lubLip D f := by
  refine lubLip_le_of_forall (mul_nonneg (lubLip_nonneg E g) (lubLip_nonneg D f)) fun x hx y hy ↦ ?_
  calc dist (g (f x)) (g (f y))
      ≤ lubLip E g * dist (f x) (f y) := dist_le_lubLip_mul_dist hg (hmap hx) (hmap hy)
    _ ≤ lubLip E g * (lubLip D f * dist x y) :=
      mul_le_mul_of_nonneg_left (dist_le_lubLip_mul_dist hf hx hy) (lubLip_nonneg E g)
    _ = (lubLip E g * lubLip D f) * dist x y := (mul_assoc _ _ _).symm

/-- Submultiplicativity for iterates of a Lipschitz self-map. -/
theorem lubLip_iterate_add_le {D : Set X} {T : X → X} (hT : IsLipschitzSelfMap D T) (m n : ℕ) :
    lubLip D (T^[m + n]) ≤ lubLip D (T^[m]) * lubLip D (T^[n]) := by
  rw [Function.iterate_add]
  exact lubLip_comp_le (hT.iterate m).2 (hT.iterate n).2 (hT.iterate n).1

/-- Power bound for iterates of a Lipschitz self-map. -/
theorem lubLip_iterate_le_pow {D : Set X} {T : X → X} (hT : IsLipschitzSelfMap D T) (n : ℕ) :
    lubLip D (T^[n]) ≤ lubLip D T ^ n := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, pow_zero]
    exact lubLip_le_of_forall zero_le_one fun _ _ _ _ ↦ by simp
  | succ n ih =>
    rw [Function.iterate_succ', pow_succ']
    calc lubLip D (T ∘ T^[n])
        ≤ lubLip D T * lubLip D (T^[n]) := lubLip_comp_le hT.2 (hT.iterate n).2 (hT.iterate n).1
      _ ≤ lubLip D T * (lubLip D T ^ n) := mul_le_mul_of_nonneg_left ih (lubLip_nonneg D T)

/-- `lubLip D id ≤ 1`. -/
theorem lubLip_id_le_one (D : Set X) : lubLip D id ≤ 1 := by
  refine lubLip_le_of_forall zero_le_one fun _ _ _ _ ↦ ?_
  simp

/-- On a nontrivial subset of a metric space, `lubLip D id = 1`. -/
theorem lubLip_id {M : Type*} [MetricSpace M] {D : Set M} (hD : D.Nontrivial) :
    lubLip D id = 1 := by
  have hnt : Nontrivial D := hD.coe_sort
  exact Metric.lipschitzSeminorm_id_eq_one

section SeminormedTarget

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Negation invariance of `lubLip`. -/
@[simp]
theorem lubLip_neg (D : Set X) (T : X → E) : lubLip D (-T) = lubLip D T :=
  Metric.lipschitzSeminorm_neg (fun x : D ↦ T x.1)

/-- Triangle inequality for `lubLip` on Lipschitz maps. -/
theorem lubLip_add_le {D : Set X} {T S : X → E} (hT : IsLipschitzOn D T) (hS : IsLipschitzOn D S) :
    lubLip D (T + S) ≤ lubLip D T + lubLip D S :=
  Metric.lipschitzSeminorm_add_le ((isLipschitzOn_iff_isLipschitz_restrict D T).mp hT)
    ((isLipschitzOn_iff_isLipschitz_restrict D S).mp hS)

/-- Triangle inequality for differences under `lubLip`. -/
theorem lubLip_sub_le {D : Set X} {T S : X → E} (hT : IsLipschitzOn D T) (hS : IsLipschitzOn D S) :
    lubLip D (T - S) ≤ lubLip D T + lubLip D S :=
  Metric.lipschitzSeminorm_sub_le ((isLipschitzOn_iff_isLipschitz_restrict D T).mp hT)
    ((isLipschitzOn_iff_isLipschitz_restrict D S).mp hS)

/-- Absolute homogeneity of `lubLip` over `ℝ`. -/
@[simp]
theorem lubLip_smul [NormedSpace ℝ E] (D : Set X) (c : ℝ) (T : X → E) :
    lubLip D (c • T) = |c| * lubLip D T :=
  Metric.lipschitzSeminorm_smul c (fun x : D ↦ T x.1)

end SeminormedTarget

section ContinuousLinearMapLub

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Any continuous linear map `A : E →L[ℝ] F` is Lipschitz on any subset `D : Set E`. -/
theorem isLipschitzOn_clm (D : Set E) (A : E →L[ℝ] F) : IsLipschitzOn D A :=
  ⟨‖A‖₊, A.lipschitzWith.lipschitzOnWith⟩

/-- `lubLip D A ≤ ‖A‖` for any continuous linear map `A : E →L[ℝ] F` and subset `D`. -/
theorem lubLip_clm_le (D : Set E) (A : E →L[ℝ] F) : lubLip D A ≤ ‖A‖ :=
  lubLip_le_of_forall (norm_nonneg A) fun x _ y _ ↦ A.dist_le_opNorm x y

/-- On `Set.univ`, `lubLip Set.univ A = ‖A‖` for any continuous linear map `A : E →L[ℝ] F`. -/
@[simp]
theorem lubLip_univ_clm (A : E →L[ℝ] F) : lubLip Set.univ A = ‖A‖ := by
  refine le_antisymm (lubLip_clm_le Set.univ A) ?_
  refine A.opNorm_le_bound (lubLip_nonneg Set.univ A) fun x ↦ ?_
  have h := dist_le_lubLip_mul_dist (isLipschitzOn_clm Set.univ A) (mem_univ x) (mem_univ (0 : E))
  simpa only [map_zero, dist_zero_right] using h

end ContinuousLinearMapLub

/-- The glb-Lipschitz constant `\ell_D(T)` of `T : X → Y` on `D : Set X`. -/
noncomputable def glbLip (D : Set X) (T : X → Y) : ℝ :=
  sInf { r : ℝ | ∃ x ∈ D, ∃ y ∈ D, dist x y ≠ 0 ∧ r = dist (T x) (T y) / dist x y }

/-- Unfolding lemma for `glbLip`. -/
lemma glbLip_def (D : Set X) (T : X → Y) :
    glbLip D T = sInf { r : ℝ | ∃ x ∈ D, ∃ y ∈ D, dist x y ≠ 0 ∧
      r = dist (T x) (T y) / dist x y } :=
  rfl

/-- `glbLip D T` is always nonnegative. -/
theorem glbLip_nonneg (D : Set X) (T : X → Y) : 0 ≤ glbLip D T :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ div_nonneg dist_nonneg dist_nonneg

/-- Optimal lower Lipschitz bound: `glbLip D T * dist x y ≤ dist (T x) (T y)` for all `x, y ∈ D`. -/
theorem glbLip_mul_dist_le {D : Set X} {T : X → Y} {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    glbLip D T * dist x y ≤ dist (T x) (T y) := by
  by_cases h0 : dist x y = 0
  · simp [h0, dist_nonneg]
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
    have hbdd : BddBelow
        { r : ℝ | ∃ a ∈ D, ∃ b ∈ D, dist a b ≠ 0 ∧ r = dist (T a) (T b) / dist a b } :=
      ⟨0, fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ div_nonneg dist_nonneg dist_nonneg⟩
    exact (le_div_iff₀ hpos).mp (csInf_le hbdd ⟨x, hx, y, hy, h0, rfl⟩)

/-- If `D` contains two points at positive distance and `T` is Lipschitz on `D`, then
`glbLip D T ≤ lubLip D T`. -/
theorem glbLip_le_lubLip {D : Set X} {T : X → Y} (hT : IsLipschitzOn D T)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) (hxy : dist x y ≠ 0) :
    glbLip D T ≤ lubLip D T := by
  have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
  exact le_of_mul_le_mul_right ((glbLip_mul_dist_le hx hy).trans (dist_le_lubLip_mul_dist hT hx hy))
    hpos

end LubAndGlbMore

/-! ## 2. Lip Number, Fekete Limit, Metric Invariance, and Contraction Renorming -/

section LipNumber

variable {X : Type*} [PseudoMetricSpace X]

/-- The Lip number `Lip_D(T) = inf_{n ≥ 1} L_D(T^n)^{1/n}` of a self-map `T` on `D : Set X`. -/
noncomputable def lipNumber (D : Set X) (T : X → X) : ℝ :=
  ⨅ n : ℕ+, (lubLip D (T^[(n : ℕ)])) ^ (1 / ((n : ℕ) : ℝ))

/-- Unfolding lemma for `lipNumber`. -/
lemma lipNumber_def (D : Set X) (T : X → X) :
    lipNumber D T = ⨅ n : ℕ+, (lubLip D (T^[(n : ℕ)])) ^ (1 / ((n : ℕ) : ℝ)) :=
  rfl

/-- `lipNumber D T` is always nonnegative. -/
theorem lipNumber_nonneg (D : Set X) (T : X → X) : 0 ≤ lipNumber D T :=
  Real.iInf_nonneg fun n ↦ Real.rpow_nonneg (lubLip_nonneg D (T^[(n : ℕ)])) _

/-- Boundedness below of the `n`-th root sequence of `lubLip D (T^[n])`. -/
private lemma bddBelow_lubLip_rpow (D : Set X) (T : X → X) :
    BddBelow (range fun n : ℕ+ ↦ (lubLip D (T^[(n : ℕ)])) ^ (1 / ((n : ℕ) : ℝ))) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.rpow_nonneg (lubLip_nonneg D (T^[(n : ℕ)])) _⟩

/-- `lipNumber D T ≤ (lubLip D (T^[n])) ^ (1 / n)` for every `n ≥ 1`. -/
theorem lipNumber_le_rpow (D : Set X) (T : X → X) {n : ℕ} (hn : n ≠ 0) :
    lipNumber D T ≤ (lubLip D (T^[n])) ^ (1 / (n : ℝ)) := by
  let k : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
  exact ciInf_le (bddBelow_lubLip_rpow D T) k

/-- `lipNumber D T ≤ lubLip D T`. -/
theorem lipNumber_le_lubLip (D : Set X) (T : X → X) : lipNumber D T ≤ lubLip D T := by
  simpa using lipNumber_le_rpow D T one_ne_zero

/-- For a Lipschitz self-map `T` on `D`, `Submultiplicative (fun n ↦ lubLip D (T^[n]))` holds. -/
private theorem submultiplicative_lubLip_iterate {D : Set X} {T : X → X}
    (hT : IsLipschitzSelfMap D T) :
    Submultiplicative (fun n : ℕ ↦ lubLip D (T^[n])) :=
  fun m n ↦ lubLip_iterate_add_le hT m n

/-- Identification of the `Submultiplicative.lim` of `fun n ↦ lubLip D (T^[n])` with
`lipNumber D T`. -/
private theorem submultiplicative_lubLip_lim_eq {D : Set X} {T : X → X}
    (hT : IsLipschitzSelfMap D T) :
    (submultiplicative_lubLip_iterate hT).lim = lipNumber D T := by
  rw [Submultiplicative.lim, lipNumber_def]
  have himg : ((fun n : ℕ ↦ lubLip D (T^[n]) ^ (n : ℝ)⁻¹) '' Ici 1) =
      range (fun n : ℕ+ ↦ (lubLip D (T^[(n : ℕ)])) ^ (1 / ((n : ℕ) : ℝ))) := by
    ext y
    simp only [mem_image, mem_Ici, mem_range, one_div]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, hn⟩, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, n.pos, rfl⟩
  rw [himg, sInf_range]

/-- **Fekete limit for the Lip number**: for any Lipschitz self-map `T` on `D`,
`L_D(T^n)^{1/n} → Lip_D(T)` as `n → ∞`. -/
theorem tendsto_lubLip_iterate_rpow {D : Set X} {T : X → X} (hT : IsLipschitzSelfMap D T) :
    Tendsto (fun n : ℕ ↦ (lubLip D (T^[n])) ^ (1 / (n : ℝ))) atTop (𝓝 (lipNumber D T)) := by
  have hlim := (submultiplicative_lubLip_iterate hT).tendsto_lim (fun n ↦ lubLip_nonneg D _)
  rw [submultiplicative_lubLip_lim_eq hT] at hlim
  simpa only [one_div] using hlim

/-- Subsequence Fekete limit over `ℕ+`. -/
theorem tendsto_lubLip_pnat_rpow {D : Set X} {T : X → X} (hT : IsLipschitzSelfMap D T) :
    Tendsto (fun n : ℕ+ ↦ (lubLip D (T^[(n : ℕ)])) ^ (1 / ((n : ℕ) : ℝ))) atTop
      (𝓝 (lipNumber D T)) :=
  (tendsto_lubLip_iterate_rpow hT).comp tendsto_PNat_val_atTop_atTop

/-- `lipNumber D (T^[m]) = (lipNumber D T) ^ m` for every `m ≥ 1`. -/
theorem lipNumber_iterate {D : Set X} {T : X → X} (hT : IsLipschitzSelfMap D T)
    {m : ℕ} (hm : m ≠ 0) :
    lipNumber D (T^[m]) = (lipNumber D T) ^ m := by
  have h1 := tendsto_lubLip_iterate_rpow (hT.iterate m)
  have h2 : Tendsto (fun n : ℕ ↦ (lubLip D ((T^[m])^[n])) ^ (1 / (n : ℝ))) atTop
      (𝓝 ((lipNumber D T) ^ m)) := by
    have hpow := ((tendsto_lubLip_iterate_rpow hT).comp
      (strictMono_mul_left_of_pos (Nat.pos_of_ne_zero hm)).tendsto_atTop).pow m
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    rw [← Function.iterate_mul]
    have hnn : (0 : ℝ) ≤ lubLip D (T^[m * n]) := lubLip_nonneg D _
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hnn]
    congr 1
    rw [Nat.cast_mul, one_div, one_div, mul_inv, mul_comm (m : ℝ)⁻¹, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm), mul_one]
  exact tendsto_nhds_unique h1 h2

/-- On a nontrivial subset of a metric space, `lipNumber D id = 1`. -/
theorem lipNumber_id {M : Type*} [MetricSpace M] {D : Set M} (hD : D.Nontrivial) :
    lipNumber D id = 1 := by
  refine le_antisymm ?_ ?_
  · simpa only [lubLip_id hD] using lipNumber_le_lubLip D id
  · refine le_ciInf fun n ↦ ?_
    have hid : ((id : M → M)^[(n : ℕ)]) = id := Function.iterate_id n
    rw [hid, lubLip_id hD, Real.one_rpow]

/-- If `lubLip D (T^[n]) ≤ C * r ^ n` for all `n ≥ 1` with `0 ≤ r`, then `lipNumber D T ≤ r`. -/
theorem lipNumber_le_of_bound {D : Set X} {T : X → X} (hT : IsLipschitzSelfMap D T)
    {C r : ℝ} (hr : 0 ≤ r) (h : ∀ n : ℕ, 0 < n → lubLip D (T^[n]) ≤ C * r ^ n) :
    lipNumber D T ≤ r := by
  have hC : 0 < max C 1 := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ (max C 1) ^ (1 / (n : ℝ)) * r) atTop (𝓝 r) := by
    have hpow : Tendsto (fun n : ℕ ↦ (max C 1) ^ ((n : ℝ)⁻¹)) atTop
        (𝓝 ((max C 1) ^ (0 : ℝ))) :=
      ((Real.continuous_const_rpow hC.ne').tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
    simpa only [Real.rpow_zero, one_mul, one_div] using hpow.mul_const r
  refine le_of_tendsto_of_tendsto (tendsto_lubLip_iterate_rpow hT) hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hbn : lubLip D (T^[n]) ≤ max C 1 * r ^ n := (h n hn).trans (by gcongr; exact le_max_left C 1)
  calc (lubLip D (T^[n])) ^ (1 / (n : ℝ))
      ≤ (max C 1 * r ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (lubLip_nonneg D _) hbn (by positivity)
    _ = (max C 1) ^ (1 / (n : ℝ)) * (r ^ n) ^ (1 / (n : ℝ)) :=
        Real.mul_rpow hC.le (pow_nonneg hr n)
    _ = (max C 1) ^ (1 / (n : ℝ)) * r := by
        rw [one_div, Real.pow_rpow_inv_natCast hr hn.ne']

/-- Helper lemma: iterate intertwining under a semiconjugacy `e : D₁ → D₂`. -/
private lemma iterate_val_eq_of_conj {X₁ X₂ : Type*} {D₁ : Set X₁} {D₂ : Set X₂}
    {T₁ : X₁ → X₁} {T₂ : X₂ → X₂} (hT₁ : MapsTo T₁ D₁ D₁)
    (e : D₁ → D₂) (hconj : ∀ x : D₁, (e ⟨T₁ x.1, hT₁ x.2⟩).1 = T₂ (e x).1) (n : ℕ) (x : D₁) :
    (e ⟨T₁^[n] x.1, hT₁.iterate n x.2⟩).1 = T₂^[n] (e x).1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h1 : (⟨T₁^[n + 1] x.1, hT₁.iterate (n + 1) x.2⟩ : D₁) =
        ⟨T₁^[n] (T₁ x.1), hT₁.iterate n (hT₁ x.2)⟩ := by
      apply Subtype.ext
      exact Function.iterate_succ_apply T₁ n x.1
    rw [h1, ih ⟨T₁ x.1, hT₁ x.2⟩, hconj x, ← Function.iterate_succ_apply]

/-- One-sided Lip number comparison under bi-Lipschitz semiconjugacy. -/
private lemma lipNumber_le_of_biLipschitz_conj
    {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    {D₁ : Set X₁} {D₂ : Set X₂} {T₁ : X₁ → X₁} {T₂ : X₂ → X₂}
    (hT₁ : IsLipschitzSelfMap D₁ T₁) (hT₂ : IsLipschitzSelfMap D₂ T₂)
    (e : D₁ → D₂) (hconj : ∀ x : D₁, (e ⟨T₁ x.1, hT₁.1 x.2⟩).1 = T₂ (e x).1)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlow : ∀ x y : D₁, c₁ * dist x y ≤ dist (e x) (e y))
    (hupp : ∀ x y : D₁, dist (e x) (e y) ≤ c₂ * dist x y) :
    lipNumber D₁ T₁ ≤ lipNumber D₂ T₂ := by
  have hle_lub : ∀ n : ℕ, lubLip D₁ (T₁^[n]) ≤ (c₂ / c₁) * lubLip D₂ (T₂^[n]) := fun n ↦ by
    refine lubLip_le_of_forall (mul_nonneg (div_nonneg hc₂.le hc₁.le) (lubLip_nonneg D₂ _))
      fun x hx y hy ↦ ?_
    have h1 : c₁ * dist (T₁^[n] x) (T₁^[n] y) ≤
        dist (e ⟨T₁^[n] x, hT₁.1.iterate n hx⟩) (e ⟨T₁^[n] y, hT₁.1.iterate n hy⟩) := by
      simpa only [Subtype.dist_eq] using
        hlow ⟨T₁^[n] x, hT₁.1.iterate n hx⟩ ⟨T₁^[n] y, hT₁.1.iterate n hy⟩
    rw [Subtype.dist_eq, iterate_val_eq_of_conj hT₁.1 e hconj n ⟨x, hx⟩,
      iterate_val_eq_of_conj hT₁.1 e hconj n ⟨y, hy⟩] at h1
    have h2 : dist (T₂^[n] (e ⟨x, hx⟩).1) (T₂^[n] (e ⟨y, hy⟩).1) ≤
        lubLip D₂ (T₂^[n]) * dist (e ⟨x, hx⟩) (e ⟨y, hy⟩) := by
      simpa only [Subtype.dist_eq] using
        dist_le_lubLip_mul_dist (hT₂.iterate n).2 (e ⟨x, hx⟩).2 (e ⟨y, hy⟩).2
    have h3 : lubLip D₂ (T₂^[n]) * dist (e ⟨x, hx⟩) (e ⟨y, hy⟩) ≤
        lubLip D₂ (T₂^[n]) * (c₂ * dist x y) := by
      have hup := hupp ⟨x, hx⟩ ⟨y, hy⟩
      rw [Subtype.dist_eq] at hup
      exact mul_le_mul_of_nonneg_left hup (lubLip_nonneg D₂ _)
    have h4 : c₁ * dist (T₁^[n] x) (T₁^[n] y) ≤ lubLip D₂ (T₂^[n]) * c₂ * dist x y := by
      linarith
    calc dist (T₁^[n] x) (T₁^[n] y)
        ≤ (lubLip D₂ (T₂^[n]) * c₂ * dist x y) / c₁ := (le_div_iff₀' hc₁).mpr h4
      _ = (c₂ / c₁) * lubLip D₂ (T₂^[n]) * dist x y := by ring
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (c₂ / c₁) ^ (1 / (n : ℝ)) *
      (lubLip D₂ (T₂^[n])) ^ (1 / (n : ℝ))) atTop (𝓝 (1 * lipNumber D₂ T₂)) := by
    have hC : 0 < c₂ / c₁ := div_pos hc₂ hc₁
    have hpow : Tendsto (fun n : ℕ ↦ (c₂ / c₁) ^ ((n : ℝ)⁻¹)) atTop
        (𝓝 ((c₂ / c₁) ^ (0 : ℝ))) :=
      ((Real.continuous_const_rpow hC.ne').tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
    rw [Real.rpow_zero] at hpow
    have hpow' : Tendsto (fun n : ℕ ↦ (c₂ / c₁) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
      simpa only [one_div] using hpow
    exact hpow'.mul (tendsto_lubLip_iterate_rpow hT₂)
  rw [one_mul] at hlim_rhs
  refine le_of_tendsto_of_tendsto (tendsto_lubLip_iterate_rpow hT₁) hlim_rhs ?_
  filter_upwards [eventually_gt_atTop 0] with n _
  calc (lubLip D₁ (T₁^[n])) ^ (1 / (n : ℝ))
      ≤ ((c₂ / c₁) * lubLip D₂ (T₂^[n])) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (lubLip_nonneg D₁ _) (hle_lub n) (by positivity)
    _ = (c₂ / c₁) ^ (1 / (n : ℝ)) * (lubLip D₂ (T₂^[n])) ^ (1 / (n : ℝ)) :=
        Real.mul_rpow (div_nonneg hc₂.le hc₁.le) (lubLip_nonneg D₂ _)

/-- **Strong metric equivalence invariance of the Lip number**: if `e : D₁ → D₂` is a
bijective semiconjugacy between `(D₁, T₁)` and `(D₂, T₂)` satisfying
`c₁ * dist x y ≤ dist (e x) (e y) ≤ c₂ * dist x y` with `0 < c₁ ≤ c₂`, then
`lipNumber D₁ T₁ = lipNumber D₂ T₂`. -/
theorem lipNumber_eq_of_stronglyEquivalent_dist
    {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    {D₁ : Set X₁} {D₂ : Set X₂} {T₁ : X₁ → X₁} {T₂ : X₂ → X₂}
    (hT₁ : IsLipschitzSelfMap D₁ T₁) (hT₂ : IsLipschitzSelfMap D₂ T₂)
    (e : D₁ → D₂) (he_bij : Function.Bijective e)
    (hconj : ∀ x : D₁, (e ⟨T₁ x.1, hT₁.1 x.2⟩).1 = T₂ (e x).1)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hlow : ∀ x y : D₁, c₁ * dist x y ≤ dist (e x) (e y))
    (hupp : ∀ x y : D₁, dist (e x) (e y) ≤ c₂ * dist x y) :
    lipNumber D₁ T₁ = lipNumber D₂ T₂ := by
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  have h12 := lipNumber_le_of_biLipschitz_conj hT₁ hT₂ e hconj hc₁ hc₂_pos hlow hupp
  let eqv := Equiv.ofBijective e he_bij
  have hconj_symm : ∀ y : D₂, (eqv.symm ⟨T₂ y.1, hT₂.1 y.2⟩).1 = T₁ (eqv.symm y).1 := by
    intro y
    have hL : e (eqv.symm ⟨T₂ y.1, hT₂.1 y.2⟩) = ⟨T₂ y.1, hT₂.1 y.2⟩ := eqv.apply_symm_apply _
    have hR : e ⟨T₁ (eqv.symm y).1, hT₁.1 (eqv.symm y).2⟩ = ⟨T₂ y.1, hT₂.1 y.2⟩ := by
      apply Subtype.ext
      rw [hconj (eqv.symm y)]
      congr 1
      exact congrArg Subtype.val (eqv.apply_symm_apply y)
    exact congrArg Subtype.val (he_bij.injective (hL.trans hR.symm))
  have hlow_inv : ∀ u v : D₂, c₂⁻¹ * dist u v ≤ dist (eqv.symm u) (eqv.symm v) := fun u v ↦ by
    have hu := hupp (eqv.symm u) (eqv.symm v)
    change dist (e (eqv.symm u)) (e (eqv.symm v)) ≤ c₂ * dist (eqv.symm u) (eqv.symm v) at hu
    have heu : e (eqv.symm u) = u := eqv.apply_symm_apply u
    have hev : e (eqv.symm v) = v := eqv.apply_symm_apply v
    rw [heu, hev] at hu
    exact (inv_mul_le_iff₀ hc₂_pos).mpr hu
  have hupp_inv : ∀ u v : D₂, dist (eqv.symm u) (eqv.symm v) ≤ c₁⁻¹ * dist u v := fun u v ↦ by
    have hl := hlow (eqv.symm u) (eqv.symm v)
    change c₁ * dist (eqv.symm u) (eqv.symm v) ≤ dist (e (eqv.symm u)) (e (eqv.symm v)) at hl
    have heu : e (eqv.symm u) = u := eqv.apply_symm_apply u
    have hev : e (eqv.symm v) = v := eqv.apply_symm_apply v
    rw [heu, hev] at hl
    calc dist (eqv.symm u) (eqv.symm v)
        ≤ dist u v / c₁ := (le_div_iff₀' hc₁).mpr hl
      _ = c₁⁻¹ * dist u v := by rw [div_eq_inv_mul]
  have h21 := lipNumber_le_of_biLipschitz_conj hT₂ hT₁ eqv.symm hconj_symm
    (inv_pos.mpr hc₂_pos) (inv_pos.mpr hc₁) hlow_inv hupp_inv
  exact le_antisymm h12 h21

section Renorming

/-- Explicit renormed distance `d^*(x, y) = ∑_{k=0}^{n-1} r^{n - 1 - k} dist(T^k x, T^k y)` on
`X` adapted to `T`, `n ≥ 1`, and rate `r > 0`. -/
noncomputable def renormedDist (T : X → X) (n : ℕ) (r : ℝ) (x y : X) : ℝ :=
  ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * dist (T^[k] x) (T^[k] y)

/-- Unfolding lemma for `renormedDist`. -/
lemma renormedDist_def (T : X → X) (n : ℕ) (r : ℝ) (x y : X) :
    renormedDist T n r x y =
      ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * dist (T^[k] x) (T^[k] y) :=
  rfl

/-- Nonnegativity of `renormedDist` for `0 ≤ r`. -/
theorem renormedDist_nonneg (T : X → X) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    0 ≤ renormedDist T n r x y :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hr _) dist_nonneg

/-- Diagonal vanishing of `renormedDist`. -/
@[simp]
theorem renormedDist_self (T : X → X) (n : ℕ) (r : ℝ) (x : X) :
    renormedDist T n r x x = 0 := by
  simp [renormedDist_def]

/-- Symmetry of `renormedDist`. -/
theorem renormedDist_comm (T : X → X) (n : ℕ) (r : ℝ) (x y : X) :
    renormedDist T n r x y = renormedDist T n r y x := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dist_comm]

/-- Triangle inequality for `renormedDist` when `0 ≤ r`. -/
theorem renormedDist_triangle (T : X → X) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (x y z : X) :
    renormedDist T n r x z ≤ renormedDist T n r x y + renormedDist T n r y z := by
  rw [renormedDist_def, renormedDist_def, renormedDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc r ^ (n - 1 - k) * dist (T^[k] x) (T^[k] z)
      ≤ r ^ (n - 1 - k) * (dist (T^[k] x) (T^[k] y) + dist (T^[k] y) (T^[k] z)) :=
        mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (pow_nonneg hr _)
    _ = r ^ (n - 1 - k) * dist (T^[k] x) (T^[k] y) +
          r ^ (n - 1 - k) * dist (T^[k] y) (T^[k] z) := by ring

/-- Separation of `renormedDist` on a metric space when `0 < r` and `0 < n`. -/
theorem eq_of_renormedDist_eq_zero {M : Type*} [MetricSpace M] {T : M → M} {n : ℕ}
    (hn : 0 < n) {r : ℝ} (hr : 0 < r) {x y : M} (h : renormedDist T n r x y = 0) : x = y := by
  have hterm : r ^ (n - 1 - 0) * dist (T^[0] x) (T^[0] y) ≤ renormedDist T n r x y := by
    rw [renormedDist_def]
    exact Finset.single_le_sum (f := fun k ↦ r ^ (n - 1 - k) * dist (T^[k] x) (T^[k] y))
      (fun k _ ↦ mul_nonneg (pow_pos hr _).le dist_nonneg) (Finset.mem_range.mpr hn)
  rw [h, Function.iterate_zero_apply, Function.iterate_zero_apply] at hterm
  have hle : dist x y ≤ 0 := nonpos_of_mul_nonpos_right hterm (pow_pos hr _)
  exact dist_le_zero.mp hle

/-- Strong metric equivalence bounds for `renormedDist T n r` on `D`:
`r ^ (n - 1) * dist x y ≤ renormedDist T n r x y ≤ C * dist x y` for all `x, y ∈ D`. -/
theorem renormedDist_stronglyEquivalent {D : Set X} {T : X → X} (hT : IsLipschitzSelfMap D T)
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    r ^ (n - 1) * dist x y ≤ renormedDist T n r x y ∧
      renormedDist T n r x y ≤
        (∑ k ∈ Finset.range n, r ^ (n - 1 - k) * lubLip D T ^ k) * dist x y := by
  constructor
  · have hsingle : r ^ (n - 1 - 0) * dist (T^[0] x) (T^[0] y) ≤ renormedDist T n r x y := by
      rw [renormedDist_def]
      exact Finset.single_le_sum (f := fun k ↦ r ^ (n - 1 - k) * dist (T^[k] x) (T^[k] y))
        (fun k _ ↦ mul_nonneg (pow_nonneg hr _) dist_nonneg) (Finset.mem_range.mpr hn)
    simpa only [Nat.sub_zero, Function.iterate_zero_apply] using hsingle
  · rw [renormedDist_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdk : dist (T^[k] x) (T^[k] y) ≤ lubLip D T ^ k * dist x y := by
      calc dist (T^[k] x) (T^[k] y)
          ≤ lubLip D (T^[k]) * dist x y := dist_le_lubLip_mul_dist (hT.iterate k).2 hx hy
        _ ≤ lubLip D T ^ k * dist x y :=
          mul_le_mul_of_nonneg_right (lubLip_iterate_le_pow hT k) dist_nonneg
    calc r ^ (n - 1 - k) * dist (T^[k] x) (T^[k] y)
        ≤ r ^ (n - 1 - k) * (lubLip D T ^ k * dist x y) :=
          mul_le_mul_of_nonneg_left hdk (pow_nonneg hr _)
      _ = r ^ (n - 1 - k) * lubLip D T ^ k * dist x y := by ring

/-- One-step contraction bound for `renormedDist T n r`: if `lubLip D (T^[n]) ≤ r ^ n`, then
`renormedDist T n r (T x) (T y) ≤ r * renormedDist T n r x y` for all `x, y ∈ D`. -/
theorem renormedDist_apply_le {D : Set X} {T : X → X} (hT : IsLipschitzSelfMap D T)
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hle : lubLip D (T^[n]) ≤ r ^ n)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    renormedDist T n r (T x) (T y) ≤ r * renormedDist T n r x y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  dsimp only [renormedDist]
  rw [Finset.sum_range_succ, Nat.succ_sub_one, Nat.sub_self, pow_zero, one_mul,
    ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
  have hswap : ∀ k ∈ Finset.range m,
      r ^ (m - k) * dist (T^[k] (T x)) (T^[k] (T y)) =
        r * (r ^ (m - (k + 1)) * dist (T^[k + 1] x) (T^[k + 1] y)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hpow : m - k = (m - (k + 1)) + 1 := by omega
    rw [hpow, pow_succ', Function.iterate_succ_apply, Function.iterate_succ_apply]
    ring
  rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
  have hshift : ∑ k ∈ Finset.range m, r ^ (m - (k + 1)) * dist (T^[k + 1] x) (T^[k + 1] y) =
      (∑ k ∈ Finset.range (m + 1), r ^ (m - k) * dist (T^[k] x) (T^[k] y)) -
        r ^ m * dist x y := by
    rw [Finset.sum_range_succ', Nat.sub_zero, Function.iterate_zero_apply,
      Function.iterate_zero_apply, add_sub_cancel_right]
  rw [hshift]
  have hlast : dist (T^[m + 1] x) (T^[m + 1] y) ≤ r ^ (m + 1) * dist x y := by
    calc dist (T^[m + 1] x) (T^[m + 1] y)
        ≤ lubLip D (T^[m + 1]) * dist x y :=
          dist_le_lubLip_mul_dist (hT.iterate (m + 1)).2 hx hy
      _ ≤ r ^ (m + 1) * dist x y := mul_le_mul_of_nonneg_right hle dist_nonneg
  calc r * ((∑ k ∈ Finset.range (m + 1), r ^ (m - k) * dist (T^[k] x) (T^[k] y)) -
          r ^ m * dist x y) + dist (T^[m + 1] x) (T^[m + 1] y)
      ≤ r * ((∑ k ∈ Finset.range (m + 1), r ^ (m - k) * dist (T^[k] x) (T^[k] y)) -
          r ^ m * dist x y) + r ^ (m + 1) * dist x y := add_le_add_right hlast _
    _ = r * ∑ k ∈ Finset.range (m + 1), r ^ (m - k) * dist (T^[k] x) (T^[k] y) := by
          rw [pow_succ']
          ring

/-- Existence of an explicit strongly equivalent metric renorming on `D` with contraction factor
at most `r = lipNumber D T + ε` for any `ε > 0`. -/
theorem exists_renormedDist_le {D : Set X} {T : X → X} (hT : IsLipschitzSelfMap D T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      (∀ x ∈ D, ∀ y ∈ D, (lipNumber D T + ε) ^ (n - 1) * dist x y ≤
        renormedDist T n (lipNumber D T + ε) x y ∧
        renormedDist T n (lipNumber D T + ε) x y ≤
          (∑ k ∈ Finset.range n, (lipNumber D T + ε) ^ (n - 1 - k) * lubLip D T ^ k) * dist x y) ∧
      (∀ x ∈ D, ∀ y ∈ D,
        renormedDist T n (lipNumber D T + ε) (T x) (T y) ≤
          (lipNumber D T + ε) * renormedDist T n (lipNumber D T + ε) x y) := by
  let r := lipNumber D T + ε
  have hr : 0 < r := add_pos_of_nonneg_of_pos (lipNumber_nonneg D T) hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_lubLip_iterate_rpow hT).eventually_lt_const (lt_add_of_pos_right _ hε))
  let n := max N 1
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hle : lubLip D (T^[n]) ≤ r ^ n := by
    have hlt := hN n (le_max_left N 1)
    have hrpow : (lubLip D (T^[n]) ^ (1 / (n : ℝ))) ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (Real.rpow_nonneg (lubLip_nonneg D _) _) hlt.le n
    rwa [← Real.rpow_natCast (lubLip D (T^[n]) ^ (1 / (n : ℝ))) n,
      ← Real.rpow_mul (lubLip_nonneg D _), one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'),
      Real.rpow_one] at hrpow
  refine ⟨n, hn, fun x hx y hy ↦ renormedDist_stronglyEquivalent hT hn hr.le hx hy,
    fun x hx y hy ↦ renormedDist_apply_le hT hn hle hx hy⟩

/-- Compatible `MetricSpace` structure on `D` equipped with `renormedDist T n r`, sharing the
exact same topology as the subspace metric on `D`. -/
@[implicit_reducible]
noncomputable def renormedMetricSpace {M : Type*} [MetricSpace M] {D : Set M} {T : M → M}
    (hT : IsLipschitzSelfMap D T) {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    MetricSpace D := by
  let d : D → D → ℝ := fun x y ↦ renormedDist T n r x.1 y.1
  have hlow : ∀ x y : D, r ^ (n - 1) * dist x y ≤ d x y := fun x y ↦ by
    simpa only [d, Subtype.dist_eq] using
      (renormedDist_stronglyEquivalent hT hn hr.le x.2 y.2).1
  have hupp : ∀ x y : D, d x y ≤
      (∑ k ∈ Finset.range n, r ^ (n - 1 - k) * lubLip D T ^ k) * dist x y := fun x y ↦ by
    simpa only [d, Subtype.dist_eq] using
      (renormedDist_stronglyEquivalent hT hn hr.le x.2 y.2).2
  have hc₁ : 0 < r ^ (n - 1) := pow_pos hr _
  have hc₂ : 0 < (∑ k ∈ Finset.range n, r ^ (n - 1 - k) * lubLip D T ^ k) + 1 := by
    have hs : 0 ≤ ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * lubLip D T ^ k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hr.le _) (pow_nonneg (lubLip_nonneg D T) _)
    linarith
  refine MetricSpace.ofDistTopology d (fun x ↦ renormedDist_self T n r x.1)
    (fun x y ↦ renormedDist_comm T n r x.1 y.1)
    (fun x y z ↦ renormedDist_triangle T n hr.le x.1 y.1 z.1) (fun s ↦ ?_)
    (fun x y hxy ↦ Subtype.ext (eq_of_renormedDist_eq_zero hn hr hxy))
  rw [Metric.isOpen_iff]
  constructor
  · intro hs x hx
    obtain ⟨δ, hδ, hball⟩ := hs x hx
    refine ⟨r ^ (n - 1) * δ, mul_pos hc₁ hδ, fun y hy ↦ hball ?_⟩
    rw [mem_ball, dist_comm]
    have h1 : r ^ (n - 1) * dist x y < r ^ (n - 1) * δ := (hlow x y).trans_lt hy
    exact lt_of_mul_lt_mul_left h1 hc₁.le
  · intro hs x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    let C := (∑ k ∈ Finset.range n, r ^ (n - 1 - k) * lubLip D T ^ k) + 1
    refine ⟨ε / C, div_pos hε hc₂, fun y hy ↦ hball y (?_ : d x y < ε)⟩
    have hdist : dist y x < ε / C := hy
    rw [dist_comm] at hdist
    calc d x y ≤ (∑ k ∈ Finset.range n, r ^ (n - 1 - k) * lubLip D T ^ k) * dist x y := hupp x y
      _ ≤ C * dist x y := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) dist_nonneg
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hc₂
      _ = ε := mul_div_cancel₀ _ hc₂.ne'

/-- **Contraction mapping theorem under `lipNumber D T < 1`**: if `D` is a nonempty closed
subset of a complete metric space `M`, `T : M → M` is a Lipschitz self-map on `D` with
`lipNumber D T < 1`, then `T` has a unique fixed point `x^* ∈ D`, and `T^[m] x → x^*` for every
`x ∈ D`. -/
theorem existsUnique_fixedPt_of_lipNumber_lt_one {M : Type*} [MetricSpace M] [CompleteSpace M]
    {D : Set M} (hD_ne : D.Nonempty) (hD_closed : IsClosed D) {T : M → M}
    (hT : IsLipschitzSelfMap D T) (hlip : lipNumber D T < 1) :
    ∃! x : M, x ∈ D ∧ T x = x ∧ ∀ x₀ ∈ D, Tendsto (fun m ↦ T^[m] x₀) atTop (𝓝 x) := by
  let ε := (1 - lipNumber D T) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let r := lipNumber D T + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (lipNumber_nonneg D T) hε
  have hr_lt : r < 1 := by dsimp [r, ε]; linarith
  have hlip_lt_r : lipNumber D T < r := by dsimp [r]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_lubLip_iterate_rpow hT).eventually_lt_const hlip_lt_r)
  let n := max N 1
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hr_pow : lubLip D (T^[n]) ≤ r ^ n := by
    have hlt := hN n (le_max_left N 1)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (lubLip_nonneg D _) _) hlt.le n
    rwa [← Real.rpow_natCast (lubLip D (T^[n]) ^ (1 / (n : ℝ))) n,
      ← Real.rpow_mul (lubLip_nonneg D _), one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'),
      Real.rpow_one] at hpow
  let rNN : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hK_lt : rNN ^ n < 1 := by
    change ((rNN ^ n : ℝ≥0) : ℝ) < (1 : ℝ≥0)
    rw [NNReal.coe_pow, NNReal.coe_one]
    exact pow_lt_one₀ hr_pos.le hr_lt hn.ne'
  let fD : D → D := hT.1.restrict T D D
  have hfD_pow_lip : ContractingWith (rNN ^ n) (fD^[n]) := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [NNReal.coe_pow]
    change dist (fD^[n] x) (fD^[n] y) ≤ r ^ n * dist x y
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.iterate_restrict, MapsTo.val_restrict_apply,
      MapsTo.val_restrict_apply]
    exact (dist_le_lubLip_mul_dist (hT.iterate n).2 x.2 y.2).trans
      (mul_le_mul_of_nonneg_right hr_pow dist_nonneg)
  have : Nonempty D := hD_ne.to_subtype
  have : CompleteSpace D := hD_closed.completeSpace_coe
  let xstarD : D := hfD_pow_lip.fixedPoint (fD^[n])
  have hxstar_fix : fD xstarD = xstarD := hfD_pow_lip.isFixedPt_fixedPoint_iterate
  have hxstar_eq : T xstarD.1 = xstarD.1 := congrArg Subtype.val hxstar_fix
  have hconv : ∀ x₀ ∈ D, Tendsto (fun m ↦ T^[m] x₀) atTop (𝓝 xstarD.1) := by
    intro x₀ hx₀
    have hrem : ∀ k : Fin n,
        Tendsto (fun q ↦ T^[q * n + k.1] x₀) atTop (𝓝 xstarD.1) := fun k ↦ by
      let hstart : D := ⟨T^[k.1] x₀, hT.1.iterate k.1 hx₀⟩
      have htend : Tendsto (fun q ↦ (fD^[n])^[q] hstart) atTop (𝓝 xstarD) :=
        hfD_pow_lip.tendsto_iterate_fixedPoint hstart
      have htend_val : Tendsto (fun q ↦ ((fD^[n])^[q] hstart).1) atTop (𝓝 xstarD.1) :=
        continuous_subtype_val.continuousAt.tendsto.comp htend
      refine htend_val.congr' (Eventually.of_forall fun q ↦ ?_)
      rw [← Function.iterate_mul, MapsTo.iterate_restrict, MapsTo.val_restrict_apply]
      dsimp only [hstart]
      rw [← Function.iterate_add_apply, mul_comm n q]
    rw [Metric.tendsto_atTop]
    intro δ hδ
    choose Nq hNq using fun k : Fin n ↦ (Metric.tendsto_atTop.mp (hrem k)) δ hδ
    refine ⟨n * ((Finset.univ : Finset (Fin n)).sup Nq + 1), fun m hm ↦ ?_⟩
    let k : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
    let q := m / n
    have hq_ge : Nq k ≤ q := by
      have hsup : Nq k ≤ (Finset.univ : Finset (Fin n)).sup Nq :=
        Finset.le_sup (Finset.mem_univ k)
      have hdiv : (Finset.univ : Finset (Fin n)).sup Nq + 1 ≤ q := by
        rw [Nat.le_div_iff_mul_le hn]
        rwa [mul_comm]
      omega
    have hm_eq : q * n + k.1 = m := by
      dsimp [q, k]
      rw [mul_comm, Nat.div_add_mod]
    rw [← hm_eq]
    exact hNq k q hq_ge
  refine ⟨xstarD.1, ⟨xstarD.2, hxstar_eq, hconv⟩, fun y ⟨hyD, hyT, _⟩ ↦ ?_⟩
  have hy_const : (fun m ↦ T^[m] y) = fun _ ↦ y := funext fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hyT]
  have ht1 : Tendsto (fun m ↦ T^[m] y) atTop (𝓝 y) := by
    rw [hy_const]; exact tendsto_const_nhds
  exact tendsto_nhds_unique ht1 (hconv y hyD)

end Renorming

end LipNumber

/-! ## 3. Dahlquist Number and Antitonicity on `(0, ∞)` -/

section DahlquistNumber

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Difference-quotient function `h ↦ (1 - L_D(I - h T)) / h` used to define the Dahlquist
number `m_D(T)`. -/
noncomputable def dahlquistQuotient (D : Set E) (T : E → E) (h : ℝ) : ℝ :=
  (1 - lubLip D (fun x ↦ x - h • T x)) / h

/-- Unfolding lemma for `dahlquistQuotient`. -/
lemma dahlquistQuotient_def (D : Set E) (T : E → E) (h : ℝ) :
    dahlquistQuotient D T h = (1 - lubLip D (fun x ↦ x - h • T x)) / h :=
  rfl

/-- Evaluation of `dahlquistQuotient` at `-T`: `(1 - L_D(I + h T)) / h`. -/
@[simp]
theorem dahlquistQuotient_neg (D : Set E) (T : E → E) (h : ℝ) :
    dahlquistQuotient D (-T) h = (1 - lubLip D (fun x ↦ x + h • T x)) / h := by
  simp [dahlquistQuotient_def, sub_neg_eq_add]

/-- The Dahlquist number `m_D(T) = lim_{h → 0^+} (1 - L_D(I - h T)) / h = sup_{h > 0} ...`
of `T : E → E` on `D : Set E`. -/
noncomputable def dahlquistNumber (D : Set E) (T : E → E) : ℝ :=
  sSup (dahlquistQuotient D T '' Ioi 0)

/-- Unfolding lemma for `dahlquistNumber`. -/
lemma dahlquistNumber_def (D : Set E) (T : E → E) :
    dahlquistNumber D T = sSup (dahlquistQuotient D T '' Ioi 0) :=
  rfl

/-- Helper: scaling a Lipschitz map on `D` by `c : ℝ` stays Lipschitz on `D`. -/
private lemma isLipschitzOn_smul {D : Set E} {T : E → E} (hT : IsLipschitzOn D T) (c : ℝ) :
    IsLipschitzOn D (c • T) := by
  rcases hT with ⟨K, hK⟩
  rw [isLipschitzOn_iff_exists_real]
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) K.2, fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul,
    Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using hK.dist_le_mul x hx y hy) (abs_nonneg c)

/-- Helper: `id - c • T` is Lipschitz on `D` whenever `T` is Lipschitz on `D`. -/
private lemma isLipschitzOn_id_sub_smul {D : Set E} {T : E → E} (hT : IsLipschitzOn D T)
    (c : ℝ) : IsLipschitzOn D (fun x ↦ x - c • T x) := by
  rcases hT with ⟨K, hK⟩
  rw [isLipschitzOn_iff_exists_real]
  refine ⟨1 + |c| * K, by positivity, fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖(x - c • T x) - (y - c • T y)‖
      = ‖(x - y) - c • (T x - T y)‖ := by congr 1; module
    _ ≤ ‖x - y‖ + ‖c • (T x - T y)‖ := norm_sub_le _ _
    _ = ‖x - y‖ + |c| * ‖T x - T y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ + |c| * (K * ‖x - y‖) := by
      gcongr; simpa only [dist_eq_norm] using hK.dist_le_mul x hx y hy
    _ = (1 + |c| * K) * ‖x - y‖ := by ring

/-- When `0 < h₁ ≤ h₂` and `T` is Lipschitz on `D`, `dahlquistQuotient D T` is antitone
(nonincreasing) on `(0, ∞)`. -/
theorem antitoneOn_dahlquistQuotient {D : Set E} {T : E → E} (hT : IsLipschitzOn D T) :
    AntitoneOn (dahlquistQuotient D T) (Ioi 0) := by
  intro h₁ hh₁ h₂ hh₂ hle
  have hh₁' : 0 < h₁ := hh₁
  have hh₂' : 0 < h₂ := hh₂
  let θ := h₁ / h₂
  have hθ0 : 0 ≤ θ := div_nonneg hh₁'.le hh₂'.le
  have hθ1 : θ ≤ 1 := (div_le_one hh₂').mpr hle
  have hcomb : (fun x ↦ x - h₁ • T x) =
      (1 - θ) • (id : E → E) + θ • (fun x ↦ x - h₂ • T x) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, sub_smul, one_smul, smul_sub, smul_smul]
    have hθh : θ * h₂ = h₁ := div_mul_cancel₀ h₁ hh₂'.ne'
    change x - h₁ • T x = (id x - θ • id x) + (θ • x - (θ * h₂) • T x)
    rw [id, hθh]
    module
  have hid_lip : IsLipschitzOn D (id : E → E) := ⟨1, LipschitzWith.id.lipschitzOnWith⟩
  have h1 : IsLipschitzOn D ((1 - θ) • (id : E → E)) := isLipschitzOn_smul hid_lip (1 - θ)
  have h2 : IsLipschitzOn D (θ • (fun x : E ↦ x - h₂ • T x)) :=
    isLipschitzOn_smul (isLipschitzOn_id_sub_smul hT h₂) θ
  have hbound : lubLip D (fun x ↦ x - h₁ • T x) ≤
      (1 - θ) * 1 + θ * lubLip D (fun x ↦ x - h₂ • T x) := by
    rw [hcomb]
    calc lubLip D ((1 - θ) • (id : E → E) + θ • (fun x ↦ x - h₂ • T x))
        ≤ lubLip D ((1 - θ) • (id : E → E)) + lubLip D (θ • (fun x ↦ x - h₂ • T x)) :=
          lubLip_add_le h1 h2
      _ = |1 - θ| * lubLip D id + |θ| * lubLip D (fun x ↦ x - h₂ • T x) := by
          rw [lubLip_smul, lubLip_smul]
      _ ≤ (1 - θ) * 1 + θ * lubLip D (fun x ↦ x - h₂ • T x) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
          gcongr
          exact lubLip_id_le_one D
  dsimp only [dahlquistQuotient]
  have hsub : θ * (1 - lubLip D (fun x ↦ x - h₂ • T x)) ≤
      1 - lubLip D (fun x ↦ x - h₁ • T x) := by linarith
  calc (1 - lubLip D (fun x ↦ x - h₂ • T x)) / h₂
      = (θ * (1 - lubLip D (fun x ↦ x - h₂ • T x))) / h₁ := by
        dsimp [θ]
        field_simp [hh₁'.ne', hh₂'.ne']
    _ ≤ (1 - lubLip D (fun x ↦ x - h₁ • T x)) / h₁ :=
        div_le_div_of_nonneg_right hsub hh₁'.le

/-- Lower bound `-(lubLip D T) ≤ dahlquistQuotient D T h` for all `h > 0`. -/
theorem neg_lubLip_le_dahlquistQuotient {D : Set E} {T : E → E} (hT : IsLipschitzOn D T)
    {h : ℝ} (hh : 0 < h) :
    -lubLip D T ≤ dahlquistQuotient D T h := by
  have hid_lip : IsLipschitzOn D (id : E → E) := ⟨1, LipschitzWith.id.lipschitzOnWith⟩
  have h_lip_smul : IsLipschitzOn D (h • T) := isLipschitzOn_smul hT h
  have htri : lubLip D (fun x ↦ x - h • T x) ≤ lubLip D id + lubLip D (h • T) :=
    lubLip_sub_le hid_lip h_lip_smul
  have hle1 := lubLip_id_le_one D
  rw [lubLip_smul, abs_of_pos hh] at htri
  dsimp [dahlquistQuotient]
  exact (le_div_iff₀ hh).mpr (by linarith)

end DahlquistNumber

section DahlquistNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Upper bound `dahlquistQuotient D T h ≤ lubLip D T` for all `h > 0` when `D` is nontrivial
in a normed space. -/
theorem dahlquistQuotient_le_lubLip {D : Set E} (hD : D.Nontrivial) {T : E → E}
    (hT : IsLipschitzOn D T) {h : ℝ} (hh : 0 < h) :
    dahlquistQuotient D T h ≤ lubLip D T := by
  have h_lip_smul : IsLipschitzOn D (h • T) := isLipschitzOn_smul hT h
  have h_lip_sub : IsLipschitzOn D (fun x ↦ x - h • T x) := isLipschitzOn_id_sub_smul hT h
  have hid_eq : (id : E → E) = (fun x ↦ x - h • T x) + (h • T) := by
    ext x; simp
  have hid1 : 1 = lubLip D id := (lubLip_id hD).symm
  have htri : lubLip D id ≤ lubLip D (fun x ↦ x - h • T x) + lubLip D (h • T) := by
    nth_rw 1 [hid_eq]
    exact lubLip_add_le h_lip_sub h_lip_smul
  rw [lubLip_smul, abs_of_pos hh, ← hid1] at htri
  dsimp [dahlquistQuotient]
  exact (div_le_iff₀ hh).mpr (by linarith)

/-- Pointwise inequality `dahlquistQuotient D T h ≤ dahlquistNumber D T` for `h > 0`. -/
theorem dahlquistQuotient_le_dahlquistNumber {D : Set E} (hD : D.Nontrivial) {T : E → E}
    (hT : IsLipschitzOn D T) {h : ℝ} (hh : 0 < h) :
    dahlquistQuotient D T h ≤ dahlquistNumber D T :=
  le_csSup ⟨lubLip D T, by rintro _ ⟨t, ht, rfl⟩; exact dahlquistQuotient_le_lubLip hD hT ht⟩
    ⟨h, hh, rfl⟩

/-- **Existence of the Dahlquist number limit**: when `D` is nontrivial in a normed space `E` and
`T` is Lipschitz on `D`, the quotient `(1 - L_D(I - h T)) / h` converges from the right at `0` to
`dahlquistNumber D T`, and satisfies `|m_D(T)| ≤ L_D(T)`. -/
theorem tendsto_dahlquist_quotient {D : Set E} (hD : D.Nontrivial) {T : E → E}
    (hT : IsLipschitzOn D T) :
    Tendsto (dahlquistQuotient D T) (𝓝[>] 0) (𝓝 (dahlquistNumber D T)) ∧
      |dahlquistNumber D T| ≤ lubLip D T := by
  have hbdd : BddAbove (dahlquistQuotient D T '' Ioi 0) :=
    ⟨lubLip D T, by rintro _ ⟨h, hh, rfl⟩; exact dahlquistQuotient_le_lubLip hD hT hh⟩
  have htend : Tendsto (dahlquistQuotient D T) (𝓝[>] 0) (𝓝 (dahlquistNumber D T)) :=
    (antitoneOn_dahlquistQuotient hT).tendsto_nhdsGT hbdd
  have hupp : dahlquistNumber D T ≤ lubLip D T := by
    refine csSup_le ⟨dahlquistQuotient D T 1, ⟨1, mem_Ioi.mpr zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨h, hh, rfl⟩
    exact dahlquistQuotient_le_lubLip hD hT hh
  have hlow : -lubLip D T ≤ dahlquistNumber D T :=
    (neg_lubLip_le_dahlquistQuotient hT zero_lt_one).trans
      (le_csSup hbdd ⟨1, mem_Ioi.mpr zero_lt_one, rfl⟩)
  exact ⟨htend, abs_le.mpr ⟨hlow, hupp⟩⟩

/-- Positive homogeneity of `dahlquistNumber`: `m_D(c • T) = c * m_D(T)` for `c ≥ 0` when `D` is
nontrivial and `T` is Lipschitz on `D`. -/
theorem dahlquistNumber_smul_nonneg {D : Set E} (hD : D.Nontrivial) {T : E → E}
    (hT : IsLipschitzOn D T) {c : ℝ} (hc : 0 ≤ c) :
    dahlquistNumber D (c • T) = c * dahlquistNumber D T := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, zero_mul]
    have hq0 : ∀ h ∈ Ioi (0 : ℝ), dahlquistQuotient D (0 : E → E) h = 0 := fun h _ ↦ by
      simp only [dahlquistQuotient_def, Pi.zero_apply, smul_zero, sub_zero]
      change (1 - lubLip D id) / h = 0
      rw [lubLip_id hD, sub_self, zero_div]
    have himg : dahlquistQuotient D (0 : E → E) '' Ioi 0 = {0} := by
      ext y; simp only [mem_image, mem_Ioi, mem_singleton_iff]
      exact ⟨by rintro ⟨h, hh, rfl⟩; exact hq0 h hh,
        fun hy ↦ ⟨1, zero_lt_one, by rw [hy, hq0 1 zero_lt_one]⟩⟩
    rw [dahlquistNumber_def, himg, csSup_singleton]
  · have hlim1 := (tendsto_dahlquist_quotient hD (isLipschitzOn_smul hT c)).1
    have hscale : Tendsto (fun h : ℝ ↦ c * h) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, eventually_nhdsWithin_of_forall fun h hh ↦ mul_pos hc_pos hh⟩
      simpa only [mul_zero] using
        ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun h : ℝ ↦ c * dahlquistQuotient D T (c * h)) (𝓝[>] 0)
        (𝓝 (c * dahlquistNumber D T)) :=
      ((tendsto_dahlquist_quotient hD hT).1.comp hscale).const_mul c
    have heq : (dahlquistQuotient D (c • T)) =ᶠ[𝓝[>] 0]
        fun h : ℝ ↦ c * dahlquistQuotient D T (c * h) := by
      refine eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_
      dsimp only [dahlquistQuotient]
      have hfn : (fun x : E ↦ x - h • (c • T) x) = fun x : E ↦ x - (c * h) • T x := by
        ext x; simp [smul_smul, mul_comm]
      rw [hfn]
      field_simp [hh.ne', hc_pos.ne']
    exact tendsto_nhds_unique hlim1 (hlim2.congr' heq.symm)

end DahlquistNormed

end Papers.arxiv_2604_24037
