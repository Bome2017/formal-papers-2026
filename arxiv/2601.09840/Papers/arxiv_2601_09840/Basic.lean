module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Trí Minh Lê,
   "A note on absolutely minimal extensions in finite metric spaces", arXiv:2601.09840,
   https://arxiv.org/abs/2601.09840. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzExtension.Pasting

/-!
# Minimal Lipschitz Extensions, McShane–Whitney Formulas, and Relative AMLEs

This module develops the foundational definitions and general metric-space theory for
Alberto Domínguez Corella and Trí Minh Lê, *"A note on absolutely minimal extensions in finite
metric spaces"* (`CL_2026_Discrete_AMLE.tex`, arXiv:2601.09840v1):

1. Difference-quotient representation of optimal Lipschitz constants on metric spaces, automatic
   Lipschitz continuity on subsingleton and finite metric spaces, and exact two-point Lipschitz
   seminorm evaluations.
2. Minimal Lipschitz extensions (`IsMinimalLipschitzExt`) of real-valued functions from subsets of
   pseudometric spaces, existence via seminorm-preserving extension, and equivalence with
   `Metric.IsOptimalExtensionOn`.
3. Explicit McShane (`mcShaneExt`) and Whitney (`whitneyExt`) minimal Lipschitz extensions, their
   extremal pointwise comparison bounds over all minimal Lipschitz extensions, and preservation of
   minimal Lipschitz extensions under convex combinations.
4. Juutinen's set-family-relative absolutely minimal Lipschitz extensions (`IsRelativeAMLE`),
   monotonicity in the test family (linking `Set.univ` and `𝒫 Aᶜ`), existence on subsingleton
   prescribed domains, and the equivalence with open-set frontier AMLEs (`Metric.IsAMLEOn`) in real
   Hilbert spaces.

## Main declarations

* `lipschitzSeminorm_eq_sSup_quotient`, `lipschitzSeminorm_subsingleton`,
  `isLipschitz_of_subsingleton`, `isLipschitz_of_finite`, `lipschitzSeminorm_pair`,
  `lipschitzSeminorm_pair_domRestrict`: difference-quotient formula, automatic Lipschitz regularity
  on finite metric spaces, and two-point evaluations.
* `IsMinimalLipschitzExt`, `isMinimalLipschitzExt_iff_dist_le`, `exists_isMinimalLipschitzExt`,
  `isMinimalLipschitzExt_domRestrict_iff_isOptimalExtensionOn`: minimal Lipschitz extensions and
  their characterizations.
* `mcShaneExt`, `whitneyExt`, `isMinimalLipschitzExt_mcShaneExt`,
  `isMinimalLipschitzExt_whitneyExt`, `IsMinimalLipschitzExt.mcShaneExt_le`,
  `IsMinimalLipschitzExt.le_whitneyExt`, `mcShaneExt_le_whitneyExt`, `mcShaneWhitneyConvexComb`,
  `isMinimalLipschitzExt_mcShaneWhitneyConvexComb`,
  `isMinimalLipschitzExt_mcShaneWhitneyConvexComb_of_mem_Ioo`: McShane–Whitney extensions,
  pointwise extremal bounds, and convex combinations.
* `IsRelativeAMLE`, `IsRelativeAMLE.mono`, `IsRelativeAMLE.of_univ`,
  `exists_isRelativeAMLE_univ_of_subsingleton`, `isAMLEOn_iff_isRelativeAMLE_open`: relative AMLEs,
  family monotonicity, subsingleton existence, and the Hilbert-space open-set bridge.

## Source correspondence

* Section 1, optimal Lipschitz constant and minimal Lipschitz extensions:
  `lipschitzSeminorm_eq_sSup_quotient`, `IsMinimalLipschitzExt`,
  `isMinimalLipschitzExt_iff_dist_le`, `exists_isMinimalLipschitzExt`.
* `\eqref{mM}` and Section 2 convex combinations of McShane–Whitney extensions:
  `mcShaneExt`, `whitneyExt`, `isMinimalLipschitzExt_mcShaneExt`,
  `isMinimalLipschitzExt_whitneyExt`, `IsMinimalLipschitzExt.mcShaneExt_le`,
  `IsMinimalLipschitzExt.le_whitneyExt`, `mcShaneWhitneyConvexComb`,
  `isMinimalLipschitzExt_mcShaneWhitneyConvexComb`,
  `isMinimalLipschitzExt_mcShaneWhitneyConvexComb_of_mem_Ioo`.
* : `IsRelativeAMLE`, `IsRelativeAMLE.mono`, `IsRelativeAMLE.of_univ`,
  `exists_isRelativeAMLE_univ_of_subsingleton`, `isAMLEOn_iff_isRelativeAMLE_open`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_09840

open Set Metric InnerProductSpace
open scoped NNReal

section FiniteAndQuotientCalculus

/-- Any map from a subsingleton pseudometric space into a pseudometric space has Lipschitz
seminorm `0`. -/
@[simp]
theorem lipschitzSeminorm_subsingleton {M Y : Type*} [PseudoMetricSpace M] [PseudoMetricSpace Y]
    [Subsingleton M] (f : M → Y) : lipschitzSeminorm f = 0 :=
  le_antisymm
    (lipschitzSeminorm_le_of_forall le_rfl fun x y ↦ by rw [Subsingleton.elim x y]; simp)
    (lipschitzSeminorm_nonneg f)

/-- Every map from a subsingleton pseudometric space into a pseudometric space is Lipschitz. -/
theorem isLipschitz_of_subsingleton {M Y : Type*} [PseudoMetricSpace M] [PseudoMetricSpace Y]
    [Subsingleton M] (f : M → Y) : IsLipschitz f :=
  isLipschitz_iff_exists_real.mpr ⟨0, le_rfl, fun x y ↦ by rw [Subsingleton.elim x y]; simp⟩

/-- Difference-quotient representation of the optimal Lipschitz constant: on a metric space `M`,
the Lipschitz seminorm of a real-valued Lipschitz map `f : M → ℝ` equals the supremum of
`|f x - f y| / dist x y` over all distinct pairs `x ≠ y` in `M`. -/
theorem lipschitzSeminorm_eq_sSup_quotient {M : Type*} [MetricSpace M] {f : M → ℝ}
    (hf : IsLipschitz f) :
    lipschitzSeminorm f = sSup {r : ℝ | ∃ x y : M, x ≠ y ∧ r = |f x - f y| / dist x y} := by
  let S : Set ℝ := {r : ℝ | ∃ x y : M, x ≠ y ∧ r = |f x - f y| / dist x y}
  change lipschitzSeminorm f = sSup S
  by_cases hsub : Subsingleton M
  · have hS : S = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨x, y, hne, _⟩ ↦ hne (Subsingleton.elim x y)
    rw [lipschitzSeminorm_subsingleton f, hS, Real.sSup_empty]
  · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, y₀, hne₀⟩ := exists_pair_ne M
    have hSbdd : ∀ r ∈ S, r ≤ lipschitzSeminorm f := by
      rintro _ ⟨x, y, hne, rfl⟩
      rw [← Real.dist_eq]
      exact (div_le_iff₀ (dist_pos.mpr hne)).mpr (dist_le_lipschitzSeminorm_mul_dist hf x y)
    have hS0 : 0 ≤ sSup S := Real.sSup_nonneg fun r ⟨_, _, _, hr⟩ ↦ by rw [hr]; positivity
    refine le_antisymm ((lipschitzSeminorm_le_iff hf hS0).mpr fun x y ↦ ?_)
      (csSup_le ⟨|f x₀ - f y₀| / dist x₀ y₀, x₀, y₀, hne₀, rfl⟩ hSbdd)
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Real.dist_eq]
      exact (div_le_iff₀ (dist_pos.mpr hxy)).mp
        (le_csSup ⟨lipschitzSeminorm f, hSbdd⟩ ⟨x, y, hxy, rfl⟩)

/-- Every map from a finite metric space into a pseudometric space is Lipschitz. -/
theorem isLipschitz_of_finite {M Y : Type*} [MetricSpace M] [Finite M] [PseudoMetricSpace Y]
    (f : M → Y) : IsLipschitz f := by
  obtain ⟨B, hB⟩ :=
    (Set.finite_range fun p : M × M ↦ dist (f p.1) (f p.2) / dist p.1 p.2).bddAbove
  refine isLipschitz_iff_exists_real.mpr ⟨max 0 B, le_max_left 0 B, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · have hle : dist (f x) (f y) / dist x y ≤ max 0 B :=
      (hB ⟨(x, y), rfl⟩).trans (le_max_right 0 B)
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mp hle

/-- On a two-element subset `A` of a metric space `X` exhausted by `a ≠ b`, the Lipschitz seminorm
of any `f : A → ℝ` equals `|f a - f b| / dist (a : X) (b : X)`. -/
theorem lipschitzSeminorm_pair {X : Type*} [MetricSpace X] {A : Set X} {a b : A}
    (hab : a ≠ b) (hA : ∀ z : A, z = a ∨ z = b) (f : A → ℝ) :
    lipschitzSeminorm f = |f a - f b| / dist (a : X) (b : X) := by
  have hpos : 0 < dist a b := dist_pos.mpr hab
  have hposX : 0 < dist (a : X) (b : X) := by simpa only [Subtype.dist_eq] using hpos
  let L : ℝ := |f a - f b| / dist (a : X) (b : X)
  have hL0 : 0 ≤ L := div_nonneg (abs_nonneg _) dist_nonneg
  have hbound : ∀ x y : A, dist (f x) (f y) ≤ L * dist x y := by
    intro x y
    rcases hA x with hx | hx <;> rcases hA y with hy | hy <;> rw [hx, hy]
    · simp
    · rw [Real.dist_eq, Subtype.dist_eq, div_mul_cancel₀ _ hposX.ne']
    · rw [dist_comm (f b) (f a), Real.dist_eq, dist_comm b a, Subtype.dist_eq,
        div_mul_cancel₀ _ hposX.ne']
    · simp
  have hf : IsLipschitz f := isLipschitz_iff_exists_real.mpr ⟨L, hL0, hbound⟩
  refine le_antisymm (lipschitzSeminorm_le_of_forall hL0 hbound) ?_
  refine le_lipschitzSeminorm_of_mul_dist_le hf hpos ?_
  rw [Real.dist_eq, Subtype.dist_eq, div_mul_cancel₀ _ hposX.ne']

/-- For distinct points `a ≠ b` in a metric space `X` and any `h : X → ℝ`, the Lipschitz seminorm
of `h` restricted to `{a, b}` equals `|h a - h b| / dist a b`. -/
theorem lipschitzSeminorm_pair_domRestrict {X : Type*} [MetricSpace X] {a b : X}
    (hab : a ≠ b) (h : X → ℝ) :
    lipschitzSeminorm (({a, b} : Set X).domRestrict h) = |h a - h b| / dist a b := by
  let a' : ({a, b} : Set X) := ⟨a, by simp⟩
  let b' : ({a, b} : Set X) := ⟨b, by simp⟩
  have hab' : a' ≠ b' := fun heq ↦ hab (congrArg Subtype.val heq)
  have hpair : ∀ z : ({a, b} : Set X), z = a' ∨ z = b' := by
    rintro ⟨z, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact lipschitzSeminorm_pair hab' hpair (({a, b} : Set X).domRestrict h)

end FiniteAndQuotientCalculus

section MinimalLipschitzExtensions

variable {X : Type*} [PseudoMetricSpace X] {A : Set X}

/-- A function `g : X → ℝ` is a *minimal Lipschitz extension* of `f : A → ℝ` if `g` restricts to
`f` on `A`, `g` is globally Lipschitz on `X`, and `g` preserves the optimal Lipschitz constant
`Metric.lipschitzSeminorm g = Metric.lipschitzSeminorm f`. -/
def IsMinimalLipschitzExt (f : A → ℝ) (g : X → ℝ) : Prop :=
  A.domRestrict g = f ∧ IsLipschitz g ∧ lipschitzSeminorm g = lipschitzSeminorm f

lemma isMinimalLipschitzExt_def (f : A → ℝ) (g : X → ℝ) :
    IsMinimalLipschitzExt f g =
      (A.domRestrict g = f ∧ IsLipschitz g ∧ lipschitzSeminorm g = lipschitzSeminorm f) :=
  rfl

@[simp, grind =]
lemma isMinimalLipschitzExt_iff {f : A → ℝ} {g : X → ℝ} :
    IsMinimalLipschitzExt f g ↔
      A.domRestrict g = f ∧ IsLipschitz g ∧ lipschitzSeminorm g = lipschitzSeminorm f :=
  Iff.rfl

/-- Restricting a minimal Lipschitz extension `g` of `f` to `A` recovers `f`. -/
theorem IsMinimalLipschitzExt.domRestrict_eq {f : A → ℝ} {g : X → ℝ}
    (hg : IsMinimalLipschitzExt f g) : A.domRestrict g = f :=
  hg.1

/-- Pointwise evaluation of a minimal Lipschitz extension on `A` via subtype coercion. -/
theorem IsMinimalLipschitzExt.apply_coe {f : A → ℝ} {g : X → ℝ}
    (hg : IsMinimalLipschitzExt f g) (x : A) : g x = f x :=
  congrFun hg.1 x

/-- Pointwise evaluation of a minimal Lipschitz extension at `x ∈ A`. -/
theorem IsMinimalLipschitzExt.apply_mem {f : A → ℝ} {g : X → ℝ}
    (hg : IsMinimalLipschitzExt f g) {x : X} (hx : x ∈ A) : g x = f ⟨x, hx⟩ :=
  hg.apply_coe ⟨x, hx⟩

/-- Every minimal Lipschitz extension is globally Lipschitz. -/
theorem IsMinimalLipschitzExt.isLipschitz {f : A → ℝ} {g : X → ℝ}
    (hg : IsMinimalLipschitzExt f g) : IsLipschitz g :=
  hg.2.1

/-- Any function admitting a minimal Lipschitz extension is itself Lipschitz on its domain. -/
theorem IsMinimalLipschitzExt.isLipschitz_dom {f : A → ℝ} {g : X → ℝ}
    (hg : IsMinimalLipschitzExt f g) : IsLipschitz f :=
  hg.1 ▸ hg.2.1.restrict A

/-- A minimal Lipschitz extension has the same optimal Lipschitz seminorm as the prescribed
function. -/
theorem IsMinimalLipschitzExt.lipschitzSeminorm_eq {f : A → ℝ} {g : X → ℝ}
    (hg : IsMinimalLipschitzExt f g) : lipschitzSeminorm g = lipschitzSeminorm f :=
  hg.2.2

/-- Negating both the prescribed function and its extension preserves
`IsMinimalLipschitzExt`. -/
theorem IsMinimalLipschitzExt.neg {f : A → ℝ} {g : X → ℝ}
    (hg : IsMinimalLipschitzExt f g) : IsMinimalLipschitzExt (-f) (-g) := by
  refine ⟨?_, hg.isLipschitz.neg, ?_⟩
  · ext x
    exact congrArg Neg.neg (hg.apply_coe x)
  · rw [lipschitzSeminorm_neg, lipschitzSeminorm_neg, hg.lipschitzSeminorm_eq]

/-- Convex combinations of minimal Lipschitz extensions of `f` remain minimal Lipschitz extensions
of `f`. -/
theorem IsMinimalLipschitzExt.convex_comb {f : A → ℝ} {g₁ g₂ : X → ℝ}
    (hg₁ : IsMinimalLipschitzExt f g₁) (hg₂ : IsMinimalLipschitzExt f g₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsMinimalLipschitzExt f (fun x ↦ t * g₁ x + (1 - t) * g₂ x) := by
  have hfun : (fun x ↦ t * g₁ x + (1 - t) * g₂ x) = t • g₁ + (1 - t) • g₂ := rfl
  have hmem := convex_lipschitzSeminorm_le (X := X) (E := ℝ) (lipschitzSeminorm f)
    ⟨hg₁.isLipschitz, hg₁.lipschitzSeminorm_eq.le⟩
    ⟨hg₂.isLipschitz, hg₂.lipschitzSeminorm_eq.le⟩
    ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  have hdom : A.domRestrict (fun x ↦ t * g₁ x + (1 - t) * g₂ x) = f := by
    ext x
    change t * g₁ x + (1 - t) * g₂ x = f x
    rw [hg₁.apply_coe x, hg₂.apply_coe x]
    ring
  rw [← hfun] at hmem
  refine ⟨hdom, hmem.1, le_antisymm hmem.2 ?_⟩
  rw [← hdom]
  exact lipschitzSeminorm_restrict_le hmem.1 A

/-- Metric-inequality characterization of minimal Lipschitz extensions: `g` is a minimal Lipschitz
extension of `f` if and only if `A.domRestrict g = f` and
`|g x - g y| ≤ lipschitzSeminorm f * dist x y` for all `x, y : X`. -/
theorem isMinimalLipschitzExt_iff_dist_le {f : A → ℝ} {g : X → ℝ} :
    IsMinimalLipschitzExt f g ↔
      A.domRestrict g = f ∧ ∀ x y : X, |g x - g y| ≤ lipschitzSeminorm f * dist x y := by
  constructor
  · intro hg
    refine ⟨hg.domRestrict_eq, fun x y ↦ ?_⟩
    rw [← Real.dist_eq, ← hg.lipschitzSeminorm_eq]
    exact dist_le_lipschitzSeminorm_mul_dist hg.isLipschitz x y
  · rintro ⟨hdom, hdist⟩
    have hdist' : ∀ x y : X, dist (g x) (g y) ≤ lipschitzSeminorm f * dist x y := by
      intro x y
      rw [Real.dist_eq]
      exact hdist x y
    have hg_lip : IsLipschitz g :=
      isLipschitz_iff_exists_real.mpr ⟨lipschitzSeminorm f, lipschitzSeminorm_nonneg f, hdist'⟩
    refine ⟨hdom, hg_lip, le_antisymm
      (lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg f) hdist') ?_⟩
    rw [← hdom]
    exact lipschitzSeminorm_restrict_le hg_lip A

/-- Every real-valued Lipschitz function on a subset `A ⊆ X` admits a minimal Lipschitz extension
to `X`. -/
theorem exists_isMinimalLipschitzExt {f : A → ℝ} (hf : IsLipschitz f) :
    ∃ g : X → ℝ, IsMinimalLipschitzExt f g := by
  obtain ⟨g, hg_lip, hg_semi, hg_eq⟩ := hf.exists_extension_lipschitzSeminorm_eq
  exact ⟨g, funext hg_eq, hg_lip, hg_semi⟩

/-- Equivalence between `IsMinimalLipschitzExt` for a restricted function `A.domRestrict u`
and `Metric.IsOptimalExtensionOn u A`. -/
theorem isMinimalLipschitzExt_domRestrict_iff_isOptimalExtensionOn {u g : X → ℝ} :
    IsMinimalLipschitzExt (A.domRestrict u) g ↔ IsOptimalExtensionOn u A g := by
  rw [isMinimalLipschitzExt_iff, isOptimalExtensionOn_iff]
  refine and_congr_left' ⟨fun h x hx ↦ congrFun h ⟨x, hx⟩, fun h ↦ ?_⟩
  ext x
  exact h x.2

end MinimalLipschitzExtensions

section McShaneWhitneyExtensions

variable {X : Type*} [PseudoMetricSpace X] {A : Set X}

/-- The *McShane extension* (lower minimal Lipschitz extension) of `f : A → ℝ` to `X`, defined at
`x : X` as the supremum of `f y - lipschitzSeminorm f * dist (y : X) x` over `y : A`. -/
noncomputable def mcShaneExt (f : A → ℝ) (x : X) : ℝ :=
  sSup (Set.range fun y : A ↦ f y - lipschitzSeminorm f * dist (y : X) x)

lemma mcShaneExt_def (f : A → ℝ) :
    mcShaneExt f =
      fun x ↦ sSup (Set.range fun y : A ↦ f y - lipschitzSeminorm f * dist (y : X) x) :=
  rfl

@[simp, grind =]
lemma mcShaneExt_apply (f : A → ℝ) (x : X) :
    mcShaneExt f x = sSup (Set.range fun y : A ↦ f y - lipschitzSeminorm f * dist (y : X) x) :=
  rfl

/-- The *Whitney extension* (upper minimal Lipschitz extension) of `f : A → ℝ` to `X`, defined at
`x : X` as the infimum of `f y + lipschitzSeminorm f * dist (y : X) x` over `y : A`. -/
noncomputable def whitneyExt (f : A → ℝ) (x : X) : ℝ :=
  sInf (Set.range fun y : A ↦ f y + lipschitzSeminorm f * dist (y : X) x)

lemma whitneyExt_def (f : A → ℝ) :
    whitneyExt f =
      fun x ↦ sInf (Set.range fun y : A ↦ f y + lipschitzSeminorm f * dist (y : X) x) :=
  rfl

@[simp, grind =]
lemma whitneyExt_apply (f : A → ℝ) (x : X) :
    whitneyExt f x = sInf (Set.range fun y : A ↦ f y + lipschitzSeminorm f * dist (y : X) x) :=
  rfl

/-- Sign-duality identity relating the Whitney extension of `f` to the negated McShane extension of
`-f`. -/
theorem whitneyExt_eq_neg_mcShaneExt_neg (f : A → ℝ) (x : X) :
    whitneyExt f x = -mcShaneExt (-f) x := by
  rw [whitneyExt_apply, mcShaneExt_apply, Real.sInf_def, lipschitzSeminorm_neg]
  congr 2
  ext r
  simp only [mem_neg, mem_range, Pi.neg_apply]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, by linarith⟩, fun ⟨y, hy⟩ ↦ ⟨y, by linarith⟩⟩

/-- For any Lipschitz function `f : A → ℝ` and `x : X`, the defining range of `mcShaneExt`
at `x` is bounded above. -/
theorem bddAbove_mcShaneExt_range {f : A → ℝ} (hf : IsLipschitz f) (x : X) :
    BddAbove (Set.range fun y : A ↦ f y - lipschitzSeminorm f * dist (y : X) x) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · rw [Set.range_eq_empty]
    exact bddAbove_empty
  · refine ⟨f ⟨a₀, ha₀⟩ + lipschitzSeminorm f * dist a₀ x, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hfy : f y - f ⟨a₀, ha₀⟩ ≤ lipschitzSeminorm f * dist y ⟨a₀, ha₀⟩ :=
      (le_abs_self _).trans ((Real.dist_eq _ _).symm ▸
        dist_le_lipschitzSeminorm_mul_dist hf y ⟨a₀, ha₀⟩)
    have htri : dist (y : X) a₀ ≤ dist (y : X) x + dist a₀ x := by
      rw [dist_comm a₀ x]
      exact dist_triangle (y : X) x a₀
    have hmul : lipschitzSeminorm f * dist (y : X) a₀ ≤
        lipschitzSeminorm f * (dist (y : X) x + dist a₀ x) :=
      mul_le_mul_of_nonneg_left htri (lipschitzSeminorm_nonneg f)
    rw [Subtype.dist_eq] at hfy
    linarith

/-- For any Lipschitz function `f : A → ℝ` and `x : X`, the defining range of `whitneyExt`
at `x` is bounded below. -/
theorem bddBelow_whitneyExt_range {f : A → ℝ} (hf : IsLipschitz f) (x : X) :
    BddBelow (Set.range fun y : A ↦ f y + lipschitzSeminorm f * dist (y : X) x) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · rw [Set.range_eq_empty]
    exact bddBelow_empty
  · refine ⟨f ⟨a₀, ha₀⟩ - lipschitzSeminorm f * dist a₀ x, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hfy : f ⟨a₀, ha₀⟩ - f y ≤ lipschitzSeminorm f * dist ⟨a₀, ha₀⟩ y :=
      (le_abs_self _).trans ((Real.dist_eq _ _).symm ▸
        dist_le_lipschitzSeminorm_mul_dist hf ⟨a₀, ha₀⟩ y)
    have htri : dist a₀ (y : X) ≤ dist a₀ x + dist (y : X) x := by
      rw [dist_comm (y : X) x]
      exact dist_triangle a₀ x (y : X)
    have hmul : lipschitzSeminorm f * dist a₀ (y : X) ≤
        lipschitzSeminorm f * (dist a₀ x + dist (y : X) x) :=
      mul_le_mul_of_nonneg_left htri (lipschitzSeminorm_nonneg f)
    rw [Subtype.dist_eq] at hfy
    linarith

/-- On `A`, the McShane extension of a Lipschitz function `f : A → ℝ` agrees with `f`. -/
theorem mcShaneExt_apply_coe {f : A → ℝ} (hf : IsLipschitz f) (y : A) :
    mcShaneExt f y = f y := by
  rw [mcShaneExt_apply]
  refine le_antisymm (csSup_le ⟨_, y, rfl⟩ ?_) ?_
  · rintro _ ⟨z, rfl⟩
    have hfz : f z - f y ≤ lipschitzSeminorm f * dist z y :=
      (le_abs_self _).trans ((Real.dist_eq _ _).symm ▸ dist_le_lipschitzSeminorm_mul_dist hf z y)
    rw [Subtype.dist_eq] at hfz
    linarith
  · exact (le_csSup (bddAbove_mcShaneExt_range hf y) ⟨y, rfl⟩).trans' (by simp)

/-- Pointwise evaluation of `mcShaneExt` at `x ∈ A`. -/
theorem mcShaneExt_apply_mem {f : A → ℝ} (hf : IsLipschitz f) {x : X} (hx : x ∈ A) :
    mcShaneExt f x = f ⟨x, hx⟩ :=
  mcShaneExt_apply_coe hf ⟨x, hx⟩

/-- On `A`, the Whitney extension of a Lipschitz function `f : A → ℝ` agrees with `f`. -/
theorem whitneyExt_apply_coe {f : A → ℝ} (hf : IsLipschitz f) (y : A) :
    whitneyExt f y = f y := by
  rw [whitneyExt_eq_neg_mcShaneExt_neg, mcShaneExt_apply_coe hf.neg y, Pi.neg_apply, neg_neg]

/-- Pointwise evaluation of `whitneyExt` at `x ∈ A`. -/
theorem whitneyExt_apply_mem {f : A → ℝ} (hf : IsLipschitz f) {x : X} (hx : x ∈ A) :
    whitneyExt f x = f ⟨x, hx⟩ :=
  whitneyExt_apply_coe hf ⟨x, hx⟩

/-- For any nonempty `A ⊆ X` and Lipschitz `f : A → ℝ`, the McShane extension `mcShaneExt f`
is a minimal Lipschitz extension of `f`. -/
theorem isMinimalLipschitzExt_mcShaneExt (hA : A.Nonempty) {f : A → ℝ} (hf : IsLipschitz f) :
    IsMinimalLipschitzExt f (mcShaneExt f) := by
  rw [isMinimalLipschitzExt_iff_dist_le]
  refine ⟨funext (mcShaneExt_apply_coe hf), ?_⟩
  have hstep : ∀ x z : X, mcShaneExt f x - mcShaneExt f z ≤ lipschitzSeminorm f * dist x z := by
    intro x z
    obtain ⟨a₀, ha₀⟩ := hA
    suffices h : mcShaneExt f x ≤ mcShaneExt f z + lipschitzSeminorm f * dist x z by linarith
    rw [mcShaneExt_apply]
    refine csSup_le ⟨_, ⟨a₀, ha₀⟩, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    have hle_z : f y - lipschitzSeminorm f * dist (y : X) z ≤ mcShaneExt f z := by
      rw [mcShaneExt_apply]
      exact le_csSup (bddAbove_mcShaneExt_range hf z) ⟨y, rfl⟩
    have htri : dist (y : X) z ≤ dist (y : X) x + dist x z := dist_triangle (y : X) x z
    have hmul : lipschitzSeminorm f * dist (y : X) z ≤
        lipschitzSeminorm f * (dist (y : X) x + dist x z) :=
      mul_le_mul_of_nonneg_left htri (lipschitzSeminorm_nonneg f)
    linarith
  intro x z
  rw [abs_le]
  exact ⟨by rw [dist_comm]; linarith [hstep z x], hstep x z⟩

/-- For any nonempty `A ⊆ X` and Lipschitz `f : A → ℝ`, the Whitney extension `whitneyExt f`
is a minimal Lipschitz extension of `f`. -/
theorem isMinimalLipschitzExt_whitneyExt (hA : A.Nonempty) {f : A → ℝ} (hf : IsLipschitz f) :
    IsMinimalLipschitzExt f (whitneyExt f) := by
  have hm := (isMinimalLipschitzExt_mcShaneExt hA hf.neg).neg
  have hfun : - -f = f := neg_neg f
  have hext : -mcShaneExt (-f) = whitneyExt f :=
    funext fun x ↦ (whitneyExt_eq_neg_mcShaneExt_neg f x).symm
  rwa [hfun, hext] at hm

/-- Pointwise lower optimality of the McShane extension: on a nonempty subset `A ⊆ X`, every
minimal Lipschitz extension `g` of `f : A → ℝ` satisfies `mcShaneExt f x ≤ g x` for all `x : X`. -/
theorem IsMinimalLipschitzExt.mcShaneExt_le (hA : A.Nonempty) {f : A → ℝ} {g : X → ℝ}
    (hg : IsMinimalLipschitzExt f g) (x : X) : mcShaneExt f x ≤ g x := by
  obtain ⟨a₀, ha₀⟩ := hA
  rw [mcShaneExt_apply]
  refine csSup_le ⟨_, ⟨a₀, ha₀⟩, rfl⟩ ?_
  rintro _ ⟨y, rfl⟩
  dsimp only
  rw [← hg.apply_coe y, ← hg.lipschitzSeminorm_eq]
  have hgy : g y - g x ≤ lipschitzSeminorm g * dist (y : X) x :=
    (le_abs_self _).trans ((Real.dist_eq _ _).symm ▸
      dist_le_lipschitzSeminorm_mul_dist hg.isLipschitz y x)
  linarith

/-- Pointwise upper optimality of the Whitney extension: on a nonempty subset `A ⊆ X`, every
minimal Lipschitz extension `g` of `f : A → ℝ` satisfies `g x ≤ whitneyExt f x` for all `x : X`. -/
theorem IsMinimalLipschitzExt.le_whitneyExt (hA : A.Nonempty) {f : A → ℝ} {g : X → ℝ}
    (hg : IsMinimalLipschitzExt f g) (x : X) : g x ≤ whitneyExt f x := by
  have h := hg.neg.mcShaneExt_le hA x
  rw [whitneyExt_eq_neg_mcShaneExt_neg]
  linarith [show (-g) x = -g x from rfl]

/-- On a nonempty subset `A ⊆ X`, the McShane extension of a Lipschitz function `f : A → ℝ` lies
pointwise below its Whitney extension. -/
theorem mcShaneExt_le_whitneyExt (hA : A.Nonempty) {f : A → ℝ} (hf : IsLipschitz f) (x : X) :
    mcShaneExt f x ≤ whitneyExt f x :=
  (isMinimalLipschitzExt_mcShaneExt hA hf).le_whitneyExt hA x

/-- Convex combination `t * mcShaneExt f x + (1 - t) * whitneyExt f x` of the McShane and Whitney
extensions of `f : A → ℝ`. -/
noncomputable def mcShaneWhitneyConvexComb (t : ℝ) (f : A → ℝ) (x : X) : ℝ :=
  t * mcShaneExt f x + (1 - t) * whitneyExt f x

lemma mcShaneWhitneyConvexComb_def (t : ℝ) (f : A → ℝ) :
    mcShaneWhitneyConvexComb t f =
      fun x ↦ t * mcShaneExt f x + (1 - t) * whitneyExt f x :=
  rfl

@[simp, grind =]
lemma mcShaneWhitneyConvexComb_apply (t : ℝ) (f : A → ℝ) (x : X) :
    mcShaneWhitneyConvexComb t f x = t * mcShaneExt f x + (1 - t) * whitneyExt f x :=
  rfl

/-- Every convex combination `mcShaneWhitneyConvexComb t f` with `t ∈ [0, 1]` of the McShane and
Whitney extensions on a nonempty domain `A ⊆ X` is a minimal Lipschitz extension of `f`. -/
theorem isMinimalLipschitzExt_mcShaneWhitneyConvexComb (hA : A.Nonempty) {f : A → ℝ}
    (hf : IsLipschitz f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsMinimalLipschitzExt f (mcShaneWhitneyConvexComb t f) :=
  (isMinimalLipschitzExt_mcShaneExt hA hf).convex_comb
    (isMinimalLipschitzExt_whitneyExt hA hf) ht

/-- Every strict convex combination `mcShaneWhitneyConvexComb t f` with `t ∈ (0, 1)` of the McShane
and Whitney extensions on a nonempty domain `A ⊆ X` is a minimal Lipschitz extension of `f`. -/
theorem isMinimalLipschitzExt_mcShaneWhitneyConvexComb_of_mem_Ioo (hA : A.Nonempty) {f : A → ℝ}
    (hf : IsLipschitz f) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinimalLipschitzExt f (mcShaneWhitneyConvexComb t f) :=
  isMinimalLipschitzExt_mcShaneWhitneyConvexComb hA hf (Set.Ioo_subset_Icc_self ht)

end McShaneWhitneyExtensions

section RelativeAMLE

variable {X : Type*} [PseudoMetricSpace X]

/-- A function `h : X → ℝ` is an *absolutely minimal Lipschitz extension (AMLE) of `f : A → ℝ`
relative to a set family `𝒰 ⊆ 𝒫 X`* if `h` is a minimal Lipschitz extension of `f` and for every
`U ∈ 𝒰` and every minimal Lipschitz extension `g : X → ℝ` of `f` agreeing with `h` on `Uᶜ`,
`Metric.lipschitzSeminorm (U.domRestrict h) ≤ Metric.lipschitzSeminorm (U.domRestrict g)`. -/
def IsRelativeAMLE (𝒰 : Set (Set X)) {A : Set X} (f : A → ℝ) (h : X → ℝ) : Prop :=
  IsMinimalLipschitzExt f h ∧
    ∀ U ∈ 𝒰, ∀ g : X → ℝ, IsMinimalLipschitzExt f g → Set.EqOn g h Uᶜ →
      lipschitzSeminorm (U.domRestrict h) ≤ lipschitzSeminorm (U.domRestrict g)

lemma isRelativeAMLE_def (𝒰 : Set (Set X)) {A : Set X} (f : A → ℝ) (h : X → ℝ) :
    IsRelativeAMLE 𝒰 f h =
      (IsMinimalLipschitzExt f h ∧
        ∀ U ∈ 𝒰, ∀ g : X → ℝ, IsMinimalLipschitzExt f g → Set.EqOn g h Uᶜ →
          lipschitzSeminorm (U.domRestrict h) ≤ lipschitzSeminorm (U.domRestrict g)) :=
  rfl

@[simp, grind =]
lemma isRelativeAMLE_iff {𝒰 : Set (Set X)} {A : Set X} {f : A → ℝ} {h : X → ℝ} :
    IsRelativeAMLE 𝒰 f h ↔
      IsMinimalLipschitzExt f h ∧
        ∀ U ∈ 𝒰, ∀ g : X → ℝ, IsMinimalLipschitzExt f g → Set.EqOn g h Uᶜ →
          lipschitzSeminorm (U.domRestrict h) ≤ lipschitzSeminorm (U.domRestrict g) :=
  Iff.rfl

/-- Every relative AMLE of `f` is a minimal Lipschitz extension of `f`. -/
theorem IsRelativeAMLE.isMinimalLipschitzExt {𝒰 : Set (Set X)} {A : Set X}
    {f : A → ℝ} {h : X → ℝ} (hh : IsRelativeAMLE 𝒰 f h) : IsMinimalLipschitzExt f h :=
  hh.1

/-- Local Lipschitz minimality of a relative AMLE against any minimal Lipschitz extension `g`
agreeing with `h` outside `U ∈ 𝒰`. -/
theorem IsRelativeAMLE.lipschitzSeminorm_le {𝒰 : Set (Set X)} {A : Set X}
    {f : A → ℝ} {h : X → ℝ} (hh : IsRelativeAMLE 𝒰 f h) {U : Set X} (hU : U ∈ 𝒰)
    {g : X → ℝ} (hg : IsMinimalLipschitzExt f g) (hEq : Set.EqOn g h Uᶜ) :
    lipschitzSeminorm (U.domRestrict h) ≤ lipschitzSeminorm (U.domRestrict g) :=
  hh.2 U hU g hg hEq

/-- Antitone monotonicity in the test family: shrinking the family `𝒰₁ ⊆ 𝒰₂` preserves
`IsRelativeAMLE`. -/
theorem IsRelativeAMLE.mono {𝒰₁ 𝒰₂ : Set (Set X)} {A : Set X} {f : A → ℝ} {h : X → ℝ}
    (hsub : 𝒰₁ ⊆ 𝒰₂) (hh : IsRelativeAMLE 𝒰₂ f h) : IsRelativeAMLE 𝒰₁ f h :=
  ⟨hh.1, fun U hU ↦ hh.2 U (hsub hU)⟩

/-- Any AMLE relative to all subsets `Set.univ` of `X` is also an AMLE relative to the family
`𝒫 Aᶜ` of subsets disjoint from `A`. -/
theorem IsRelativeAMLE.of_univ {A : Set X} {f : A → ℝ} {u : X → ℝ}
    (h : IsRelativeAMLE Set.univ f u) : IsRelativeAMLE (𝒫 Aᶜ) f u :=
  h.mono (Set.subset_univ _)

/-- Any minimal Lipschitz extension of a function with zero Lipschitz seminorm is an AMLE relative
to `Set.univ`. -/
theorem IsMinimalLipschitzExt.isRelativeAMLE_univ_of_lipschitzSeminorm_eq_zero {A : Set X}
    {f : A → ℝ} {h : X → ℝ} (hh : IsMinimalLipschitzExt f h) (h0 : lipschitzSeminorm f = 0) :
    IsRelativeAMLE Set.univ f h := by
  refine ⟨hh, fun U _ g _ _ ↦ ?_⟩
  calc lipschitzSeminorm (U.domRestrict h)
    _ ≤ lipschitzSeminorm h := lipschitzSeminorm_restrict_le hh.isLipschitz U
    _ = 0 := hh.lipschitzSeminorm_eq.trans h0
    _ ≤ lipschitzSeminorm (U.domRestrict g) := lipschitzSeminorm_nonneg _

/-- If the complement `Aᶜ` is a subsingleton, every minimal Lipschitz extension of `f : A → ℝ` is
an AMLE relative to `𝒫 Aᶜ`. -/
theorem IsMinimalLipschitzExt.isRelativeAMLE_powerset_compl_of_subsingleton {A : Set X}
    (hAc : Aᶜ.Subsingleton) {f : A → ℝ} {h : X → ℝ} (hh : IsMinimalLipschitzExt f h) :
    IsRelativeAMLE (𝒫 Aᶜ) f h := by
  refine ⟨hh, fun U hU g _ _ ↦ ?_⟩
  rw [lipschitzSeminorm_restrict_subsingleton (hAc.anti hU) h]
  exact lipschitzSeminorm_nonneg _

/-- On any subsingleton domain `A ⊆ X`, every function `f : A → ℝ` admits a constant AMLE relative
to `Set.univ`. -/
theorem exists_isRelativeAMLE_univ_of_subsingleton {A : Set X} (hA : A.Subsingleton)
    (f : A → ℝ) : ∃ h : X → ℝ, IsRelativeAMLE Set.univ f h := by
  have : Subsingleton A := hA.coe_sort
  have hf0 : lipschitzSeminorm f = 0 := lipschitzSeminorm_subsingleton f
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · refine ⟨fun _ ↦ 0, IsMinimalLipschitzExt.isRelativeAMLE_univ_of_lipschitzSeminorm_eq_zero
      ⟨?_, isLipschitz_const 0, (lipschitzSeminorm_const 0).trans hf0.symm⟩ hf0⟩
    ext ⟨_, hx⟩
    exact False.elim hx
  · refine ⟨fun _ ↦ f ⟨a₀, ha₀⟩,
      IsMinimalLipschitzExt.isRelativeAMLE_univ_of_lipschitzSeminorm_eq_zero
        ⟨?_, isLipschitz_const _, (lipschitzSeminorm_const _).trans hf0.symm⟩ hf0⟩
    ext ⟨x, hx⟩
    exact congrArg f (Subtype.ext (hA ha₀ hx))

end RelativeAMLE

section HilbertBridge

/-- In a real Hilbert space `X`, `Metric.IsAMLEOn u A h` holds if and only if `h` is an AMLE of
`A.domRestrict u` relative to the family `{V : Set X | IsOpen V ∧ V.Nonempty ∧ V ⊆ Aᶜ}` of
nonempty open subsets disjoint from `A`. -/
theorem isAMLEOn_iff_isRelativeAMLE_open {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u h : X → ℝ} {A : Set X} :
    IsAMLEOn u A h ↔
      IsRelativeAMLE {V : Set X | IsOpen V ∧ V.Nonempty ∧ V ⊆ Aᶜ} (A.domRestrict u) h := by
  constructor
  · intro hamle
    obtain ⟨hopt, hcomp⟩ := isAMLEOn_iff_competitor.mp hamle
    refine ⟨isMinimalLipschitzExt_domRestrict_iff_isOptimalExtensionOn.mpr hopt, ?_⟩
    rintro V ⟨hV_open, hV_ne, hV_sub⟩ g hg hEq
    exact hcomp V hV_open hV_ne hV_sub g hg.isLipschitz hEq
  · intro hrel
    have hmin : IsMinimalLipschitzExt (A.domRestrict u) h := hrel.isMinimalLipschitzExt
    have hh : IsLipschitz h := hmin.isLipschitz
    refine ⟨isMinimalLipschitzExt_domRestrict_iff_isOptimalExtensionOn.mp hmin,
      fun V hV_open hV_ne hV_sub ↦ ?_⟩
    refine le_antisymm ?_
      (lipschitzSeminorm_restrict_closure_eq hh.continuous.continuousOn (hh.restrict V) ▸
        lipschitzSeminorm_restrict_mono frontier_subset_closure (hh.restrict (closure V)))
    obtain ⟨w, hw_lip, hw_semi, hw_eq⟩ :=
      exists_kirszbraun_extension_lipschitzSeminorm_eq (hh.restrict (frontier V))
    let L₀ : ℝ≥0 := ⟨lipschitzSeminorm h, lipschitzSeminorm_nonneg h⟩
    have hw_on : LipschitzOnWith L₀ w (closure V) :=
      (hw_lip.lipschitzWith_lipschitzSeminorm.weaken (Subtype.mk_le_mk.mpr
        (hw_semi ▸ lipschitzSeminorm_restrict_le hh (frontier V)))).lipschitzOnWith
    let v : X → ℝ := piecewiseOfDisjointOpen (fun _ : Unit ↦ V) (fun _ ↦ w) h
    have hv_lip : LipschitzWith L₀ v :=
      lipschitzWith_piecewise_of_disjoint_open hh.lipschitzWith_lipschitzSeminorm
        (fun _ ↦ hV_open) (fun _ _ hne ↦ (hne rfl).elim) (fun _ ↦ hw_on) (fun _ ↦ hw_eq)
    have hv_compl : Set.EqOn v h Vᶜ := by
      simpa only [v, iUnion_const] using piecewiseOfDisjointOpen_eqOn_compl
        (fun _ : Unit ↦ V) (fun _ ↦ w) h
    have hv_dom : A.domRestrict v = A.domRestrict u := by
      ext x
      have hxV : x.1 ∈ Vᶜ := fun hx ↦ hV_sub hx x.2
      exact (hv_compl hxV).trans (hmin.apply_coe x)
    have hv_min : IsMinimalLipschitzExt (A.domRestrict u) v := by
      refine ⟨hv_dom, hv_lip.isLipschitz, le_antisymm ?_ ?_⟩
      · exact (lipschitzSeminorm_le_coe hv_lip).trans_eq hmin.lipschitzSeminorm_eq
      · rw [← hv_dom]
        exact lipschitzSeminorm_restrict_le hv_lip.isLipschitz A
    calc lipschitzSeminorm (V.domRestrict h)
      _ ≤ lipschitzSeminorm (V.domRestrict v) :=
        hrel.lipschitzSeminorm_le ⟨hV_open, hV_ne, hV_sub⟩ hv_min hv_compl
      _ = lipschitzSeminorm (V.domRestrict w) :=
        lipschitzSeminorm_restrict_congr
          (piecewiseOfDisjointOpen_eqOn_mem (fun _ _ hne ↦ (hne rfl).elim) (fun _ ↦ w) h ())
      _ ≤ lipschitzSeminorm w := lipschitzSeminorm_restrict_le hw_lip V
      _ = lipschitzSeminorm ((frontier V).domRestrict h) := hw_semi

end HilbertBridge

end Papers.arxiv_2601_09840
