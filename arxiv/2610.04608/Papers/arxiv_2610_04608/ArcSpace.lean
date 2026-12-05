module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Kumar Ray, "Unique operator space
   structures on a family of two dimensional Banach spaces", arXiv:2610.04608,
   https://arxiv.org/abs/2610.04608. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Basic
public import PaperLib.Analysis.OperatorSpace.CStarAlgebra
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Circular Arcs and Two-Dimensional Subspaces $E_\theta$ and $F_\theta$

This module defines the closed circular arc $K_\theta = \{e^{is} : -\theta \le s \le \theta\}$
for $0 < \theta < \pi$, the coordinate function $z \in C(K_\theta, \mathbb{C})$, the complex
two-dimensional subspace $E_\theta = \mathrm{span}_{\mathbb{C}}\{1, z\} \subset C(K_\theta)$
equipped with its inherited operator space structure, and its real two-dimensional subspace
$F_\theta = \mathrm{span}_{\mathbb{R}}\{1, z\} \subset E_\theta$, together with their
fundamental geometric, dimensional, and supremum-norm identities.

## Main declarations

- `Papers.arxiv_2610_04608.arcSet`: the circular arc $K_\theta = \{e^{is} : -\theta \le s \le
  \theta\} \subset \mathbb{C}$, with `compactSpace_arcSet`, `nonempty_arcSet`, `infinite_arcSet`,
  and `mem_arcSet_iff_norm_eq_one_and_cos_le_re`.
- `Papers.arxiv_2610_04608.arcCoord`: the coordinate continuous function $z(\zeta) = \zeta$ on
  $K_\theta$.
- `Papers.arxiv_2610_04608.arcComplexSubspace`, `Papers.arxiv_2610_04608.arcOne`,
  `Papers.arxiv_2610_04608.arcZ`: the two-dimensional complex subspace $E_\theta \le C(K_\theta)$
  and its basis vectors $1, z$, with `finrank_arcComplexSubspace`.
- `Papers.arxiv_2610_04608.arcRealSubspace`: the two-dimensional real subspace
  $F_\theta = \mathrm{span}_{\mathbb{R}}\{1, z\} \le E_\theta$, with
  `finrank_arcRealSubspace`.
- `Papers.arxiv_2610_04608.norm_one_sub_smul_arcZ_sq` and
  `Papers.arxiv_2610_04608.norm_arcOne_add_star_smul_arcZ`: the exact norm identities
  $\|1 - t z\|^2 = 1 + t^2 - 2 t \cos\theta$ for $t \ge 0$ and $\|1 + \overline{\zeta} z\| = 2$
  for $\zeta \in K_\theta$.

## Source correspondence

Cites `circular_arcs_revised__2_.tex` (`arXiv:2610.04608`):
- Section 1 (`sec:introduction`) & Section 3 (`sec:main-results`): definitions of $K_\theta$,
  $z$, and $E_\theta$.
- Section 3.1 (`sec:arc`), `\eqref{eq:scalar-test}`: `norm_one_sub_smul_arcZ_sq`.
- Section 4 (`sec:nonisometry`), `cor:not-ell1`, `prop:not-ellinfty`, `prop:pairwise-nonisometric`:
  `arcRealSubspace`, `finrank_arcRealSubspace`, `norm_arcOne_add_star_smul_arcZ`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_04608

open scoped ComplexOrder

/-- The closed circular arc $K_\theta = \{e^{is} : -\theta \le s \le \theta\} \subset \mathbb{C}$.
-/
def arcSet (θ : ℝ) : Set ℂ :=
  { ζ : ℂ | ∃ s ∈ Set.Icc (-θ) θ, ζ = Complex.exp ((s : ℂ) * Complex.I) }

/-- Membership in `arcSet θ` unfolds to existence of `s ∈ [-θ, θ]` with `ζ = exp (s * I)`. -/
lemma mem_arcSet_iff {θ : ℝ} {ζ : ℂ} :
    ζ ∈ arcSet θ ↔ ∃ s ∈ Set.Icc (-θ) θ, ζ = Complex.exp ((s : ℂ) * Complex.I) := Iff.rfl

/-- Parameterization point `exp (s * I)` belongs to `arcSet θ` whenever `s ∈ [-θ, θ]`. -/
lemma exp_mul_I_mem_arcSet {θ s : ℝ} (hs : s ∈ Set.Icc (-θ) θ) :
    Complex.exp ((s : ℂ) * Complex.I) ∈ arcSet θ :=
  ⟨s, hs, rfl⟩

/-- `1` belongs to `arcSet θ` whenever `0 ≤ θ`. -/
lemma one_mem_arcSet {θ : ℝ} (hθ : 0 ≤ θ) : (1 : ℂ) ∈ arcSet θ :=
  ⟨0, ⟨neg_nonpos.mpr hθ, hθ⟩, by simp⟩

/-- Every element of `arcSet θ` lies on the unit circle (`‖ζ‖ = 1`). -/
lemma norm_eq_one_of_mem_arcSet {θ : ℝ} {ζ : ℂ} (hζ : ζ ∈ arcSet θ) : ‖ζ‖ = 1 := by
  rcases hζ with ⟨s, _, rfl⟩
  exact Complex.norm_exp_ofReal_mul_I s

/-- The circular arc `arcSet θ` is compact. -/
theorem isCompact_arcSet (θ : ℝ) : IsCompact (arcSet θ) := by
  have himg : arcSet θ = (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) '' Set.Icc (-θ) θ := by
    ext ζ
    simp [mem_arcSet_iff, eq_comm]
  rw [himg]
  exact isCompact_Icc.image (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const))

instance instCompactSpaceArcSet (θ : ℝ) : CompactSpace (arcSet θ) :=
  isCompact_iff_compactSpace.mp (isCompact_arcSet θ)

/-- `arcSet θ` is nonempty whenever `0 ≤ θ`. -/
theorem nonempty_arcSet {θ : ℝ} (hθ : 0 ≤ θ) : Nonempty (arcSet θ) :=
  ⟨⟨1, one_mem_arcSet hθ⟩⟩

/-- For `0 < θ`, the circular arc `arcSet θ` is infinite. -/
theorem infinite_arcSet {θ : ℝ} (hθ : 0 < θ) : (arcSet θ).Infinite := by
  let δ := min θ Real.pi
  have hδ : 0 < δ := lt_min hθ Real.pi_pos
  have hsub : (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) '' Set.Icc 0 δ ⊆ arcSet θ := by
    rintro _ ⟨s, hs, rfl⟩
    exact exp_mul_I_mem_arcSet ⟨by linarith [hs.1], hs.2.trans (min_le_left _ _)⟩
  have hinj : Set.InjOn (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) (Set.Icc 0 δ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨n, hn⟩ := heq
    have hre : s₁ = s₂ + (n : ℝ) * (2 * Real.pi) := by
      have h1 := congrArg Complex.im hn
      simp [Complex.mul_im, Complex.add_im] at h1
      linarith
    have hlt1 : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by
      have : δ ≤ Real.pi := min_le_right _ _
      linarith [hs₁.1, hs₂.2]
    have hlt2 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      have : δ ≤ Real.pi := min_le_right _ _
      linarith [hs₁.2, hs₂.1]
    have hn0 : n = 0 := by
      have h1 : (-1 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
      have h2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      omega
    subst hn0
    simpa using hre
  exact ((Set.Icc_infinite hδ).image hinj).mono hsub

/-- Characterization of the arc `arcSet θ` for `0 < θ < π` as the cap on the unit circle with
real part at least `cos θ`. -/
theorem mem_arcSet_iff_norm_eq_one_and_cos_le_re {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (ζ : ℂ) : ζ ∈ arcSet θ ↔ ‖ζ‖ = 1 ∧ Real.cos θ ≤ ζ.re := by
  refine ⟨fun hζ ↦ ⟨norm_eq_one_of_mem_arcSet hζ, ?_⟩, fun ⟨hnorm, hre⟩ ↦ ?_⟩
  · rcases hζ with ⟨s, hs, rfl⟩
    rw [Complex.exp_ofReal_mul_I_re]
    have habs : |s| ≤ θ := abs_le.mpr hs
    rw [← Real.cos_abs s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) hθπ.le habs
  · let s := Complex.arg ζ
    have hs_mem : s ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc ζ
    have hexp : Complex.exp ((s : ℂ) * Complex.I) = ζ := by
      have h := Complex.norm_mul_exp_arg_mul_I ζ
      rwa [hnorm, Complex.ofReal_one, one_mul] at h
    have hcos_s : Real.cos s = ζ.re := by
      rw [← Complex.exp_ofReal_mul_I_re, hexp]
    have hcos : Real.cos θ ≤ Real.cos s := hcos_s.symm ▸ hre
    have habs : |s| ≤ θ := by
      by_contra hlt
      push Not at hlt
      have habs_le_pi : |s| ≤ Real.pi := abs_le.mpr ⟨hs_mem.1.le, hs_mem.2⟩
      have hstrict : Real.cos |s| < Real.cos θ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le habs_le_pi hlt
      rw [Real.cos_abs] at hstrict
      linarith
    exact ⟨s, abs_le.mp habs, hexp.symm⟩

/-- The coordinate function $z \in C(K_\theta, \mathbb{C})$ defined by $z(\zeta) = \zeta$. -/
def arcCoord (θ : ℝ) : C(arcSet θ, ℂ) where
  toFun ζ := (ζ : ℂ)
  continuous_toFun := continuous_subtype_val

@[simp] lemma arcCoord_apply (θ : ℝ) (ζ : arcSet θ) : arcCoord θ ζ = (ζ : ℂ) := rfl

/-- The two-dimensional complex subspace $E_\theta = \mathrm{span}_{\mathbb{C}}\{1, z\}
\subset C(K_\theta, \mathbb{C})$. -/
def arcComplexSubspace (θ : ℝ) : Submodule ℂ C(arcSet θ, ℂ) :=
  Submodule.span ℂ ({(1 : C(arcSet θ, ℂ)), arcCoord θ} : Set C(arcSet θ, ℂ))

/-- The constant function `1` as an element of `arcComplexSubspace θ`. -/
def arcOne (θ : ℝ) : arcComplexSubspace θ :=
  ⟨1, Submodule.subset_span (by simp)⟩

/-- The coordinate function `z` as an element of `arcComplexSubspace θ`. -/
def arcZ (θ : ℝ) : arcComplexSubspace θ :=
  ⟨arcCoord θ, Submodule.subset_span (by simp)⟩

@[simp] lemma coe_arcOne (θ : ℝ) : ((arcOne θ : arcComplexSubspace θ) : C(arcSet θ, ℂ)) = 1 := rfl

@[simp] lemma coe_arcZ (θ : ℝ) :
    ((arcZ θ : arcComplexSubspace θ) : C(arcSet θ, ℂ)) = arcCoord θ := rfl

/-- Every element of `arcComplexSubspace θ` is a linear combination `a • arcOne θ + b • arcZ θ`. -/
lemma mem_arcComplexSubspace_iff {θ : ℝ} {f : C(arcSet θ, ℂ)} :
    f ∈ arcComplexSubspace θ ↔ ∃ a b : ℂ, f = a • (1 : C(arcSet θ, ℂ)) + b • arcCoord θ := by
  rw [arcComplexSubspace, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

/-- Decomposition of any element `x : arcComplexSubspace θ` as `a • arcOne θ + b • arcZ θ`. -/
lemma exists_eq_smul_arcOne_add_smul_arcZ {θ : ℝ} (x : arcComplexSubspace θ) :
    ∃ a b : ℂ, x = a • arcOne θ + b • arcZ θ := by
  obtain ⟨a, b, h⟩ := mem_arcComplexSubspace_iff.mp x.2
  exact ⟨a, b, Subtype.ext h⟩

/-- For `0 < θ`, the elements `arcOne θ` and `arcZ θ` are `ℂ`-linearly independent. -/
theorem linearIndependent_arcOne_arcZ {θ : ℝ} (hθ : 0 < θ) :
    LinearIndependent ℂ ![arcOne θ, arcZ θ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfun : ∀ ζ : arcSet θ, c 0 + c 1 * (ζ : ℂ) = 0 := by
    intro ζ
    have h0 := congrArg (fun x : arcComplexSubspace θ ↦ (x : C(arcSet θ, ℂ)) ζ) hc
    simpa [Fin.sum_univ_two, mul_comm] using h0
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hne⟩ := (infinite_arcSet hθ).nontrivial
  have h1 := hfun ⟨ζ₁, hζ₁⟩
  have h2 := hfun ⟨ζ₂, hζ₂⟩
  have hc1 : c 1 = 0 := by
    have hdiff : c 1 * (ζ₁ - ζ₂) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne)
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_mul, add_zero] at h1
    exact h1
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- Unique coefficient extraction for `a • arcOne θ + b • arcZ θ` when `0 < θ`. -/
lemma smul_arcOne_add_smul_arcZ_inj {θ : ℝ} (hθ : 0 < θ) {a₁ b₁ a₂ b₂ : ℂ}
    (h : a₁ • arcOne θ + b₁ • arcZ θ = a₂ • arcOne θ + b₂ • arcZ θ) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hdiff : (a₁ - a₂) • arcOne θ + (b₁ - b₂) • arcZ θ = 0 := by
    calc (a₁ - a₂) • arcOne θ + (b₁ - b₂) • arcZ θ
        = (a₁ • arcOne θ + b₁ • arcZ θ) - (a₂ • arcOne θ + b₂ • arcZ θ) := by
          rw [sub_smul, sub_smul]
          abel
      _ = 0 := sub_eq_zero.mpr h
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_arcOne_arcZ hθ)
    ![a₁ - a₂, b₁ - b₂] (by simpa [Fin.sum_univ_two] using hdiff)
  exact ⟨sub_eq_zero.mp (hli 0), sub_eq_zero.mp (hli 1)⟩

/-- For `0 < θ`, `arcComplexSubspace θ` has complex dimension `2`. -/
theorem finrank_arcComplexSubspace {θ : ℝ} (hθ : 0 < θ) :
    Module.finrank ℂ (arcComplexSubspace θ) = 2 := by
  have hspan : Submodule.span ℂ (Set.range ![arcOne θ, arcZ θ]) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, rfl⟩ := exists_eq_smul_arcOne_add_smul_arcZ x
    refine Submodule.add_mem _ (Submodule.smul_mem _ a ?_) (Submodule.smul_mem _ b ?_)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  let b := Module.Basis.mk (linearIndependent_arcOne_arcZ hθ) hspan.ge
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- The real two-dimensional subspace $F_\theta = \mathrm{span}_{\mathbb{R}}\{1, z\}
\subset E_\theta$. -/
def arcRealSubspace (θ : ℝ) : Submodule ℝ (arcComplexSubspace θ) :=
  Submodule.span ℝ ({arcOne θ, arcZ θ} : Set (arcComplexSubspace θ))

/-- Every element of `arcRealSubspace θ` is an `ℝ`-linear combination `a • arcOne θ + b • arcZ θ`.
-/
lemma exists_eq_real_smul_arcOne_add_smul_arcZ {θ : ℝ} (x : arcRealSubspace θ) :
    ∃ a b : ℝ, (x : arcComplexSubspace θ) = a • arcOne θ + b • arcZ θ := by
  have hx : (x : arcComplexSubspace θ) ∈
      Submodule.span ℝ ({arcOne θ, arcZ θ} : Set (arcComplexSubspace θ)) := x.2
  rw [Submodule.mem_span_pair] at hx
  rcases hx with ⟨a, b, h⟩
  exact ⟨a, b, h.symm⟩

/-- For `0 < θ`, the elements `arcOne θ` and `arcZ θ` are `ℝ`-linearly independent. -/
theorem linearIndependent_real_arcOne_arcZ {θ : ℝ} (hθ : 0 < θ) :
    LinearIndependent ℝ ![arcOne θ, arcZ θ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : ∑ i : Fin 2, (c i : ℂ) • ![arcOne θ, arcZ θ] i = 0 := by
    simpa [Complex.real_smul] using hc
  have h0 := Fintype.linearIndependent_iff.mp (linearIndependent_arcOne_arcZ hθ)
    (fun i ↦ (c i : ℂ)) hc'
  intro i
  exact Complex.ofReal_injective (h0 i)

/-- For `0 < θ`, `arcRealSubspace θ` has real dimension `2`. -/
theorem finrank_arcRealSubspace {θ : ℝ} (hθ : 0 < θ) :
    Module.finrank ℝ (arcRealSubspace θ) = 2 := by
  let v₀ : arcRealSubspace θ := ⟨arcOne θ, Submodule.subset_span (by simp)⟩
  let v₁ : arcRealSubspace θ := ⟨arcZ θ, Submodule.subset_span (by simp)⟩
  have hli : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i : Fin 2, c i • ![arcOne θ, arcZ θ] i = 0 := by
      have hcoe := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two, v₀, v₁] using hcoe
    exact Fintype.linearIndependent_iff.mp (linearIndependent_real_arcOne_arcZ hθ) c hc'
  have hspan : Submodule.span ℝ (Set.range ![v₀, v₁]) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hx⟩ := exists_eq_real_smul_arcOne_add_smul_arcZ x
    have hx' : x = a • v₀ + b • v₁ := Subtype.ext hx
    rw [hx']
    refine Submodule.add_mem _ (Submodule.smul_mem _ a ?_) (Submodule.smul_mem _ b ?_)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  let b := Module.Basis.mk hli hspan.ge
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Norm of `arcOne θ` is `1` for `0 ≤ θ`. -/
theorem norm_arcOne {θ : ℝ} (hθ : 0 ≤ θ) : ‖arcOne θ‖ = 1 := by
  have : Nonempty (arcSet θ) := nonempty_arcSet hθ
  rw [show ‖arcOne θ‖ = ‖(1 : C(arcSet θ, ℂ))‖ from rfl]
  exact norm_one

/-- Norm of `arcZ θ` is `1` for `0 ≤ θ`. -/
theorem norm_arcZ {θ : ℝ} (hθ : 0 ≤ θ) : ‖arcZ θ‖ = 1 := by
  have : Nonempty (arcSet θ) := nonempty_arcSet hθ
  rw [show ‖arcZ θ‖ = ‖arcCoord θ‖ from rfl]
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun ζ ↦ ?_) ?_
  · exact (norm_eq_one_of_mem_arcSet ζ.2).le
  · have h := ContinuousMap.norm_coe_le_norm (arcCoord θ) ⟨1, one_mem_arcSet hθ⟩
    simpa using h

/-- Supremum norm identity `‖1 - t z‖ ^ 2 = 1 + t ^ 2 - 2 * cos θ * t` for `0 < θ < π` and
`0 ≤ t`. -/
theorem norm_one_sub_smul_arcZ_sq {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖arcOne θ - (t : ℂ) • arcZ θ‖ ^ 2 = 1 + t ^ 2 - 2 * Real.cos θ * t := by
  have : Nonempty (arcSet θ) := nonempty_arcSet hθ0.le
  set f : C(arcSet θ, ℂ) := (1 : C(arcSet θ, ℂ)) - (t : ℂ) • arcCoord θ
  have hf_norm : ‖arcOne θ - (t : ℂ) • arcZ θ‖ = ‖f‖ := rfl
  rw [hf_norm]
  have hpoint (ζ : arcSet θ) : ‖f ζ‖ ^ 2 ≤ 1 + t ^ 2 - 2 * Real.cos θ * t := by
    have h1 : ‖(ζ : ℂ)‖ = 1 := norm_eq_one_of_mem_arcSet ζ.2
    have hre : Real.cos θ ≤ (ζ : ℂ).re :=
      (mem_arcSet_iff_norm_eq_one_and_cos_le_re hθ0 hθπ (ζ : ℂ)).mp ζ.2 |>.2
    have hsq : ‖(1 : ℂ) - (t : ℂ) * (ζ : ℂ)‖ ^ 2 = 1 + t ^ 2 - 2 * (ζ : ℂ).re * t := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
      ring_nf
      have hunit : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
        have := congrArg (fun r : ℝ ↦ r ^ 2) h1
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq] at this
        linarith
      nlinarith
    have hval : f ζ = 1 - (t : ℂ) * (ζ : ℂ) := rfl
    rw [hval, hsq]
    nlinarith
  have hnonneg : 0 ≤ 1 + t ^ 2 - 2 * Real.cos θ * t := by
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsq : 0 ≤ (1 - t) ^ 2 := sq_nonneg (1 - t)
    nlinarith
  have hle : ‖f‖ ^ 2 ≤ 1 + t ^ 2 - 2 * Real.cos θ * t := by
    have hnorm_le : ‖f‖ ≤ Real.sqrt (1 + t ^ 2 - 2 * Real.cos θ * t) := by
      refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun ζ ↦ ?_
      exact (Real.le_sqrt (norm_nonneg _) hnonneg).mpr (hpoint ζ)
    calc ‖f‖ ^ 2 ≤ (Real.sqrt (1 + t ^ 2 - 2 * Real.cos θ * t)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = 1 + t ^ 2 - 2 * Real.cos θ * t := Real.sq_sqrt hnonneg
  let ζ₀ : arcSet θ :=
    ⟨Complex.exp ((θ : ℂ) * Complex.I), exp_mul_I_mem_arcSet ⟨by linarith, le_rfl⟩⟩
  have hat : ‖f ζ₀‖ ^ 2 = 1 + t ^ 2 - 2 * Real.cos θ * t := by
    have hval : f ζ₀ = 1 - (t : ℂ) * (ζ₀ : ℂ) := rfl
    rw [hval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [ζ₀, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, Complex.sub_im,
      Complex.one_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  refine le_antisymm hle ?_
  rw [← hat]
  exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f ζ₀) 2

/-- For every `ζ ∈ arcSet θ` with `0 ≤ θ`, `‖1 + star ζ • z‖ = 2`. -/
theorem norm_arcOne_add_star_smul_arcZ {θ : ℝ} (hθ : 0 ≤ θ) (ζ : arcSet θ) :
    ‖arcOne θ + star (ζ : ℂ) • arcZ θ‖ = 2 := by
  have : Nonempty (arcSet θ) := nonempty_arcSet hθ
  set f : C(arcSet θ, ℂ) := (1 : C(arcSet θ, ℂ)) + star (ζ : ℂ) • arcCoord θ
  rw [show ‖arcOne θ + star (ζ : ℂ) • arcZ θ‖ = ‖f‖ from rfl]
  have hζ1 : ‖(ζ : ℂ)‖ = 1 := norm_eq_one_of_mem_arcSet ζ.2
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_two).mpr fun η ↦ ?_) ?_
  · have hη1 : ‖(η : ℂ)‖ = 1 := norm_eq_one_of_mem_arcSet η.2
    have hval : f η = 1 + star (ζ : ℂ) * (η : ℂ) := rfl
    rw [hval]
    calc ‖(1 : ℂ) + star (ζ : ℂ) * (η : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖star (ζ : ℂ) * (η : ℂ)‖ := norm_add_le _ _
      _ = 1 + ‖(ζ : ℂ)‖ * ‖(η : ℂ)‖ := by rw [norm_one, norm_mul, norm_star]
      _ = 2 := by rw [hζ1, hη1]; norm_num
  · have hat : ‖f ζ‖ = 2 := by
      have hval : f ζ = 1 + star (ζ : ℂ) * (ζ : ℂ) := rfl
      have hmul : star (ζ : ℂ) * (ζ : ℂ) = 1 := by
        rw [RCLike.star_def, Complex.conj_mul', hζ1]
        norm_num
      rw [hval, hmul]
      norm_num
    rw [← hat]
    exact ContinuousMap.norm_coe_le_norm f ζ

/-- In particular, `‖arcOne θ + arcZ θ‖ = 2` for `0 ≤ θ`. -/
theorem norm_arcOne_add_arcZ {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖arcOne θ + arcZ θ‖ = 2 := by
  have h := norm_arcOne_add_star_smul_arcZ hθ ⟨1, one_mem_arcSet hθ⟩
  simpa using h

end Papers.arxiv_2610_04608
