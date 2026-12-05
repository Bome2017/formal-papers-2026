module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Howlett, Brendan K Beare, "The natural
   components of an autoregressive time series on Banach space", arXiv:2609.17960,
   https://arxiv.org/abs/2609.17960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.Laurent.Expansion
public import TauCeti.Analysis.Complex.Laurent.Series
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Topology.MetricSpace.EBall

/-!
# Linear Operator Pencils and Local Laurent Expansions

Local spectral theory for bounded linear operator pencils $A(z) = A_0 + z A_1$ between complex
Banach spaces $X$ and $Y$, including resolvent analyticity, canonical Laurent expansions at
isolated finite spectral points and at $\infty$, left and right fundamental equations,
quasinilpotent propagating operators, and local spectral projections.

## Main declarations

* `Papers.arxiv_2609_17960.linearPencil`, `Papers.arxiv_2609_17960.shiftedPencil`,
  `Papers.arxiv_2609_17960.finiteSpectrum`, `Papers.arxiv_2609_17960.inftyMemSpectrum`,
  `Papers.arxiv_2609_17960.extendedSpectrum`,
  `Papers.arxiv_2609_17960.HasIsolatedFiniteSpectrum`,
  `Papers.arxiv_2609_17960.resolventAt`,
  `Papers.arxiv_2609_17960.differentiableOn_resolventAt`.
* `Papers.arxiv_2609_17960.laurentCoeff`, `Papers.arxiv_2609_17960.laurentSingularPart`,
  `Papers.arxiv_2609_17960.laurentRegularPart`, `Papers.arxiv_2609_17960.left_fundamental_eq`,
  and `Papers.arxiv_2609_17960.right_fundamental_eq`.
* `Papers.arxiv_2609_17960.projX`, `Papers.arxiv_2609_17960.complProjX`,
  `Papers.arxiv_2609_17960.projY`, `Papers.arxiv_2609_17960.complProjY`, and local properties
  (closed-form resolvent parts, power formulas, quasinilpotence, separation, and intertwining).
* `Papers.arxiv_2609_17960.inftyLaurentCoeff`, `Papers.arxiv_2609_17960.inftySingularPart`,
  `Papers.arxiv_2609_17960.projXInfty`, `Papers.arxiv_2609_17960.projYInfty`, and their
  algebraic and spectral properties.
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_2609_17960

section PencilBasics

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The linear operator pencil $A(z) = A_0 + z A_1 \in \mathcal{B}(X, Y)$. -/
def linearPencil (A₀ A₁ : X →L[ℂ] Y) (z : ℂ) : X →L[ℂ] Y := A₀ + z • A₁

theorem linearPencil_def (A₀ A₁ : X →L[ℂ] Y) (z : ℂ) : linearPencil A₀ A₁ z = A₀ + z • A₁ := rfl

@[simp]
theorem linearPencil_apply (A₀ A₁ : X →L[ℂ] Y) (z : ℂ) (x : X) :
    linearPencil A₀ A₁ z x = A₀ x + z • A₁ x := rfl

@[simp]
theorem linearPencil_zero (A₀ A₁ : X →L[ℂ] Y) : linearPencil A₀ A₁ 0 = A₀ := by simp [linearPencil]

/-- The shifted operator $A_{\zeta, 0} = A(\zeta) = A_0 + \zeta A_1$ at $\zeta \in \mathbb{C}$. -/
def shiftedPencil (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) : X →L[ℂ] Y := linearPencil A₀ A₁ ζ

theorem shiftedPencil_def (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) : shiftedPencil A₀ A₁ ζ = A₀ + ζ • A₁ := rfl

/-- Expansion $A(z) = A_{\zeta, 0} + (z - \zeta) A_1$ of the linear pencil around $\zeta$. -/
theorem linearPencil_eq_shifted (A₀ A₁ : X →L[ℂ] Y) (ζ z : ℂ) :
    linearPencil A₀ A₁ z = shiftedPencil A₀ A₁ ζ + (z - ζ) • A₁ := by
  simp only [linearPencil, shiftedPencil, sub_smul]; abel

/-- The linear pencil $z \mapsto A_0 + z A_1$ is entire on $\mathbb{C}$. -/
theorem differentiable_linearPencil (A₀ A₁ : X →L[ℂ] Y) : Differentiable ℂ (linearPencil A₀ A₁) :=
  (differentiable_const A₀).add (differentiable_id.smul_const A₁)

/-- The finite spectrum $\sigma(A) \cap \mathbb{C}$ consisting of $\zeta \in \mathbb{C}$ for
which $A(\zeta)$ has no bounded inverse in $\mathcal{B}(Y, X)$. -/
def finiteSpectrum (A₀ A₁ : X →L[ℂ] Y) : Set ℂ :=
  {ζ : ℂ | ¬ ∃ u : X ≃L[ℂ] Y, (u : X →L[ℂ] Y) = linearPencil A₀ A₁ ζ}

theorem mem_finiteSpectrum_iff {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} :
    ζ ∈ finiteSpectrum A₀ A₁ ↔ ¬ ∃ u : X ≃L[ℂ] Y, (u : X →L[ℂ] Y) = linearPencil A₀ A₁ ζ :=
  Iff.rfl

theorem not_mem_finiteSpectrum_iff {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} :
    ζ ∉ finiteSpectrum A₀ A₁ ↔ ∃ u : X ≃L[ℂ] Y, (u : X →L[ℂ] Y) = linearPencil A₀ A₁ ζ :=
  not_not

/-- Membership of $\infty$ in the extended spectrum of $A(z) = A_0 + z A_1$, i.e., failure of
$A_1$ to admit a bounded inverse in $\mathcal{B}(Y, X)$. -/
def inftyMemSpectrum (_A₀ A₁ : X →L[ℂ] Y) : Prop :=
  ¬ ∃ u : X ≃L[ℂ] Y, (u : X →L[ℂ] Y) = A₁

theorem inftyMemSpectrum_iff {A₀ A₁ : X →L[ℂ] Y} :
    inftyMemSpectrum A₀ A₁ ↔ ¬ ∃ u : X ≃L[ℂ] Y, (u : X →L[ℂ] Y) = A₁ := Iff.rfl

/-- The extended spectrum $\sigma(A) \subset \mathbb{C}_\infty = \mathrm{OnePoint}\ \mathbb{C}$. -/
def extendedSpectrum (A₀ A₁ : X →L[ℂ] Y) : Set (OnePoint ℂ) :=
  ((fun ζ : ℂ => (ζ : OnePoint ℂ)) '' finiteSpectrum A₀ A₁) ∪
    {x | x = OnePoint.infty ∧ inftyMemSpectrum A₀ A₁}

@[simp]
theorem coe_mem_extendedSpectrum_iff {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} :
    (ζ : OnePoint ℂ) ∈ extendedSpectrum A₀ A₁ ↔ ζ ∈ finiteSpectrum A₀ A₁ := by
  simp [extendedSpectrum]

theorem infty_mem_extendedSpectrum_iff {A₀ A₁ : X →L[ℂ] Y} :
    (OnePoint.infty : OnePoint ℂ) ∈ extendedSpectrum A₀ A₁ ↔ inftyMemSpectrum A₀ A₁ := by
  simp [extendedSpectrum]

/-- Standing spectral assumption: the extended spectrum $\sigma(A) \subset \mathbb{C}_\infty$ is
nonempty and finite (hence consists solely of isolated points). -/
structure HasIsolatedFiniteSpectrum (A₀ A₁ : X →L[ℂ] Y) : Prop where
  /-- The extended spectrum is nonempty. -/
  nonempty : (extendedSpectrum A₀ A₁).Nonempty
  /-- The extended spectrum is finite. -/
  finite : (extendedSpectrum A₀ A₁).Finite

namespace HasIsolatedFiniteSpectrum

theorem finite_finiteSpectrum {A₀ A₁ : X →L[ℂ] Y} (h : HasIsolatedFiniteSpectrum A₀ A₁) :
    (finiteSpectrum A₀ A₁).Finite :=
  Finite.of_finite_image (h.finite.subset subset_union_left) OnePoint.coe_injective.injOn

/-- The finite set of finite spectral points $\sigma(A) \cap \mathbb{C}$. -/
noncomputable def finiteFinset {A₀ A₁ : X →L[ℂ] Y} (h : HasIsolatedFiniteSpectrum A₀ A₁) :
    Finset ℂ := h.finite_finiteSpectrum.toFinset

@[simp]
theorem mem_finiteFinset {A₀ A₁ : X →L[ℂ] Y} (h : HasIsolatedFiniteSpectrum A₀ A₁) {ζ : ℂ} :
    ζ ∈ h.finiteFinset ↔ ζ ∈ finiteSpectrum A₀ A₁ := Finite.mem_toFinset _

/-- The finite set of extended spectral points $\sigma(A) \subset \mathbb{C}_\infty$. -/
noncomputable def finset {A₀ A₁ : X →L[ℂ] Y} (h : HasIsolatedFiniteSpectrum A₀ A₁) :
    Finset (OnePoint ℂ) := h.finite.toFinset

@[simp]
theorem mem_finset {A₀ A₁ : X →L[ℂ] Y} (h : HasIsolatedFiniteSpectrum A₀ A₁) {ζ : OnePoint ℂ} :
    ζ ∈ h.finset ↔ ζ ∈ extendedSpectrum A₀ A₁ := Finite.mem_toFinset _

/-- Every point $\zeta \in \mathbb{C}$ admits a punctured disk $B(\zeta, r) \setminus \{\zeta\}$
disjoint from `finiteSpectrum A₀ A₁`. -/
theorem exists_punctured_ball_subset_compl {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (ζ : ℂ) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ := by
  have hcl : IsClosed (finiteSpectrum A₀ A₁ \ {ζ}) := (h.finite_finiteSpectrum.sdiff).isClosed
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl ζ (by simp)
  refine ⟨r, hr, fun z hz => ?_⟩
  have hz' := hsub hz.1
  simp only [mem_compl_iff, Set.mem_sdiff, mem_singleton_iff, not_and, not_not] at hz'
  exact fun hspec => hz.2 (hz' hspec)

/-- There exists $R > 0$ such that every $z \in \mathbb{C}$ with $\|z\| > R$ lies outside
`finiteSpectrum A₀ A₁`. -/
theorem exists_norm_gt_subset_compl {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → z ∉ finiteSpectrum A₀ A₁ := by
  obtain ⟨R₀, hR₀⟩ := h.finite_finiteSpectrum.isBounded.subset_closedBall 0
  refine ⟨max R₀ 1, by positivity, fun z hz hmem => ?_⟩
  have hle : ‖z‖ ≤ R₀ := by simpa [dist_zero_right] using hR₀ hmem
  linarith [le_max_left R₀ 1]

end HasIsolatedFiniteSpectrum

/-- Relation between `finiteSpectrum` of the inverted pencil $B(w) = A_1 + w A_0$ and
`finiteSpectrum` of $A(z) = A_0 + z A_1$ for $w \ne 0$. -/
theorem inv_mem_finiteSpectrum_iff {A₀ A₁ : X →L[ℂ] Y} {w : ℂ} (hw : w ≠ 0) :
    w⁻¹ ∈ finiteSpectrum A₀ A₁ ↔ w ∈ finiteSpectrum A₁ A₀ := by
  simp only [mem_finiteSpectrum_iff, not_iff_not]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨Units.mk0 w hw • u, ?_⟩
    ext x
    have hux : u x = A₀ x + w⁻¹ • A₁ x := DFunLike.congr_fun hu x
    simp [hux, smul_add, smul_smul, mul_inv_cancel₀ hw]; abel
  · rintro ⟨v, hv⟩
    refine ⟨Units.mk0 w⁻¹ (inv_ne_zero hw) • v, ?_⟩
    ext x
    have hvx : v x = A₁ x + w • A₀ x := DFunLike.congr_fun hv x
    simp [hvx, smul_add, smul_smul, inv_mul_cancel₀ hw]; abel

theorem zero_mem_finiteSpectrum_swap_iff {A₀ A₁ : X →L[ℂ] Y} :
    (0 : ℂ) ∈ finiteSpectrum A₁ A₀ ↔ inftyMemSpectrum A₀ A₁ := by
  simp [mem_finiteSpectrum_iff, inftyMemSpectrum_iff]

theorem inftyMemSpectrum_swap_iff {A₀ A₁ : X →L[ℂ] Y} :
    inftyMemSpectrum A₁ A₀ ↔ (0 : ℂ) ∈ finiteSpectrum A₀ A₁ := by
  simp [mem_finiteSpectrum_iff, inftyMemSpectrum_iff]

/-- Passing to the inverted pencil $B(w) = A_1 + w A_0$ preserves `HasIsolatedFiniteSpectrum`. -/
theorem HasIsolatedFiniteSpectrum.swap {A₀ A₁ : X →L[ℂ] Y} (h : HasIsolatedFiniteSpectrum A₀ A₁) :
    HasIsolatedFiniteSpectrum A₁ A₀ where
  nonempty := by
    rcases h.nonempty with ⟨ζ, hζ⟩
    cases ζ with
    | coe ζ =>
      rcases eq_or_ne ζ 0 with rfl | hζ0
      · exact ⟨OnePoint.infty, infty_mem_extendedSpectrum_iff.mpr
          (inftyMemSpectrum_swap_iff.mpr (coe_mem_extendedSpectrum_iff.mp hζ))⟩
      · refine ⟨((ζ⁻¹ : ℂ) : OnePoint ℂ), coe_mem_extendedSpectrum_iff.mpr ?_⟩
        rw [← inv_mem_finiteSpectrum_iff (inv_ne_zero hζ0), inv_inv]
        exact coe_mem_extendedSpectrum_iff.mp hζ
    | infty =>
      exact ⟨((0 : ℂ) : OnePoint ℂ), coe_mem_extendedSpectrum_iff.mpr
        (zero_mem_finiteSpectrum_swap_iff.mpr (infty_mem_extendedSpectrum_iff.mp hζ))⟩
  finite := by
    have hsub : extendedSpectrum A₁ A₀ ⊆
        {(OnePoint.infty : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)} ∪
          (fun ζ : ℂ => ((ζ⁻¹ : ℂ) : OnePoint ℂ)) '' (finiteSpectrum A₀ A₁ \ {0}) := by
      intro η hη
      cases η with
      | infty => exact Or.inl (Or.inl rfl)
      | coe w =>
        rcases eq_or_ne w 0 with rfl | hw
        · exact Or.inl (Or.inr rfl)
        · right
          refine ⟨w⁻¹, ⟨?_, inv_ne_zero hw⟩, congrArg ((↑) : ℂ → OnePoint ℂ) (inv_inv w)⟩
          rw [inv_mem_finiteSpectrum_iff hw]
          exact coe_mem_extendedSpectrum_iff.mp hη
    refine ((Set.toFinite _).union ((h.finite_finiteSpectrum.sdiff).image _)).subset hsub

end PencilBasics

section Resolvent

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The resolvent $R(z) = (A_0 + z A_1)^{-1} \in \mathcal{B}(Y, X)$ for $z \notin \sigma(A) \cap
\mathbb{C}$, extended by $0$ on the finite spectrum. -/
noncomputable def resolventAt (A₀ A₁ : X →L[ℂ] Y) (z : ℂ) : Y →L[ℂ] X := by
  classical
  exact if hz : ∃ u : X ≃L[ℂ] Y, (u : X →L[ℂ] Y) = linearPencil A₀ A₁ z then
    (hz.choose.symm : Y →L[ℂ] X) else 0

theorem resolventAt_of_eq {A₀ A₁ : X →L[ℂ] Y} {z : ℂ} (u : X ≃L[ℂ] Y)
    (hu : (u : X →L[ℂ] Y) = linearPencil A₀ A₁ z) :
    resolventAt A₀ A₁ z = (u.symm : Y →L[ℂ] X) := by
  classical
  have hex : ∃ v : X ≃L[ℂ] Y, (v : X →L[ℂ] Y) = linearPencil A₀ A₁ z := ⟨u, hu⟩
  simp only [resolventAt, dite_eq_left hex]; ext y
  have h1 : linearPencil A₀ A₁ z (hex.choose.symm y) = y := by
    have := DFunLike.congr_fun hex.choose_spec (hex.choose.symm y); simpa using this.symm
  have h2 : linearPencil A₀ A₁ z (u.symm y) = y := by
    have := DFunLike.congr_fun hu (u.symm y); simpa using this.symm
  apply u.injective
  change (u : X →L[ℂ] Y) (hex.choose.symm y) = (u : X →L[ℂ] Y) (u.symm y)
  rw [hu, h1, h2]

theorem resolventAt_of_mem {A₀ A₁ : X →L[ℂ] Y} {z : ℂ} (hz : z ∈ finiteSpectrum A₀ A₁) :
    resolventAt A₀ A₁ z = 0 := by classical exact dite_eq_right hz

/-- Left inverse property $R(z) A(z) = I_X$ for $z \notin \sigma(A) \cap \mathbb{C}$. -/
theorem resolventAt_mul_linearPencil {A₀ A₁ : X →L[ℂ] Y} {z : ℂ}
    (hz : z ∉ finiteSpectrum A₀ A₁) :
    (resolventAt A₀ A₁ z).comp (linearPencil A₀ A₁ z) = 1 := by
  obtain ⟨u, hu⟩ := not_mem_finiteSpectrum_iff.mp hz
  rw [resolventAt_of_eq u hu, ← hu]; ext x; simp

/-- Right inverse property $A(z) R(z) = I_Y$ for $z \notin \sigma(A) \cap \mathbb{C}$. -/
theorem linearPencil_mul_resolventAt {A₀ A₁ : X →L[ℂ] Y} {z : ℂ}
    (hz : z ∉ finiteSpectrum A₀ A₁) :
    (linearPencil A₀ A₁ z).comp (resolventAt A₀ A₁ z) = 1 := by
  obtain ⟨u, hu⟩ := not_mem_finiteSpectrum_iff.mp hz
  rw [resolventAt_of_eq u hu, ← hu]; ext y; simp

/-- Resolvent identity $R(z) - R(w) = -(z - w) R(z) A_1 R(w)$ for $z, w \notin \sigma(A) \cap
\mathbb{C}$. -/
theorem resolventAt_sub_resolventAt {A₀ A₁ : X →L[ℂ] Y} {z w : ℂ}
    (hz : z ∉ finiteSpectrum A₀ A₁) (hw : w ∉ finiteSpectrum A₀ A₁) :
    resolventAt A₀ A₁ z - resolventAt A₀ A₁ w =
      -((z - w) • ((resolventAt A₀ A₁ z).comp (A₁.comp (resolventAt A₀ A₁ w)))) := by
  have hdiff : linearPencil A₀ A₁ w - linearPencil A₀ A₁ z = -((z - w) • A₁) := by
    simp only [linearPencil, sub_smul]; abel
  calc
    resolventAt A₀ A₁ z - resolventAt A₀ A₁ w
        = (resolventAt A₀ A₁ z).comp ((linearPencil A₀ A₁ w).comp (resolventAt A₀ A₁ w)) -
          ((resolventAt A₀ A₁ z).comp (linearPencil A₀ A₁ z)).comp (resolventAt A₀ A₁ w) := by
          rw [linearPencil_mul_resolventAt hw, resolventAt_mul_linearPencil hz]; ext y; simp
    _ = (resolventAt A₀ A₁ z).comp
          ((linearPencil A₀ A₁ w - linearPencil A₀ A₁ z).comp (resolventAt A₀ A₁ w)) := by
          ext y; simp [sub_eq_add_neg]
    _ = -((z - w) • ((resolventAt A₀ A₁ z).comp (A₁.comp (resolventAt A₀ A₁ w)))) := by
          rw [hdiff]; ext y; simp

/-- Relation $R(w^{-1}) = w S(w)$ between the resolvent $R$ of $A_0 + z A_1$ and the resolvent $S$
of the inverted pencil $A_1 + w A_0$ for $w \ne 0$. -/
theorem resolventAt_inv_eq_smul {A₀ A₁ : X →L[ℂ] Y} {w : ℂ} (hw : w ≠ 0) :
    resolventAt A₀ A₁ w⁻¹ = w • resolventAt A₁ A₀ w := by
  by_cases hmem : w ∈ finiteSpectrum A₁ A₀
  · rw [resolventAt_of_mem ((inv_mem_finiteSpectrum_iff hw).mpr hmem),
      resolventAt_of_mem hmem, smul_zero]
  · obtain ⟨v, hv⟩ := not_mem_finiteSpectrum_iff.mp hmem
    let c : ℂˣ := Units.mk0 w⁻¹ (inv_ne_zero hw)
    have hu : ((c • v : X ≃L[ℂ] Y) : X →L[ℂ] Y) = linearPencil A₀ A₁ w⁻¹ := by
      ext x
      have hvx : v x = A₁ x + w • A₀ x := DFunLike.congr_fun hv x
      simp [c, hvx, smul_add, smul_smul, inv_mul_cancel₀ hw]; abel
    rw [resolventAt_of_eq (c • v) hu, resolventAt_of_eq v hv]
    ext y; simp [c, inv_inv]

section CompleteResolvent

variable [CompleteSpace X]

/-- The resolvent $R(z) = (A_0 + z A_1)^{-1}$ is complex-differentiable at every
$z_0 \notin \sigma(A) \cap \mathbb{C}$. -/
theorem differentiableAt_resolventAt {A₀ A₁ : X →L[ℂ] Y} {z₀ : ℂ}
    (hz₀ : z₀ ∉ finiteSpectrum A₀ A₁) :
    DifferentiableAt ℂ (resolventAt A₀ A₁) z₀ := by
  obtain ⟨u₀, hu₀⟩ := not_mem_finiteSpectrum_iff.mp hz₀
  let preU₀ : (X →L[ℂ] X) →L[ℂ] (Y →L[ℂ] X) :=
    (ContinuousLinearMap.compL ℂ Y X X).flip (u₀.symm : Y →L[ℂ] X)
  let F : ℂ → (X →L[ℂ] X) := fun z => (u₀.symm : Y →L[ℂ] X).comp (linearPencil A₀ A₁ z)
  have hF_diff : Differentiable ℂ F :=
    (ContinuousLinearMap.compL ℂ X Y X (u₀.symm : Y →L[ℂ] X)).differentiable.comp
      (differentiable_linearPencil A₀ A₁)
  have hF_z₀ : F z₀ = 1 := by ext x; simp [F, ← DFunLike.congr_fun hu₀ x]
  have hF_unit : ∀ᶠ z in 𝓝 z₀, IsUnit (F z) :=
    hF_diff.continuous.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (hF_z₀ ▸ isUnit_one))
  have hinv_diff : DifferentiableAt ℂ (fun z => preU₀ (Ring.inverse (F z))) z₀ :=
    preU₀.differentiableAt.comp z₀ (hF_diff.differentiableAt.inverse (hF_z₀ ▸ isUnit_one))
  refine hinv_diff.congr_of_eventuallyEq ?_
  filter_upwards [hF_unit] with z ⟨w, hw⟩
  let uz : X ≃L[ℂ] Y := (ContinuousLinearEquiv.unitsEquiv ℂ X w).trans u₀
  have huz : (uz : X →L[ℂ] Y) = linearPencil A₀ A₁ z := by
    ext x; simp [uz, DFunLike.congr_fun hw x, F]
  rw [resolventAt_of_eq uz huz]; ext y
  have hwinv : Ring.inverse (F z) = (w⁻¹ : (X →L[ℂ] X)ˣ).val := by rw [← hw, Ring.inverse_unit]
  apply uz.injective
  have hL : uz ((uz.symm : Y →L[ℂ] X) y) = y := uz.apply_symm_apply y
  have hR : uz ((preU₀ (Ring.inverse (F z))) y) = y := by
    simp only [preU₀, uz, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearEquiv.trans_apply, hwinv]
    change u₀ (w.val (w⁻¹.val (u₀.symm y))) = y
    rw [← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_apply_eq_self, u₀.apply_symm_apply]
  rw [hL, hR]

/-- The resolvent $R(z)$ is complex-differentiable on $(\sigma(A) \cap \mathbb{C})^c$. -/
theorem differentiableOn_resolventAt (A₀ A₁ : X →L[ℂ] Y) :
    DifferentiableOn ℂ (resolventAt A₀ A₁) (finiteSpectrum A₀ A₁)ᶜ :=
  fun _ hz => (differentiableAt_resolventAt hz).differentiableWithinAt

/-- The finite spectrum $\sigma(A) \cap \mathbb{C}$ is a closed subset of $\mathbb{C}$. -/
theorem isClosed_finiteSpectrum (A₀ A₁ : X →L[ℂ] Y) : IsClosed (finiteSpectrum A₀ A₁) :=
  (ContinuousLinearEquiv.isOpen.preimage
    (differentiable_linearPencil A₀ A₁).continuous).isClosed_compl

end CompleteResolvent

end Resolvent

section FiniteLaurent

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Canonical $j$-th Laurent coefficient $R_{\zeta, j} \in \mathcal{B}(Y, X)$ of the resolvent
$R(z)$ around $\zeta \in \mathbb{C}$. -/
noncomputable def laurentCoeff (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) (j : ℤ) : Y →L[ℂ] X := by
  classical
  exact if h : ∃ r : ℝ, 0 < r ∧ Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ then
    TauCeti.circleLaurentCoeff (resolventAt A₀ A₁) ζ (h.choose / 2) j
  else 0

/-- On any punctured disk $B(\zeta, r) \setminus \{\zeta\} \subseteq (\sigma(A) \cap \mathbb{C})^c$
and for any $\rho \in (0, r)$, `laurentCoeff A₀ A₁ ζ j` equals `TauCeti.circleLaurentCoeff`. -/
theorem laurentCoeff_eq_circleLaurentCoeff {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r ρ : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hρ0 : 0 < ρ) (hρr : ρ < r) (j : ℤ) :
    laurentCoeff A₀ A₁ ζ j = TauCeti.circleLaurentCoeff (resolventAt A₀ A₁) ζ ρ j := by
  classical
  have hex : ∃ r' : ℝ, 0 < r' ∧ Metric.ball ζ r' \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ := ⟨r, hr, hsub⟩
  simp only [laurentCoeff, dite_eq_left hex]
  obtain ⟨hr', hsub'⟩ := hex.choose_spec
  let R : ℝ := max hex.choose r
  have hR_sub : Metric.ball ζ R \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ := by
    intro z hz
    dsimp [R] at hz
    rcases le_total hex.choose r with hle | hle
    · rw [max_eq_right hle] at hz; exact hsub hz
    · rw [max_eq_left hle] at hz; exact hsub' hz
  have hdiff : DifferentiableOn ℂ (resolventAt A₀ A₁)
      (Metric.eball ζ (ENNReal.ofReal R) \ Metric.closedBall ζ 0) := by
    rw [Metric.eball_ofReal, Metric.closedBall_zero]
    exact (differentiableOn_resolventAt A₀ A₁).mono hR_sub
  exact TauCeti.circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable
    le_rfl (half_pos hr') hρ0
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hr').le).mpr
      ((half_lt_self hr').trans_le (le_max_left _ _)))
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ0.le).mpr (hρr.trans_le (le_max_right _ _)))
    countable_empty hdiff.continuousOn
    (fun z hz => (hdiff z hz.1).differentiableAt
      ((isOpen_eball.sdiff isClosed_closedBall).mem_nhds hz.1)) j

/-- On any punctured disk $B(\zeta, r) \setminus \{\zeta\} \subseteq (\sigma(A) \cap \mathbb{C})^c$,
the resolvent $R(z)$ admits the convergent Laurent series `laurentCoeff A₀ A₁ ζ`. -/
theorem hasLaurentSeriesOnAnnulus_resolventAt {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    TauCeti.HasLaurentSeriesOnAnnulus (resolventAt A₀ A₁) (laurentCoeff A₀ A₁ ζ)
      ζ 0 (ENNReal.ofReal r) := by
  have hdiff : DifferentiableOn ℂ (resolventAt A₀ A₁)
      (Metric.eball ζ (ENNReal.ofReal r) \ Metric.closedBall ζ 0) := by
    rw [Metric.eball_ofReal, Metric.closedBall_zero]
    exact (differentiableOn_resolventAt A₀ A₁).mono hsub
  have hser := hdiff.hasLaurentSeriesOnAnnulus le_rfl (half_pos hr)
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hr).le).mpr (half_lt_self hr))
  have hcoeff : TauCeti.circleLaurentCoeff (resolventAt A₀ A₁) ζ (r / 2) =
      laurentCoeff A₀ A₁ ζ := by
    funext j
    exact (laurentCoeff_eq_circleLaurentCoeff hr hsub (half_pos hr) (half_lt_self hr) j).symm
  rwa [hcoeff] at hser

/-- The singular (principal) part $R_{\zeta, \mathrm{sg}}(z) = \sum_{k \ge 1} (z - \zeta)^{-k}
R_{\zeta, -k}$ of the resolvent at $\zeta \in \mathbb{C}$. -/
noncomputable def laurentSingularPart (A₀ A₁ : X →L[ℂ] Y) (ζ z : ℂ) : Y →L[ℂ] X :=
  TauCeti.laurentNegPart (laurentCoeff A₀ A₁ ζ) ζ z

/-- The regular (analytic) part $R_{\zeta, \mathrm{rg}}(z) = \sum_{\ell \ge 0} (z - \zeta)^\ell
R_{\zeta, \ell}$ of the resolvent at $\zeta \in \mathbb{C}$. -/
noncomputable def laurentRegularPart (A₀ A₁ : X →L[ℂ] Y) (ζ z : ℂ) : Y →L[ℂ] X :=
  TauCeti.laurentPosPart (laurentCoeff A₀ A₁ ζ) ζ z

private lemma circleLaurentCoeff_neg_one_eq_zero_of_differentiableOn_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c : ℂ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) :
    TauCeti.circleLaurentCoeff f c ρ (-1) = 0 := by
  have hr : 0 < r := hρ.trans hρr
  have hdiff : DifferentiableOn ℂ f
      (Metric.eball c (ENNReal.ofReal r) \ Metric.closedBall c 0) := by
    rw [Metric.eball_ofReal]; exact hf.mono sdiff_subset
  have hser := hdiff.hasLaurentSeriesOnAnnulus le_rfl hρ
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ.le).mpr hρr)
  obtain ⟨p, R₀, hp⟩ := (hf.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
  have hmin_pos : ENNReal.ofReal 0 < min R₀ (ENNReal.ofReal r) := by
    rw [ENNReal.ofReal_zero]; exact lt_min hp.r_pos (ENNReal.ofReal_pos.mpr hr)
  have heq := (hser.mono le_rfl (min_le_right _ _) hmin_pos).coeff_unique
    (hp.hasLaurentSeriesOnAnnulus.mono le_rfl (min_le_left _ _) hmin_pos)
  simpa using congrFun heq (-1)

section IsolatedPoint

variable {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}

/-- Convergence of the singular-part series for all $z \ne \zeta$. -/
theorem hasSum_laurentSingularPart (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {z : ℂ} (hz : z ≠ ζ) :
    HasSum (fun k : ℕ => (z - ζ) ^ (-((k : ℤ) + 1)) • laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1)))
      (laurentSingularPart A₀ A₁ ζ z) := by
  refine (hasLaurentSeriesOnAnnulus_resolventAt hr hsub).hasSum_laurentNegPart ?_
  simpa using hz

theorem laurentSingularPart_def (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {z : ℂ} (hz : z ≠ ζ) :
    laurentSingularPart A₀ A₁ ζ z =
      ∑' k : ℕ, (z - ζ) ^ (-((k : ℤ) + 1)) • laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1)) :=
  (hasSum_laurentSingularPart hr hsub hz).tsum_eq.symm

/-- Complex differentiability of $R_{\zeta, \mathrm{sg}}(z)$ on $\mathbb{C} \setminus \{\zeta\}$. -/
theorem differentiableOn_laurentSingularPart (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    DifferentiableOn ℂ (laurentSingularPart A₀ A₁ ζ) {ζ}ᶜ := by
  have h := (hasLaurentSeriesOnAnnulus_resolventAt hr hsub).differentiableOn_laurentNegPart
  rwa [Metric.closedBall_zero] at h

/-- Vanishing at infinity of $R_{\zeta, \mathrm{sg}}(z)$ along `Filter.cocompact ℂ`. -/
theorem tendsto_laurentSingularPart_cocompact (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    Tendsto (laurentSingularPart A₀ A₁ ζ) (cocompact ℂ) (𝓝 0) :=
  (hasLaurentSeriesOnAnnulus_resolventAt hr hsub).tendsto_laurentNegPart_cocompact

/-- Convergence of the regular-part series on $B(\zeta, r)$. -/
theorem hasSum_laurentRegularPart (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {z : ℂ} (hz : z ∈ Metric.ball ζ r) :
    HasSum (fun l : ℕ => (z - ζ) ^ l • laurentCoeff A₀ A₁ ζ l)
      (laurentRegularPart A₀ A₁ ζ z) := by
  refine (hasLaurentSeriesOnAnnulus_resolventAt hr hsub).hasSum_laurentPosPart ?_
  rwa [Metric.eball_ofReal]

theorem laurentRegularPart_def (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {z : ℂ} (hz : z ∈ Metric.ball ζ r) :
    laurentRegularPart A₀ A₁ ζ z = ∑' l : ℕ, (z - ζ) ^ l • laurentCoeff A₀ A₁ ζ l :=
  (hasSum_laurentRegularPart hr hsub hz).tsum_eq.symm

/-- Complex differentiability of $R_{\zeta, \mathrm{rg}}(z)$ on $B(\zeta, r)$. -/
theorem differentiableOn_laurentRegularPart (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    DifferentiableOn ℂ (laurentRegularPart A₀ A₁ ζ) (Metric.ball ζ r) := by
  have h := (hasLaurentSeriesOnAnnulus_resolventAt hr hsub).differentiableOn_laurentPosPart
  rwa [Metric.eball_ofReal] at h

/-- Local Laurent decomposition $R(z) = R_{\zeta, \mathrm{sg}}(z) + R_{\zeta, \mathrm{rg}}(z)$ on
$B(\zeta, r) \setminus \{\zeta\}$. -/
theorem resolventAt_eq_laurentSingularPart_add_laurentRegularPart (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {z : ℂ} (hz : z ∈ Metric.ball ζ r \ {ζ}) :
    resolventAt A₀ A₁ z = laurentSingularPart A₀ A₁ ζ z + laurentRegularPart A₀ A₁ ζ z := by
  have hz' : z ∈ Metric.eball ζ (ENNReal.ofReal r) \ Metric.closedBall ζ 0 := by
    simpa [Metric.eball_ofReal, Metric.closedBall_zero] using hz
  rw [(hasLaurentSeriesOnAnnulus_resolventAt hr hsub).eq_laurentPosPart_add_laurentNegPart hz',
    add_comm]; rfl

/-- Entire-function decay $\lim_{k \to \infty} \|R_{\zeta, -(k+1)}\|^{1/(k+1)} = 0$. -/
theorem tendsto_norm_laurentCoeff_neg_rpow (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    Tendsto (fun k : ℕ =>
      ‖laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))‖ ^ ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / 2; have hη : 0 < η := half_pos hε
  let w : ℂ := ζ + (η : ℝ)
  have hw_ne : w ≠ ζ := by dsimp [w]; simp [hη.ne']
  have htend := (hasSum_laurentSingularPart hr hsub hw_ne).summable.tendsto_atTop_zero.norm
  rw [norm_zero] at htend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul, norm_zpow,
    show w - ζ = (η : ℝ) by simp [w], Complex.norm_real, Real.norm_of_nonneg hη.le,
    zpow_neg, ← Nat.cast_one, ← Nat.cast_add, zpow_natCast] at h1
  push_cast at h1
  have hle : ‖laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))‖ ≤ η ^ (k + 1) := by
    have hηk : (0 : ℝ) < η ^ (k + 1) := pow_pos hη _; nlinarith [inv_mul_cancel₀ hηk.ne']
  have hrpow : ‖laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))‖ ^ ((1 : ℝ) / ((k : ℝ) + 1)) ≤ η := by
    calc
      ‖laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))‖ ^ ((1 : ℝ) / ((k : ℝ) + 1))
          ≤ (η ^ (k + 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) :=
            Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)
      _ = (η ^ ((k : ℝ) + 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
            rw [← Real.rpow_natCast η (k + 1), Nat.cast_add, Nat.cast_one]
      _ = η := by rw [← Real.rpow_mul hη.le, mul_one_div_cancel (by positivity), Real.rpow_one]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact hrpow.trans_lt (half_lt_self hε)

private lemma eventually_norm_laurentCoeff_pos_rpow_le (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {y : ℝ} (hy : 1 / r < y) :
    ∀ᶠ l : ℕ in atTop,
      ‖laurentCoeff A₀ A₁ ζ (l : ℤ)‖ ^ ((1 : ℝ) / (l : ℝ)) ≤ y := by
  have hy_pos : 0 < y := (one_div_pos.mpr hr).trans hy
  let ρ : ℝ := y⁻¹; have hρ_pos : 0 < ρ := inv_pos.mpr hy_pos
  have hρ_lt : ρ < r := by simpa [ρ] using inv_strictAnti₀ (one_div_pos.mpr hr) hy
  have hsumm := (hasLaurentSeriesOnAnnulus_resolventAt hr hsub).summable_norm_mul_pow hρ_pos
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ_pos.le).mpr hρ_lt)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsumm.tendsto_atTop_zero 1 zero_lt_one
  rw [eventually_atTop]; refine ⟨max N 1, fun l hl => ?_⟩
  have h1 := hN l ((le_max_left N 1).trans hl)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ_pos.le _))]
    at h1
  have hle : ‖laurentCoeff A₀ A₁ ζ (l : ℤ)‖ ≤ y ^ l := by
    have hρl : 0 < ρ ^ l := pow_pos hρ_pos l
    have hmul : ‖laurentCoeff A₀ A₁ ζ (l : ℤ)‖ ≤ (ρ ^ l)⁻¹ := by nlinarith [mul_inv_cancel₀ hρl.ne']
    simpa [ρ, inv_pow, inv_inv] using hmul
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    ‖laurentCoeff A₀ A₁ ζ (l : ℤ)‖ ^ ((1 : ℝ) / (l : ℝ))
        ≤ (y ^ l) ^ ((1 : ℝ) / (l : ℝ)) := Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)
    _ = (y ^ (l : ℝ)) ^ ((1 : ℝ) / (l : ℝ)) := by rw [Real.rpow_natCast]
    _ = y := by rw [← Real.rpow_mul hy_pos.le, mul_one_div_cancel hl_pos.ne', Real.rpow_one]

/-- Cauchy-Hadamard radius bound $\limsup_{\ell \to \infty} \|R_{\zeta, \ell}\|^{1/\ell} \le 1/r$.
-/
theorem limsup_norm_laurentCoeff_pos_rpow_le (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    Filter.limsup (fun l : ℕ =>
      ‖laurentCoeff A₀ A₁ ζ (l : ℤ)‖ ^ ((1 : ℝ) / (l : ℝ))) atTop ≤ 1 / r :=
  le_of_forall_gt_imp_ge_of_dense fun _ hy =>
    Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (eventually_norm_laurentCoeff_pos_rpow_le hr hsub hy)

/-- Left fundamental system of equations:
$R_{\zeta, j-1} A_1 + R_{\zeta, j} A_{\zeta, 0} = \delta_{0, j} I_X$ for all $j \in \mathbb{Z}$. -/
theorem left_fundamental_eq (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (j : ℤ) :
    (laurentCoeff A₀ A₁ ζ (j - 1)).comp A₁ +
      (laurentCoeff A₀ A₁ ζ j).comp (shiftedPencil A₀ A₁ ζ) =
      if j = 0 then (1 : X →L[ℂ] X) else 0 := by
  have hser := hasLaurentSeriesOnAnnulus_resolventAt hr hsub
  let postA₁ : (Y →L[ℂ] X) →L[ℂ] (X →L[ℂ] X) := (ContinuousLinearMap.compL ℂ X Y X).flip A₁
  let postA₀ : (Y →L[ℂ] X) →L[ℂ] (X →L[ℂ] X) :=
    (ContinuousLinearMap.compL ℂ X Y X).flip (shiftedPencil A₀ A₁ ζ)
  have hser₁ : TauCeti.HasLaurentSeriesOnAnnulus
      (fun z => ((z - ζ) • resolventAt A₀ A₁ z).comp A₁)
      (fun n => (laurentCoeff A₀ A₁ ζ (n - 1)).comp A₁) ζ 0 (ENNReal.ofReal r) := by
    refine ⟨hser.r_nonneg, hser.r_lt, fun {z} hz => ?_⟩
    have hzc : z - ζ ≠ 0 := sub_ne_zero.mpr (by simpa [Metric.closedBall_zero] using hz.2)
    have hs := ((hser.hasSum hz).const_smul (z - ζ)).map postA₁ postA₁.continuous
    rw [← (Equiv.subRight (1 : ℤ)).hasSum_iff] at hs
    refine hs.congr_fun fun n => ?_; ext x
    simp only [Function.comp_def, Equiv.subRight_apply, postA₁, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_smul, ← zpow_one_add₀ hzc]
    congr 2; ring
  have hser₀ : TauCeti.HasLaurentSeriesOnAnnulus
      (fun z => (resolventAt A₀ A₁ z).comp (shiftedPencil A₀ A₁ ζ))
      (fun n => (laurentCoeff A₀ A₁ ζ n).comp (shiftedPencil A₀ A₁ ζ)) ζ 0 (ENNReal.ofReal r) :=
    ⟨hser.r_nonneg, hser.r_lt, fun {z} hz =>
      ((hser.hasSum hz).map postA₀ postA₀.continuous).congr_fun fun n => by ext x; simp [postA₀]⟩
  have hconst := TauCeti.HasLaurentSeriesOnAnnulus.sub_zpow_smul (1 : X →L[ℂ] X) ζ 0
    le_rfl hser.r_lt
  refine congrFun (((hser₁.add hser₀).congr fun {z} hz => ?_).coeff_unique hconst) j
  have hz' : z ∈ Metric.ball ζ r \ {ζ} := by
    simpa [Metric.eball_ofReal, Metric.closedBall_zero] using hz
  have hlin : ((z - ζ) • resolventAt A₀ A₁ z).comp A₁ +
      (resolventAt A₀ A₁ z).comp (shiftedPencil A₀ A₁ ζ) =
      (resolventAt A₀ A₁ z).comp (linearPencil A₀ A₁ z) := by
    rw [linearPencil_eq_shifted A₀ A₁ ζ z]; ext x; simp [add_comm]
  rw [hlin, resolventAt_mul_linearPencil (hsub hz'), zpow_zero, one_smul]

/-- Right fundamental system of equations:
$A_1 R_{\zeta, j-1} + A_{\zeta, 0} R_{\zeta, j} = \delta_{0, j} I_Y$ for all $j \in \mathbb{Z}$. -/
theorem right_fundamental_eq [CompleteSpace Y] (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (j : ℤ) :
    A₁.comp (laurentCoeff A₀ A₁ ζ (j - 1)) +
      (shiftedPencil A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ ζ j) =
      if j = 0 then (1 : Y →L[ℂ] Y) else 0 := by
  have hser := hasLaurentSeriesOnAnnulus_resolventAt hr hsub
  let preA₁ : (Y →L[ℂ] X) →L[ℂ] (Y →L[ℂ] Y) := ContinuousLinearMap.compL ℂ Y X Y A₁
  let preA₀ : (Y →L[ℂ] X) →L[ℂ] (Y →L[ℂ] Y) :=
    ContinuousLinearMap.compL ℂ Y X Y (shiftedPencil A₀ A₁ ζ)
  have hser₁ : TauCeti.HasLaurentSeriesOnAnnulus
      (fun z => A₁.comp ((z - ζ) • resolventAt A₀ A₁ z))
      (fun n => A₁.comp (laurentCoeff A₀ A₁ ζ (n - 1))) ζ 0 (ENNReal.ofReal r) := by
    refine ⟨hser.r_nonneg, hser.r_lt, fun {z} hz => ?_⟩
    have hzc : z - ζ ≠ 0 := sub_ne_zero.mpr (by simpa [Metric.closedBall_zero] using hz.2)
    have hs := ((hser.hasSum hz).const_smul (z - ζ)).map preA₁ preA₁.continuous
    rw [← (Equiv.subRight (1 : ℤ)).hasSum_iff] at hs
    refine hs.congr_fun fun n => ?_; ext y
    simp only [Function.comp_def, Equiv.subRight_apply, preA₁, ContinuousLinearMap.compL_apply,
      smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul, ← zpow_one_add₀ hzc]
    congr 2; ring
  have hser₀ : TauCeti.HasLaurentSeriesOnAnnulus
      (fun z => (shiftedPencil A₀ A₁ ζ).comp (resolventAt A₀ A₁ z))
      (fun n => (shiftedPencil A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ ζ n)) ζ 0 (ENNReal.ofReal r) :=
    ⟨hser.r_nonneg, hser.r_lt, fun {z} hz =>
      ((hser.hasSum hz).map preA₀ preA₀.continuous).congr_fun fun n => by ext y; simp [preA₀]⟩
  have hconst := TauCeti.HasLaurentSeriesOnAnnulus.sub_zpow_smul (1 : Y →L[ℂ] Y) ζ 0
    le_rfl hser.r_lt
  refine congrFun (((hser₁.add hser₀).congr fun {z} hz => ?_).coeff_unique hconst) j
  have hz' : z ∈ Metric.ball ζ r \ {ζ} := by
    simpa [Metric.eball_ofReal, Metric.closedBall_zero] using hz
  have hlin : A₁.comp ((z - ζ) • resolventAt A₀ A₁ z) +
      (shiftedPencil A₀ A₁ ζ).comp (resolventAt A₀ A₁ z) =
      (linearPencil A₀ A₁ z).comp (resolventAt A₀ A₁ z) := by
    rw [linearPencil_eq_shifted A₀ A₁ ζ z]; ext y; simp [add_comm]
  rw [hlin, linearPencil_mul_resolventAt (hsub hz'), zpow_zero, one_smul]

private lemma clm_apply_circleIntegral
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (Metric.sphere c R)) :
    T (∮ z in C(c, R), f z) = ∮ z in C(c, R), T (f z) := by
  simp only [circleIntegral]
  have hlin : (fun θ : ℝ => deriv (circleMap c R) θ • T (f (circleMap c R θ))) =
      fun θ => T (deriv (circleMap c R) θ • f (circleMap c R θ)) :=
    funext fun θ => (T.map_smul _ _).symm
  have hcont_d : Continuous (deriv (circleMap c R)) := by
    have hfn : deriv (circleMap c R) = fun θ => circleMap 0 R θ * I := funext (deriv_circleMap c R)
    rw [hfn]; exact (continuous_circleMap 0 R).mul continuous_const
  have hint : IntervalIntegrable
      (fun θ : ℝ => deriv (circleMap c R) θ • f (circleMap c R θ))
      MeasureTheory.volume 0 (2 * π) :=
    (hcont_d.continuousOn.smul
      (hf.comp (continuous_circleMap c R).continuousOn fun θ _ =>
        circleMap_mem_sphere c hR θ)).intervalIntegrable
  rw [hlin]
  exact ((T.restrictScalars ℝ).intervalIntegral_comp_comm hint).symm

private lemma circleLaurentCoeff_neg_one_resolventAt_sub_inv (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {w : ℂ} (hw : w ∈ Metric.ball ζ r \ {ζ}) :
    TauCeti.circleLaurentCoeff
      (fun z => (-(z - w)⁻¹) • resolventAt A₀ A₁ z + (z - w)⁻¹ • resolventAt A₀ A₁ w)
      ζ (dist w ζ / 2) (-1) = laurentSingularPart A₀ A₁ ζ w := by
  have hw_dist : 0 < dist w ζ := dist_pos.mpr hw.2
  have hw_lt : dist w ζ < r := by simpa [Metric.mem_ball] using hw.1
  let ρ : ℝ := dist w ζ / 2
  have hρ_pos : 0 < ρ := half_pos hw_dist
  have hρ_lt_w : ρ < dist w ζ := half_lt_self hw_dist
  have hdiff_R : DifferentiableOn ℂ (resolventAt A₀ A₁)
      (Metric.eball ζ (ENNReal.ofReal r) \ Metric.closedBall ζ 0) := by
    rw [Metric.eball_ofReal, Metric.closedBall_zero]
    exact (differentiableOn_resolventAt A₀ A₁).mono hsub
  have hcont_R : ContinuousOn (resolventAt A₀ A₁) (Metric.sphere ζ ρ) :=
    hdiff_R.continuousOn.mono (TauCeti.sphere_subset_eball_sdiff_closedBall hρ_pos
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ_pos.le).mpr (hρ_lt_w.trans hw_lt)))
  have hint_R : CircleIntegrable (resolventAt A₀ A₁) ζ ρ := hcont_R.circleIntegrable hρ_pos.le
  have hneg := TauCeti.hasSum_circleLaurentCoeff_neg_add_one hρ_pos hint_R hρ_lt_w
  have hsg_eq : -((2 * π * I : ℂ)⁻¹ • ∮ z in C(ζ, ρ), (z - w)⁻¹ • resolventAt A₀ A₁ z) =
      laurentSingularPart A₀ A₁ ζ w :=
    (hneg.congr_fun fun n => by
      rw [← laurentCoeff_eq_circleLaurentCoeff hr hsub hρ_pos (hρ_lt_w.trans hw_lt)]).unique
      (hasSum_laurentSingularPart hr hsub hw.2)
  have h3 : TauCeti.circleLaurentCoeff (fun z => (z - w)⁻¹ • resolventAt A₀ A₁ w) ζ ρ (-1) = 0 := by
    refine circleLaurentCoeff_neg_one_eq_zero_of_differentiableOn_ball hρ_pos hρ_lt_w fun z hz => ?_
    have hzw' : z - w ≠ 0 := fun heq => by
      have hdist : dist w ζ ≤ dist w z + dist z ζ := dist_triangle w z ζ
      have hwz : dist w z = 0 := by simp [sub_eq_zero.mp heq]
      rw [hwz, zero_add] at hdist; linarith [Metric.mem_ball.mp hz]
    have hsub_diff : DifferentiableAt ℂ (fun x : ℂ => x - w) z :=
      (differentiableAt_id : DifferentiableAt ℂ (fun x : ℂ => x) z).sub_const w
    have hinv_diff : DifferentiableAt ℂ (fun x : ℂ => (x - w)⁻¹) z := hsub_diff.inv hzw'
    exact (DifferentiableAt.smul_const (𝕜 := ℂ) (F := Y →L[ℂ] X)
      hinv_diff (resolventAt A₀ A₁ w)).differentiableWithinAt
  have h4 : TauCeti.circleLaurentCoeff (fun z => (-(z - w)⁻¹) • resolventAt A₀ A₁ z) ζ ρ (-1) =
      laurentSingularPart A₀ A₁ ζ w := by
    have hint_eq : (∮ z in C(ζ, ρ), (z - ζ) ^ (-(-1 : ℤ) - 1) •
        (-(z - w)⁻¹) • resolventAt A₀ A₁ z) =
        ∮ z in C(ζ, ρ), -((z - w)⁻¹ • resolventAt A₀ A₁ z) :=
      circleIntegral.integral_congr hρ_pos.le fun z _ => by ext y; simp
    rw [← hsg_eq, TauCeti.circleLaurentCoeff_def, ← smul_neg, hint_eq]
    simp only [circleIntegral, intervalIntegral.integral_neg, smul_neg]
  have hcont : ContinuousOn (fun z => (z - w)⁻¹) (Metric.sphere ζ ρ) := fun z hz => by
    have hzw : z - w ≠ 0 := fun heq => by rw [Metric.mem_sphere, sub_eq_zero.mp heq] at hz; linarith
    have hcont_sub : ContinuousAt (fun x : ℂ => (x - w)⁻¹) z :=
      ContinuousAt.inv₀ (G₀ := ℂ)
        ((continuousAt_id : ContinuousAt (fun x : ℂ => x) z).sub
          (continuousAt_const : ContinuousAt (fun _ : ℂ => w) z)) hzw
    exact hcont_sub.continuousWithinAt
  have hint1 : CircleIntegrable (fun z => (-(z - w)⁻¹) • resolventAt A₀ A₁ z) ζ ρ :=
    ((hcont.neg : ContinuousOn (fun z : ℂ => -(z - w)⁻¹) (Metric.sphere ζ ρ)).smul
      hcont_R).circleIntegrable hρ_pos.le
  have hint2 : CircleIntegrable (fun z => (z - w)⁻¹ • resolventAt A₀ A₁ w) ζ ρ :=
    (hcont.smul (continuousOn_const : ContinuousOn (fun _ : ℂ => resolventAt A₀ A₁ w)
      (Metric.sphere ζ ρ))).circleIntegrable hρ_pos.le
  rw [TauCeti.circleLaurentCoeff_add hint1 hint2 (-1), h4, h3, add_zero]

/-- Key resolvent-kernel identity $R_{\zeta, -1} A_1 R(w) = R_{\zeta, \mathrm{sg}}(w)$ on
$B(\zeta, r) \setminus \{\zeta\}$. -/
theorem laurentCoeff_neg_one_mul_A₁_mul_resolventAt (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {w : ℂ} (hw : w ∈ Metric.ball ζ r \ {ζ}) :
    (laurentCoeff A₀ A₁ ζ (-1)).comp (A₁.comp (resolventAt A₀ A₁ w)) =
      laurentSingularPart A₀ A₁ ζ w := by
  have hw_dist : 0 < dist w ζ := dist_pos.mpr hw.2
  have hw_lt : dist w ζ < r := by simpa [Metric.mem_ball] using hw.1
  let ρ : ℝ := dist w ζ / 2
  have hρ_pos : 0 < ρ := half_pos hw_dist
  have hρ_lt_r : ρ < r := (half_lt_self hw_dist).trans hw_lt
  have hcont_R : ContinuousOn (resolventAt A₀ A₁) (Metric.sphere ζ ρ) := by
    have hdiff : DifferentiableOn ℂ (resolventAt A₀ A₁)
        (Metric.eball ζ (ENNReal.ofReal r) \ Metric.closedBall ζ 0) := by
      rw [Metric.eball_ofReal, Metric.closedBall_zero]
      exact (differentiableOn_resolventAt A₀ A₁).mono hsub
    exact hdiff.continuousOn.mono (TauCeti.sphere_subset_eball_sdiff_closedBall hρ_pos
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ_pos.le).mpr hρ_lt_r))
  let postBw : (Y →L[ℂ] X) →L[ℂ] (Y →L[ℂ] X) :=
    (ContinuousLinearMap.compL ℂ Y Y X).flip (A₁.comp (resolventAt A₀ A₁ w))
  have h1 : (laurentCoeff A₀ A₁ ζ (-1)).comp (A₁.comp (resolventAt A₀ A₁ w)) =
      TauCeti.circleLaurentCoeff
        (fun z => (resolventAt A₀ A₁ z).comp (A₁.comp (resolventAt A₀ A₁ w))) ζ ρ (-1) := by
    have hchange : (laurentCoeff A₀ A₁ ζ (-1)).comp (A₁.comp (resolventAt A₀ A₁ w)) =
        postBw (laurentCoeff A₀ A₁ ζ (-1)) := rfl
    rw [hchange, laurentCoeff_eq_circleLaurentCoeff hr hsub hρ_pos hρ_lt_r (-1),
      TauCeti.circleLaurentCoeff_def, TauCeti.circleLaurentCoeff_def]
    simp only [neg_neg, sub_self, zpow_zero, one_smul, map_smul]
    rw [clm_apply_circleIntegral postBw hρ_pos.le hcont_R]; rfl
  have h2 : EqOn (fun z => (resolventAt A₀ A₁ z).comp (A₁.comp (resolventAt A₀ A₁ w)))
      (fun z => (-(z - w)⁻¹) • resolventAt A₀ A₁ z + (z - w)⁻¹ • resolventAt A₀ A₁ w)
      (Metric.sphere ζ ρ) := fun z hz => by
    have hz_ball : z ∈ Metric.ball ζ r \ {ζ} := by
      simpa [Metric.eball_ofReal, Metric.closedBall_zero] using
        TauCeti.sphere_subset_eball_sdiff_closedBall hρ_pos
          ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ_pos.le).mpr hρ_lt_r) hz
    have hzw : z ≠ w := by
      rintro rfl; rw [Metric.mem_sphere] at hz; dsimp [ρ] at hz; linarith
    have hsub_res := resolventAt_sub_resolventAt (hsub hz_ball) (hsub hw)
    calc
      (resolventAt A₀ A₁ z).comp (A₁.comp (resolventAt A₀ A₁ w))
          = (-(z - w)⁻¹) • (-((z - w) •
              ((resolventAt A₀ A₁ z).comp (A₁.comp (resolventAt A₀ A₁ w))))) := by
            rw [neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hzw),
              one_smul]
      _ = (-(z - w)⁻¹) • (resolventAt A₀ A₁ z - resolventAt A₀ A₁ w) := by rw [← hsub_res]
      _ = (-(z - w)⁻¹) • resolventAt A₀ A₁ z + (z - w)⁻¹ • resolventAt A₀ A₁ w := by
            simp [sub_eq_add_neg]
  rw [h1, TauCeti.circleLaurentCoeff_congr hρ_pos.le h2 (-1),
    circleLaurentCoeff_neg_one_resolventAt_sub_inv hr hsub hw]

/-- Right resolvent-kernel identity $R(w) A_1 R_{\zeta, -1} = R_{\zeta, \mathrm{sg}}(w)$ on
$B(\zeta, r) \setminus \{\zeta\}$. -/
theorem resolventAt_mul_A₁_mul_laurentCoeff_neg_one (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {w : ℂ} (hw : w ∈ Metric.ball ζ r \ {ζ}) :
    ((resolventAt A₀ A₁ w).comp A₁).comp (laurentCoeff A₀ A₁ ζ (-1)) =
      laurentSingularPart A₀ A₁ ζ w := by
  have hw_dist : 0 < dist w ζ := dist_pos.mpr hw.2
  have hw_lt : dist w ζ < r := by simpa [Metric.mem_ball] using hw.1
  let ρ : ℝ := dist w ζ / 2
  have hρ_pos : 0 < ρ := half_pos hw_dist
  have hρ_lt_r : ρ < r := (half_lt_self hw_dist).trans hw_lt
  have hcont_R : ContinuousOn (resolventAt A₀ A₁) (Metric.sphere ζ ρ) := by
    have hdiff : DifferentiableOn ℂ (resolventAt A₀ A₁)
        (Metric.eball ζ (ENNReal.ofReal r) \ Metric.closedBall ζ 0) := by
      rw [Metric.eball_ofReal, Metric.closedBall_zero]
      exact (differentiableOn_resolventAt A₀ A₁).mono hsub
    exact hdiff.continuousOn.mono (TauCeti.sphere_subset_eball_sdiff_closedBall hρ_pos
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ_pos.le).mpr hρ_lt_r))
  let preBw : (Y →L[ℂ] X) →L[ℂ] (Y →L[ℂ] X) :=
    ContinuousLinearMap.compL ℂ Y X X ((resolventAt A₀ A₁ w).comp A₁)
  have h1 : ((resolventAt A₀ A₁ w).comp A₁).comp (laurentCoeff A₀ A₁ ζ (-1)) =
      TauCeti.circleLaurentCoeff
        (fun z => ((resolventAt A₀ A₁ w).comp A₁).comp (resolventAt A₀ A₁ z)) ζ ρ (-1) := by
    have hchange : ((resolventAt A₀ A₁ w).comp A₁).comp (laurentCoeff A₀ A₁ ζ (-1)) =
        preBw (laurentCoeff A₀ A₁ ζ (-1)) := rfl
    rw [hchange, laurentCoeff_eq_circleLaurentCoeff hr hsub hρ_pos hρ_lt_r (-1),
      TauCeti.circleLaurentCoeff_def, TauCeti.circleLaurentCoeff_def]
    simp only [neg_neg, sub_self, zpow_zero, one_smul, map_smul]
    rw [clm_apply_circleIntegral preBw hρ_pos.le hcont_R]; rfl
  have h2 : EqOn (fun z => ((resolventAt A₀ A₁ w).comp A₁).comp (resolventAt A₀ A₁ z))
      (fun z => (-(z - w)⁻¹) • resolventAt A₀ A₁ z + (z - w)⁻¹ • resolventAt A₀ A₁ w)
      (Metric.sphere ζ ρ) := fun z hz => by
    have hz_ball : z ∈ Metric.ball ζ r \ {ζ} := by
      simpa [Metric.eball_ofReal, Metric.closedBall_zero] using
        TauCeti.sphere_subset_eball_sdiff_closedBall hρ_pos
          ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ_pos.le).mpr hρ_lt_r) hz
    have hzw : z ≠ w := by
      rintro rfl; rw [Metric.mem_sphere] at hz; dsimp [ρ] at hz; linarith
    have hsub_res := resolventAt_sub_resolventAt (hsub hw) (hsub hz_ball)
    have hneg_zw : w - z = -(z - w) := by ring
    calc
      ((resolventAt A₀ A₁ w).comp A₁).comp (resolventAt A₀ A₁ z)
          = (resolventAt A₀ A₁ w).comp (A₁.comp (resolventAt A₀ A₁ z)) := by ext y; simp
      _ = (z - w)⁻¹ • (-((w - z) •
            ((resolventAt A₀ A₁ w).comp (A₁.comp (resolventAt A₀ A₁ z))))) := by
          rw [hneg_zw, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hzw),
            one_smul]
      _ = (z - w)⁻¹ • (resolventAt A₀ A₁ w - resolventAt A₀ A₁ z) := by rw [← hsub_res]
      _ = (-(z - w)⁻¹) • resolventAt A₀ A₁ z + (z - w)⁻¹ • resolventAt A₀ A₁ w := by
          rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
  rw [h1, TauCeti.circleLaurentCoeff_congr hρ_pos.le h2 (-1),
    circleLaurentCoeff_neg_one_resolventAt_sub_inv hr hsub hw]

private lemma hasLaurentSeriesOnAnnulus_laurentSingularPart (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    TauCeti.HasLaurentSeriesOnAnnulus (laurentSingularPart A₀ A₁ ζ)
      (fun j : ℤ => if j < 0 then laurentCoeff A₀ A₁ ζ j else 0) ζ 0 (ENNReal.ofReal r) where
  r_nonneg := le_rfl
  r_lt := by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hr
  hasSum {w} hw := by
    have hn : HasSum
        (fun k : ℕ => (w - ζ) ^ (-((k : ℤ) + 1)) •
          (if -((k : ℤ) + 1) < 0 then laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1)) else 0))
        (laurentSingularPart A₀ A₁ ζ w) := by
      refine (hasSum_laurentSingularPart hr hsub
        (by simpa [Metric.closedBall_zero] using hw.2)).congr_fun fun k => ?_
      rw [ite_eq_left (by omega)]
    have hp : HasSum
        (fun n : ℕ => (w - ζ) ^ (n : ℤ) •
          (if (n : ℤ) < 0 then laurentCoeff A₀ A₁ ζ (n : ℤ) else 0)) 0 := by
      simp_rw [ite_eq_right (not_lt_of_ge (Nat.cast_nonneg _)), smul_zero]; exact hasSum_zero
    simpa using HasSum.of_nat_of_neg_add_one
      (f := fun j : ℤ => (w - ζ) ^ j • (if j < 0 then laurentCoeff A₀ A₁ ζ j else 0)) hp hn

/-- Coefficient-level separation: $R_{\zeta, -1} A_1 R_{\zeta, j} = R_{\zeta, j}$ for $j < 0$ and
$0$ for $j \ge 0$. -/
theorem laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (j : ℤ) :
    (laurentCoeff A₀ A₁ ζ (-1)).comp (A₁.comp (laurentCoeff A₀ A₁ ζ j)) =
      if j < 0 then laurentCoeff A₀ A₁ ζ j else 0 := by
  have hser := hasLaurentSeriesOnAnnulus_resolventAt hr hsub
  let pre := ContinuousLinearMap.compL ℂ Y X X ((laurentCoeff A₀ A₁ ζ (-1)).comp A₁)
  have hser_lhs : TauCeti.HasLaurentSeriesOnAnnulus
      (fun w => (laurentCoeff A₀ A₁ ζ (-1)).comp (A₁.comp (resolventAt A₀ A₁ w)))
      (fun n => (laurentCoeff A₀ A₁ ζ (-1)).comp (A₁.comp (laurentCoeff A₀ A₁ ζ n)))
      ζ 0 (ENNReal.ofReal r) :=
    ⟨hser.r_nonneg, hser.r_lt, fun {w} hw =>
      ((hser.hasSum hw).map pre pre.continuous).congr_fun fun n => by ext y; simp [pre]⟩
  exact congrFun ((hser_lhs.congr fun {w} hw => laurentCoeff_neg_one_mul_A₁_mul_resolventAt hr hsub
    (by simpa [Metric.eball_ofReal, Metric.closedBall_zero] using hw)).coeff_unique
    (hasLaurentSeriesOnAnnulus_laurentSingularPart hr hsub)) j

/-- Right coefficient-level separation: $R_{\zeta, j} A_1 R_{\zeta, -1} = R_{\zeta, j}$ for $j < 0$
and $0$ for $j \ge 0$. -/
theorem laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (j : ℤ) :
    ((laurentCoeff A₀ A₁ ζ j).comp A₁).comp (laurentCoeff A₀ A₁ ζ (-1)) =
      if j < 0 then laurentCoeff A₀ A₁ ζ j else 0 := by
  have hser := hasLaurentSeriesOnAnnulus_resolventAt hr hsub
  let post := (ContinuousLinearMap.compL ℂ Y Y X).flip (A₁.comp (laurentCoeff A₀ A₁ ζ (-1)))
  have hser_lhs : TauCeti.HasLaurentSeriesOnAnnulus
      (fun w => ((resolventAt A₀ A₁ w).comp A₁).comp (laurentCoeff A₀ A₁ ζ (-1)))
      (fun n => ((laurentCoeff A₀ A₁ ζ n).comp A₁).comp (laurentCoeff A₀ A₁ ζ (-1)))
      ζ 0 (ENNReal.ofReal r) :=
    ⟨hser.r_nonneg, hser.r_lt, fun {w} hw =>
      ((hser.hasSum hw).map post post.continuous).congr_fun fun n => by ext y; simp [post]⟩
  exact congrFun ((hser_lhs.congr fun {w} hw => resolventAt_mul_A₁_mul_laurentCoeff_neg_one hr hsub
    (by simpa [Metric.eball_ofReal, Metric.closedBall_zero] using hw)).coeff_unique
    (hasLaurentSeriesOnAnnulus_laurentSingularPart hr hsub)) j

end IsolatedPoint

/-! ### Spectral projections and local algebraic properties `(i)–(vii)` -/

/-- Spectral projection $P_\zeta = R_{\zeta, -1} A_1 \in \mathcal{B}(X)$ at $\zeta \in \mathbb{C}$.
-/
noncomputable def projX (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) : X →L[ℂ] X :=
  (laurentCoeff A₀ A₁ ζ (-1)).comp A₁

/-- Complementary spectral projection $P_\zeta^c = I_X - P_\zeta \in \mathcal{B}(X)$ at
$\zeta \in \mathbb{C}$. -/
noncomputable def complProjX (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) : X →L[ℂ] X := 1 - projX A₀ A₁ ζ

/-- Spectral projection $Q_\zeta = A_1 R_{\zeta, -1} \in \mathcal{B}(Y)$ at $\zeta \in \mathbb{C}$.
-/
noncomputable def projY (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) : Y →L[ℂ] Y :=
  A₁.comp (laurentCoeff A₀ A₁ ζ (-1))

/-- Complementary spectral projection $Q_\zeta^c = I_Y - Q_\zeta \in \mathcal{B}(Y)$ at
$\zeta \in \mathbb{C}$. -/
noncomputable def complProjY (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) : Y →L[ℂ] Y := 1 - projY A₀ A₁ ζ

omit [CompleteSpace X] in
/-- Property `(vii)` for $A_1$: $Q_\zeta A_1 = A_1 P_\zeta$. -/
theorem projY_mul_A₁ (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) :
    (projY A₀ A₁ ζ).comp A₁ = A₁.comp (projX A₀ A₁ ζ) := by ext x; simp [projY, projX]

section LocalProperties

variable {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}

/-- Property `(v)`: $P_\zeta^c = R_{\zeta, 0} A_{\zeta, 0}$. -/
theorem complProjX_eq (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    complProjX A₀ A₁ ζ = (laurentCoeff A₀ A₁ ζ 0).comp (shiftedPencil A₀ A₁ ζ) := by
  have h0 := left_fundamental_eq hr hsub 0
  simp only [zero_sub, ↓reduceIte] at h0
  rw [complProjX, projX, ← h0, add_sub_cancel_left]

/-- Property `(v)`: $Q_\zeta^c = A_{\zeta, 0} R_{\zeta, 0}$. -/
theorem complProjY_eq [CompleteSpace Y] (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    complProjY A₀ A₁ ζ = (shiftedPencil A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ ζ 0) := by
  have h0 := right_fundamental_eq hr hsub 0
  simp only [zero_sub, ↓reduceIte] at h0
  rw [complProjY, projY, ← h0, add_sub_cancel_left]

/-- Property `(v)`: $P_\zeta$ is idempotent ($P_\zeta^2 = P_\zeta$). -/
theorem projX_mul_self (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    projX A₀ A₁ ζ * projX A₀ A₁ ζ = projX A₀ A₁ ζ := by
  have hneg := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (-1)
  simp only [show (-1 : ℤ) < 0 by decide, ↓reduceIte] at hneg
  ext x; simpa [projX] using DFunLike.congr_fun hneg (A₁ x)

/-- Property `(v)`: $Q_\zeta$ is idempotent ($Q_\zeta^2 = Q_\zeta$). -/
theorem projY_mul_self (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    projY A₀ A₁ ζ * projY A₀ A₁ ζ = projY A₀ A₁ ζ := by
  have hneg := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (-1)
  simp only [show (-1 : ℤ) < 0 by decide, ↓reduceIte] at hneg
  ext y; simpa [projY] using congrArg A₁ (DFunLike.congr_fun hneg y)

theorem complProjX_mul_self (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    complProjX A₀ A₁ ζ * complProjX A₀ A₁ ζ = complProjX A₀ A₁ ζ := by
  simp only [complProjX, sub_mul, mul_sub, one_mul, mul_one, projX_mul_self hr hsub]; abel

theorem complProjY_mul_self (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    complProjY A₀ A₁ ζ * complProjY A₀ A₁ ζ = complProjY A₀ A₁ ζ := by
  simp only [complProjY, sub_mul, mul_sub, one_mul, mul_one, projY_mul_self hr hsub]; abel

/-- Property `(vi)` (singular part): $P_\zeta R_{\zeta, -(k+1)} Q_\zeta = R_{\zeta, -(k+1)}$. -/
theorem projX_mul_laurentCoeff_neg_mul_projY (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (k : ℕ) :
    (projX A₀ A₁ ζ).comp
      ((laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))).comp (projY A₀ A₁ ζ)) =
      laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1)) := by
  have hl := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (-((k : ℤ) + 1))
  have hr' := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-((k : ℤ) + 1))
  rw [ite_eq_left (by omega)] at hl hr'
  calc
    (projX A₀ A₁ ζ).comp ((laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))).comp (projY A₀ A₁ ζ))
        = ((laurentCoeff A₀ A₁ ζ (-1)).comp
            (A₁.comp (laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))))).comp (projY A₀ A₁ ζ) := by
          ext y; simp [projX]
    _ = ((laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))).comp A₁).comp (laurentCoeff A₀ A₁ ζ (-1)) := by
          rw [hl]; ext y; simp [projY]
    _ = laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1)) := hr'

/-- Property `(vi)` (regular part): $P_\zeta^c R_{\zeta, \ell} Q_\zeta^c = R_{\zeta, \ell}$. -/
theorem complProjX_mul_laurentCoeff_pos_mul_complProjY (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (l : ℕ) :
    (complProjX A₀ A₁ ζ).comp ((laurentCoeff A₀ A₁ ζ (l : ℤ)).comp (complProjY A₀ A₁ ζ)) =
      laurentCoeff A₀ A₁ ζ (l : ℤ) := by
  have hl := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (l : ℤ)
  have hr' := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (l : ℤ)
  rw [ite_eq_right (not_lt_of_ge (Nat.cast_nonneg l))] at hl hr'
  ext y
  have hQy : laurentCoeff A₀ A₁ ζ (l : ℤ) (projY A₀ A₁ ζ y) = 0 := by
    simpa [projY] using DFunLike.congr_fun hr' y
  have hPy : projX A₀ A₁ ζ (laurentCoeff A₀ A₁ ζ (l : ℤ) y) = 0 := by
    simpa [projX] using DFunLike.congr_fun hl y
  simp [complProjX, complProjY, hQy, hPy]

/-- Property `(iii)`: $R_{\zeta, -(k+1)} = (-1)^k (R_{\zeta, -1} A_{\zeta, 0})^k R_{\zeta, -1}$.
-/
theorem laurentCoeff_neg_eq_pow (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (k : ℕ) :
    laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1)) =
      (-1 : ℂ) ^ k •
        (((laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)) ^ k).comp
          (laurentCoeff A₀ A₁ ζ (-1)) := by
  induction k with
  | zero => ext y; simp
  | succ k ih =>
    have hstep := left_fundamental_eq hr hsub (-((k : ℤ) + 1))
    rw [ite_eq_right (by omega),
      show -((k : ℤ) + 1) - 1 = -(((k + 1 : ℕ) : ℤ) + 1) by push_cast; ring] at hstep
    have hmul : (laurentCoeff A₀ A₁ ζ (-(((k + 1 : ℕ) : ℤ) + 1))).comp A₁ =
        -((laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))).comp (shiftedPencil A₀ A₁ ζ)) :=
      eq_neg_of_add_eq_zero_left hstep
    have hproj : ((laurentCoeff A₀ A₁ ζ (-(((k + 1 : ℕ) : ℤ) + 1))).comp A₁).comp
        (laurentCoeff A₀ A₁ ζ (-1)) = laurentCoeff A₀ A₁ ζ (-(((k + 1 : ℕ) : ℤ) + 1)) := by
      have h := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-(((k + 1 : ℕ) : ℤ) + 1))
      rwa [ite_eq_left (by omega)] at h
    rw [← hproj, hmul]
    ext y
    have h1 := DFunLike.congr_fun ih ((shiftedPencil A₀ A₁ ζ) ((laurentCoeff A₀ A₁ ζ (-1)) y))
    simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply] at h1 ⊢
    rw [h1, ← smul_neg, pow_succ, mul_smul]
    congr 1; simp [pow_succ, mul_apply_eq_comp]

/-- Property `(iv)`: $R_{\zeta, \ell} = (-1)^\ell (R_{\zeta, 0} A_1)^\ell R_{\zeta, 0}$. -/
theorem laurentCoeff_pos_eq_pow [CompleteSpace Y] (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (l : ℕ) :
    laurentCoeff A₀ A₁ ζ (l : ℤ) =
      (-1 : ℂ) ^ l •
        (((laurentCoeff A₀ A₁ ζ 0).comp A₁) ^ l).comp (laurentCoeff A₀ A₁ ζ 0) := by
  induction l with
  | zero => ext y; simp
  | succ l ih =>
    have hstep := left_fundamental_eq hr hsub ((l : ℤ) + 1)
    rw [ite_eq_right (by omega), add_sub_cancel_right] at hstep
    have hmul : (laurentCoeff A₀ A₁ ζ ((l + 1 : ℕ) : ℤ)).comp (shiftedPencil A₀ A₁ ζ) =
        -((laurentCoeff A₀ A₁ ζ (l : ℤ)).comp A₁) := by
      push_cast; exact eq_neg_of_add_eq_zero_right hstep
    have hQ : (laurentCoeff A₀ A₁ ζ ((l + 1 : ℕ) : ℤ)).comp (complProjY A₀ A₁ ζ) =
        laurentCoeff A₀ A₁ ζ ((l + 1 : ℕ) : ℤ) := by
      have hr' := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub ((l + 1 : ℕ) : ℤ)
      rw [ite_eq_right (not_lt_of_ge (Nat.cast_nonneg _))] at hr'
      ext y
      have hQy : laurentCoeff A₀ A₁ ζ ((l + 1 : ℕ) : ℤ) (projY A₀ A₁ ζ y) = 0 := by
        simpa [projY] using DFunLike.congr_fun hr' y
      simp only [complProjY, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
        map_sub, hQy, sub_zero]
    rw [← hQ, complProjY_eq hr hsub]
    have hassoc : (laurentCoeff A₀ A₁ ζ ((l + 1 : ℕ) : ℤ)).comp
        ((shiftedPencil A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ ζ 0)) =
        ((laurentCoeff A₀ A₁ ζ ((l + 1 : ℕ) : ℤ)).comp (shiftedPencil A₀ A₁ ζ)).comp
          (laurentCoeff A₀ A₁ ζ 0) := by ext y; simp
    rw [hassoc, hmul]
    ext y
    have h1 := DFunLike.congr_fun ih (A₁ ((laurentCoeff A₀ A₁ ζ 0) y))
    simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply] at h1 ⊢
    rw [h1, ← smul_neg, pow_succ, mul_smul]
    congr 1; simp [pow_succ, mul_apply_eq_comp]
/-- Quasinilpotence of the propagating operator $R_{\zeta, -1} A_{\zeta, 0} \in \mathcal{B}(X)$.
-/
theorem isQuasinilpotent_laurentCoeff_neg_one_mul_shifted (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    IsQuasinilpotent ((laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)) := by
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  rw [isQuasinilpotent_iff_tendsto_norm_pow_rpow]
  have hC : 0 < max ‖shiftedPencil A₀ A₁ ζ‖ 1 := by positivity
  let b : ℕ → ℝ := fun n =>
    ‖laurentCoeff A₀ A₁ ζ (-((n - 1 : ℕ) + 1 : ℤ))‖ ^ ((1 : ℝ) / (((n - 1 : ℕ) : ℝ) + 1)) *
      (max ‖shiftedPencil A₀ A₁ ζ‖ 1) ^ (n : ℝ)⁻¹
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => b (k + 1)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun n : ℕ => (max ‖shiftedPencil A₀ A₁ ζ‖ 1) ^ (n : ℝ)⁻¹)
          atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          ((Real.continuous_const_rpow hC.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
            tendsto_inv_atTop_nhds_zero_nat
      simpa [b] using (tendsto_norm_laurentCoeff_neg_rpow hr hsub).mul
        ((tendsto_add_atTop_iff_nat 1).mpr hconst)
    exact (tendsto_add_atTop_iff_nat 1).mp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb_tend
    (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hpow : N ^ (k + 1) =
      (-1 : ℂ) ^ k • (laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))).comp (shiftedPencil A₀ A₁ ζ) := by
    rw [laurentCoeff_neg_eq_pow hr hsub k]; ext x
    simp [N, pow_succ, mul_apply_eq_comp, smul_smul, ← mul_pow]
  have hnorm : ‖N ^ (k + 1)‖ ≤
      ‖laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))‖ * max ‖shiftedPencil A₀ A₁ ζ‖ 1 := by
    rw [hpow, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
  calc
    ‖N ^ (k + 1)‖ ^ ((k + 1 : ℕ) : ℝ)⁻¹
        ≤ (‖laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))‖ * max ‖shiftedPencil A₀ A₁ ζ‖ 1) ^
            ((k + 1 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity)
    _ = b (k + 1) := by
          dsimp [b]; rw [Real.mul_rpow (norm_nonneg _) hC.le, one_div, Nat.cast_add, Nat.cast_one]
/-- Property `(i)`: closed-form representation
$R_{\zeta, \mathrm{sg}}(z) = [(z - \zeta) I_X + R_{\zeta, -1} A_{\zeta, 0}]^{-1} R_{\zeta, -1}$
for $z \ne \zeta$. -/
theorem laurentSingularPart_eq_inverse_mul (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {z : ℂ} (hz : z ≠ ζ) :
    laurentSingularPart A₀ A₁ ζ z =
      (Ring.inverse ((z - ζ) • (1 : X →L[ℂ] X) +
        (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ))).comp
          (laurentCoeff A₀ A₁ ζ (-1)) := by
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  have hzc : z - ζ ≠ 0 := sub_ne_zero.mpr hz
  have hunit : IsUnit ((z - ζ) • (1 : X →L[ℂ] X) + N) := by
    have hu := (isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub).isUnit_sub_smul
      (neg_ne_zero.mpr hzc)
    rwa [Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add, add_comm] at hu
  let pre := ContinuousLinearMap.compL ℂ Y X X ((z - ζ) • (1 : X →L[ℂ] X) + N)
  let f : ℕ → (Y →L[ℂ] X) := fun k =>
    (z - ζ) ^ (-((k : ℤ) + 1)) • laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))
  let g : ℕ → (Y →L[ℂ] X) := fun k =>
    (z - ζ) ^ (-(k : ℤ)) • laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))
  have hg0 : g 0 = laurentCoeff A₀ A₁ ζ (-1) := by simp [g]
  have hg_eq : ∀ k : ℕ, g k = (z - ζ) • f k := fun k => by
    dsimp [f, g]; rw [smul_smul, ← zpow_one_add₀ hzc]; congr 2; ring
  have hsum_lhs : HasSum (fun k : ℕ => pre (f k)) (pre (laurentSingularPart A₀ A₁ ζ z)) :=
    (hasSum_laurentSingularPart hr hsub hz).map pre pre.continuous
  have hterm : ∀ k : ℕ, pre (f k) = g k - g (k + 1) := fun k => by
    have hstep_N : N.comp (laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))) =
        -laurentCoeff A₀ A₁ ζ (-(((k + 1 : ℕ) : ℤ) + 1)) := by
      rw [laurentCoeff_neg_eq_pow hr hsub k, laurentCoeff_neg_eq_pow hr hsub (k + 1)]; ext x
      simp only [N, ContinuousLinearMap.comp_apply, smul_apply, neg_apply, pow_succ',
        mul_apply_eq_comp]
      rw [map_smul, ← smul_neg, mul_smul]; simp
    ext y
    have h1 : N ((laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))) y) =
        -(laurentCoeff A₀ A₁ ζ (-(((k + 1 : ℕ) : ℤ) + 1))) y := DFunLike.congr_fun hstep_N y
    simp only [f, g, pre, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, one_apply_eq_self, sub_apply, map_smul]
    rw [smul_add, smul_smul, mul_comm ((z - ζ) ^ _), ← zpow_one_add₀ hzc,
      show (1 : ℤ) + -((k : ℤ) + 1) = -(k : ℤ) by ring, h1, smul_neg, ← sub_eq_add_neg]; rfl
  have hpartial : ∀ K : ℕ, ∑ k ∈ Finset.range K, pre (f k) = g 0 - g K := fun K => by
    simp_rw [hterm]; exact Finset.sum_range_sub' g K
  have hsum_nat : Tendsto (fun K : ℕ => laurentCoeff A₀ A₁ ζ (-1) - g K) atTop
      (𝓝 (pre (laurentSingularPart A₀ A₁ ζ z))) := by
    rw [← hg0]; simpa only [hpartial] using hsum_lhs.tendsto_sum_nat
  have htend_g : Tendsto g atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := z - ζ)).smul
      (hasSum_laurentSingularPart hr hsub hz).summable.tendsto_atTop_zero
    rw [smul_zero] at h1; exact h1.congr fun k => (hg_eq k).symm
  have hlim : pre (laurentSingularPart A₀ A₁ ζ z) = laurentCoeff A₀ A₁ ζ (-1) :=
    tendsto_nhds_unique hsum_nat (by simpa using tendsto_const_nhds.sub htend_g)
  rcases hunit with ⟨u, hu⟩
  rw [show Ring.inverse ((z - ζ) • (1 : X →L[ℂ] X) + N) = (u⁻¹ : (X →L[ℂ] X)ˣ).val by
    rw [← hu, Ring.inverse_unit]]
  ext y
  have hlu : u.val (laurentSingularPart A₀ A₁ ζ z y) = laurentCoeff A₀ A₁ ζ (-1) y := by
    simpa [pre, hu] using DFunLike.congr_fun hlim y
  calc
    laurentSingularPart A₀ A₁ ζ z y
        = ((u⁻¹ : (X →L[ℂ] X)ˣ).val * u.val) (laurentSingularPart A₀ A₁ ζ z y) := by simp
    _ = (u⁻¹ : (X →L[ℂ] X)ˣ).val (laurentCoeff A₀ A₁ ζ (-1) y) := by rw [← hlu]; rfl
/-- Property `(ii)`: closed-form representation
$R_{\zeta, \mathrm{rg}}(z) = [I_X + (z - \zeta) R_{\zeta, 0} A_1]^{-1} R_{\zeta, 0}$ for
$z \in B(\zeta, r)$. -/
theorem laurentRegularPart_eq_inverse_mul [CompleteSpace Y] (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {z : ℂ} (hz : z ∈ Metric.ball ζ r) :
    laurentRegularPart A₀ A₁ ζ z =
      (Ring.inverse ((1 : X →L[ℂ] X) +
        (z - ζ) • ((laurentCoeff A₀ A₁ ζ 0).comp A₁))).comp
          (laurentCoeff A₀ A₁ ζ 0) := by
  let M : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ 0).comp A₁
  have hrad : gelfandRadius M ≤ 1 / r := by
    refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    have hy_pos : 0 < y := (one_div_pos.mpr hr).trans hy
    have hev : ∀ᶠ l : ℕ in atTop,
        ‖laurentCoeff A₀ A₁ ζ (l : ℤ)‖ ^ ((1 : ℝ) / (l : ℝ)) < y :=
      (eventually_norm_laurentCoeff_pos_rpow_le hr hsub
        (by linarith : 1 / r < (1 / r + y) / 2)).mono fun _ hl => hl.trans_lt (by linarith)
    have hC_pos : 0 < max ‖A₁‖ 1 := by positivity
    let b : ℕ → ℝ := fun n =>
      y ^ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (max ‖A₁‖ 1) ^ (n : ℝ)⁻¹
    have hb_tend : Tendsto b atTop (𝓝 y) := by
      have hexp1 : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun l : ℕ => (l : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 1) := by
          have hsub1 : ∀ l : ℕ, (l : ℝ) / ((l : ℝ) + 1) = 1 - ((l : ℝ) + 1)⁻¹ := fun l => by
            field_simp [show (l : ℝ) + 1 ≠ 0 by positivity]; ring
          simp_rw [hsub1]
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        rw [← tendsto_add_atTop_iff_nat 1]; refine h1.congr fun l => by simp [Nat.cast_add]
      have hp1 : Tendsto (fun n : ℕ => y ^ (((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (y ^ (1 : ℝ))) :=
        ((Real.continuous_const_rpow hy_pos.ne').tendsto 1).comp hexp1
      have hp2 : Tendsto (fun n : ℕ => (max ‖A₁‖ 1) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          ((Real.continuous_const_rpow hC_pos.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
            tendsto_inv_atTop_nhds_zero_nat
      simpa [b] using hp1.mul hp2
    have hM_bound : ∀ᶠ n : ℕ in atTop, ‖M ^ n‖ ^ (n : ℝ)⁻¹ ≤ b n := by
      rw [eventually_atTop] at hev ⊢
      obtain ⟨N, hN⟩ := hev
      refine ⟨max (N + 1) 2, fun n hn => ?_⟩
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
      have hRl : ‖laurentCoeff A₀ A₁ ζ (l : ℤ)‖ ≤ y ^ l := by
        calc
          ‖laurentCoeff A₀ A₁ ζ (l : ℤ)‖
              = (‖laurentCoeff A₀ A₁ ζ (l : ℤ)‖ ^ ((1 : ℝ) / (l : ℝ))) ^ (l : ℝ) := by
                rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hl_pos.ne', Real.rpow_one]
          _ ≤ y ^ (l : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
                (hN l (by omega)).le hl_pos.le
          _ = y ^ l := Real.rpow_natCast y l
      have hpow : M ^ (l + 1) = (-1 : ℂ) ^ l • (laurentCoeff A₀ A₁ ζ (l : ℤ)).comp A₁ := by
        rw [laurentCoeff_pos_eq_pow hr hsub l]; ext x
        simp [M, pow_succ, mul_apply_eq_comp, smul_smul, ← mul_pow]
      have hnorm : ‖M ^ (l + 1)‖ ≤ y ^ l * max ‖A₁‖ 1 := by
        rw [hpow, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hRl (le_max_left _ _) (norm_nonneg _) (pow_nonneg hy_pos.le _))
      calc
        ‖M ^ (l + 1)‖ ^ ((l + 1 : ℕ) : ℝ)⁻¹
            ≤ (y ^ l * max ‖A₁‖ 1) ^ ((l + 1 : ℕ) : ℝ)⁻¹ :=
              Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity)
        _ = (y ^ l) ^ ((l + 1 : ℕ) : ℝ)⁻¹ * (max ‖A₁‖ 1) ^ ((l + 1 : ℕ) : ℝ)⁻¹ :=
              Real.mul_rpow (pow_nonneg hy_pos.le _) hC_pos.le
        _ = b (l + 1) := by
              dsimp [b]; rw [← Real.rpow_natCast y l, ← Real.rpow_mul hy_pos.le, div_eq_mul_inv]
    exact le_of_tendsto_of_tendsto (tendsto_gelfandRadius M) hb_tend hM_bound
  have hunit : IsUnit ((1 : X →L[ℂ] X) + (z - ζ) • M) := by
    have hlt_one : gelfandRadius (-(z - ζ) • M) < 1 := by
      rw [gelfandRadius_smul, norm_neg]
      have hdist : ‖z - ζ‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc
        ‖z - ζ‖ * gelfandRadius M ≤ ‖z - ζ‖ * (1 / r) :=
          mul_le_mul_of_nonneg_left hrad (norm_nonneg _)
        _ < r * (1 / r) := mul_lt_mul_of_pos_right hdist (one_div_pos.mpr hr)
        _ = 1 := mul_one_div_cancel hr.ne'
    have hu := isUnit_one_sub_of_gelfandRadius_lt_one hlt_one
    rwa [neg_smul, sub_neg_eq_add] at hu
  let pre := ContinuousLinearMap.compL ℂ Y X X ((1 : X →L[ℂ] X) + (z - ζ) • M)
  let f : ℕ → (Y →L[ℂ] X) := fun l => (z - ζ) ^ l • laurentCoeff A₀ A₁ ζ l
  have hf0 : f 0 = laurentCoeff A₀ A₁ ζ 0 := by simp [f]
  have hsum_lhs : HasSum (fun l : ℕ => pre (f l)) (pre (laurentRegularPart A₀ A₁ ζ z)) :=
    (hasSum_laurentRegularPart hr hsub hz).map pre pre.continuous
  have hterm : ∀ l : ℕ, pre (f l) = f l - f (l + 1) := fun l => by
    have hstep_M : M.comp (laurentCoeff A₀ A₁ ζ (l : ℤ)) =
        -laurentCoeff A₀ A₁ ζ ((l + 1 : ℕ) : ℤ) := by
      rw [laurentCoeff_pos_eq_pow hr hsub l, laurentCoeff_pos_eq_pow hr hsub (l + 1)]; ext x
      simp only [M, ContinuousLinearMap.comp_apply, smul_apply, neg_apply, pow_succ',
        mul_apply_eq_comp]
      rw [map_smul, ← smul_neg, mul_smul]; simp
    ext y
    have h1 : M ((laurentCoeff A₀ A₁ ζ (l : ℤ)) y) =
        -(laurentCoeff A₀ A₁ ζ ((l + 1 : ℕ) : ℤ)) y := DFunLike.congr_fun hstep_M y
    simp only [f, pre, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, one_apply_eq_self, sub_apply, map_smul, pow_succ']
    rw [smul_add, smul_smul, mul_comm (z - ζ), h1, smul_neg, ← sub_eq_add_neg]
  have hpartial : ∀ L : ℕ, ∑ l ∈ Finset.range L, pre (f l) = f 0 - f L := fun L => by
    simp_rw [hterm]; exact Finset.sum_range_sub' f L
  have hsum_nat : Tendsto (fun L : ℕ => laurentCoeff A₀ A₁ ζ 0 - f L) atTop
      (𝓝 (pre (laurentRegularPart A₀ A₁ ζ z))) := by
    rw [← hf0]; simpa only [hpartial] using hsum_lhs.tendsto_sum_nat
  have htend_rem : Tendsto (fun L : ℕ => laurentCoeff A₀ A₁ ζ 0 - f L) atTop
      (𝓝 (laurentCoeff A₀ A₁ ζ 0)) := by
    simpa using tendsto_const_nhds.sub
      (hasSum_laurentRegularPart hr hsub hz).summable.tendsto_atTop_zero
  have hlim : pre (laurentRegularPart A₀ A₁ ζ z) = laurentCoeff A₀ A₁ ζ 0 :=
    tendsto_nhds_unique hsum_nat htend_rem
  rcases hunit with ⟨u, hu⟩
  rw [show Ring.inverse ((1 : X →L[ℂ] X) + (z - ζ) • M) = (u⁻¹ : (X →L[ℂ] X)ˣ).val by
    rw [← hu, Ring.inverse_unit]]
  ext y
  have hlu : u.val (laurentRegularPart A₀ A₁ ζ z y) = laurentCoeff A₀ A₁ ζ 0 y := by
    simpa [pre, hu] using DFunLike.congr_fun hlim y
  calc
    laurentRegularPart A₀ A₁ ζ z y
        = ((u⁻¹ : (X →L[ℂ] X)ˣ).val * u.val) (laurentRegularPart A₀ A₁ ζ z y) := by simp
    _ = (u⁻¹ : (X →L[ℂ] X)ˣ).val (laurentCoeff A₀ A₁ ζ 0 y) := by rw [← hlu]; rfl

/-- Property `(vii)` for $A_0$: $Q_\zeta A_0 = A_0 P_\zeta$. -/
theorem projY_mul_A₀ [CompleteSpace Y] (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    (projY A₀ A₁ ζ).comp A₀ = A₀.comp (projX A₀ A₁ ζ) := by
  have h0_l := left_fundamental_eq hr hsub 0
  have h0_r := right_fundamental_eq hr hsub 0
  simp only [zero_sub, ↓reduceIte] at h0_l h0_r
  have hshifted : (projY A₀ A₁ ζ).comp (shiftedPencil A₀ A₁ ζ) =
      (shiftedPencil A₀ A₁ ζ).comp (projX A₀ A₁ ζ) := by
    calc
      (projY A₀ A₁ ζ).comp (shiftedPencil A₀ A₁ ζ)
          = (A₁.comp (laurentCoeff A₀ A₁ ζ (-1)) +
              (shiftedPencil A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ ζ 0)).comp
              (shiftedPencil A₀ A₁ ζ) -
            (shiftedPencil A₀ A₁ ζ).comp
              ((laurentCoeff A₀ A₁ ζ 0).comp (shiftedPencil A₀ A₁ ζ)) := by ext x; simp [projY]
      _ = (1 : Y →L[ℂ] Y).comp (shiftedPencil A₀ A₁ ζ) -
            (shiftedPencil A₀ A₁ ζ).comp (1 - projX A₀ A₁ ζ) := by
          rw [h0_r, ← h0_l, projX, add_sub_cancel_left]
      _ = (shiftedPencil A₀ A₁ ζ).comp (projX A₀ A₁ ζ) := by ext x; simp [sub_eq_add_neg]
  have hsubA₀ : A₀ = shiftedPencil A₀ A₁ ζ - ζ • A₁ := by
    simp only [shiftedPencil, linearPencil]; abel
  rw [congrArg (projY A₀ A₁ ζ).comp hsubA₀, congrArg (·.comp (projX A₀ A₁ ζ)) hsubA₀]
  ext x
  have h1 := DFunLike.congr_fun hshifted x
  have h2 := DFunLike.congr_fun (projY_mul_A₁ A₀ A₁ ζ) x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, map_sub, map_smul] at h1 h2 ⊢
  rw [h1, h2]
omit [CompleteSpace X] in
private lemma proj_decomp_of_intertwine {B : X →L[ℂ] Y} {P : X →L[ℂ] X} {Q : Y →L[ℂ] Y}
    (hP : P * P = P) (hint : Q.comp B = B.comp P) :
    B = Q.comp (B.comp P) + (1 - Q).comp (B.comp (1 - P)) := by
  ext x
  have h1 := DFunLike.congr_fun hint x
  have h2 := DFunLike.congr_fun hP x
  have h3 := DFunLike.congr_fun hint (P x)
  simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub,
    mul_apply_eq_comp] at h1 h2 h3 ⊢
  rw [h1, h3, h2]; abel
/-- Property `(vii)` decomposition: $A_0 = Q_\zeta A_0 P_\zeta + Q_\zeta^c A_0 P_\zeta^c$. -/
theorem A₀_eq_proj_decomp [CompleteSpace Y] (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    A₀ = (projY A₀ A₁ ζ).comp (A₀.comp (projX A₀ A₁ ζ)) +
      (complProjY A₀ A₁ ζ).comp (A₀.comp (complProjX A₀ A₁ ζ)) :=
  proj_decomp_of_intertwine (projX_mul_self hr hsub) (projY_mul_A₀ hr hsub)
/-- Property `(vii)` decomposition: $A_1 = Q_\zeta A_1 P_\zeta + Q_\zeta^c A_1 P_\zeta^c$. -/
theorem A₁_eq_proj_decomp (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    A₁ = (projY A₀ A₁ ζ).comp (A₁.comp (projX A₀ A₁ ζ)) +
      (complProjY A₀ A₁ ζ).comp (A₁.comp (complProjX A₀ A₁ ζ)) :=
  proj_decomp_of_intertwine (projX_mul_self hr hsub) (projY_mul_A₁ A₀ A₁ ζ)
end LocalProperties
end FiniteLaurent
/-! ### Laurent expansion and spectral projections at $\zeta = \infty$ -/
section InfinityLaurent

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The $j$-th Laurent coefficient $R_{\infty, j} = S_{0, -j-1} \in \mathcal{B}(Y, X)$ of the
resolvent at $\infty$, defined via the inverted pencil $B(w) = A_1 + w A_0$ around $w = 0$. -/
noncomputable def inftyLaurentCoeff (A₀ A₁ : X →L[ℂ] Y) (j : ℤ) : Y →L[ℂ] X :=
  laurentCoeff A₁ A₀ 0 (-j - 1)

omit [CompleteSpace X] in
theorem inftyLaurentCoeff_def (A₀ A₁ : X →L[ℂ] Y) (j : ℤ) :
    inftyLaurentCoeff A₀ A₁ j = laurentCoeff A₁ A₀ 0 (-j - 1) := rfl

/-- The singular part $R_{\infty, \mathrm{sg}}(z) = \sum_{\ell \ge 0} z^\ell R_{\infty, \ell}$
of the resolvent at $\infty$. -/
noncomputable def inftySingularPart (A₀ A₁ : X →L[ℂ] Y) (z : ℂ) : Y →L[ℂ] X :=
  ∑' l : ℕ, z ^ l • inftyLaurentCoeff A₀ A₁ l

omit [CompleteSpace X] in
theorem inftySingularPart_def (A₀ A₁ : X →L[ℂ] Y) (z : ℂ) :
    inftySingularPart A₀ A₁ z = ∑' l : ℕ, z ^ l • inftyLaurentCoeff A₀ A₁ l := rfl

/-- Spectral projection $P_\infty = R_{\infty, 0} A_0 \in \mathcal{B}(X)$ at $\infty$. -/
noncomputable def projXInfty (A₀ A₁ : X →L[ℂ] Y) : X →L[ℂ] X := (inftyLaurentCoeff A₀ A₁ 0).comp A₀

/-- Complementary spectral projection $P_\infty^c = I_X - P_\infty = R_{\infty, -1} A_1 \in
\mathcal{B}(X)$ at $\infty$. -/
noncomputable def complProjXInfty (A₀ A₁ : X →L[ℂ] Y) : X →L[ℂ] X := 1 - projXInfty A₀ A₁

/-- Spectral projection $Q_\infty = A_0 R_{\infty, 0} \in \mathcal{B}(Y)$ at $\infty$. -/
noncomputable def projYInfty (A₀ A₁ : X →L[ℂ] Y) : Y →L[ℂ] Y := A₀.comp (inftyLaurentCoeff A₀ A₁ 0)

/-- Complementary spectral projection $Q_\infty^c = I_Y - Q_\infty = A_1 R_{\infty, -1} \in
\mathcal{B}(Y)$ at $\infty$. -/
noncomputable def complProjYInfty (A₀ A₁ : X →L[ℂ] Y) : Y →L[ℂ] Y := 1 - projYInfty A₀ A₁

omit [CompleteSpace X] in
/-- Intertwining at $\infty$: $Q_\infty A_0 = A_0 P_\infty$. -/
theorem projYInfty_mul_A₀ (A₀ A₁ : X →L[ℂ] Y) :
    (projYInfty A₀ A₁).comp A₀ = A₀.comp (projXInfty A₀ A₁) := projY_mul_A₁ A₁ A₀ 0

section IsolatedInfty

variable {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}

/-- Relation $R_{\infty, \mathrm{sg}}(z) = z^{-1} S_{0, \mathrm{sg}}(z^{-1})$ for $z \ne 0$. -/
theorem inftySingularPart_eq_inv_smul_laurentSingularPart (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) {z : ℂ} (hz : z ≠ 0) :
    inftySingularPart A₀ A₁ z = z⁻¹ • laurentSingularPart A₁ A₀ 0 z⁻¹ := by
  have hsum := (hasSum_laurentSingularPart hr hsub (inv_ne_zero hz)).summable
  rw [inftySingularPart_def, laurentSingularPart_def hr hsub (inv_ne_zero hz),
    ← hsum.tsum_const_smul]
  refine tsum_congr fun l => ?_
  have hexp : -((l : ℤ) + 1) = -(l : ℤ) - 1 := by ring
  simp only [inftyLaurentCoeff_def, sub_zero, hexp, zpow_sub₀ (inv_ne_zero hz),
    zpow_neg, zpow_natCast, inv_pow, inv_inv, zpow_one, smul_smul]
  congr 1; field_simp [hz]

/-- Convergence of the singular-part series $R_{\infty, \mathrm{sg}}(z)$ for all $z \in \mathbb{C}$.
-/
theorem hasSum_inftySingularPart (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) (z : ℂ) :
    HasSum (fun l : ℕ => z ^ l • inftyLaurentCoeff A₀ A₁ l) (inftySingularPart A₀ A₁ z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [inftySingularPart_def]
    have h0 : HasSum (fun l : ℕ => (0 : ℂ) ^ l • inftyLaurentCoeff A₀ A₁ l)
        (inftyLaurentCoeff A₀ A₁ 0) :=
      (hasSum_ite_eq 0 (inftyLaurentCoeff A₀ A₁ 0)).congr_fun fun l => by
        rcases eq_or_ne l 0 with rfl | hl <;> simp [*]
    rwa [h0.tsum_eq]
  · have hsum := (hasSum_laurentSingularPart hr hsub (inv_ne_zero hz)).const_smul z⁻¹
    rw [← inftySingularPart_eq_inv_smul_laurentSingularPart hr hsub hz] at hsum
    refine hsum.congr_fun fun l => ?_
    have hexp : -((l : ℤ) + 1) = -(l : ℤ) - 1 := by ring
    simp only [inftyLaurentCoeff_def, sub_zero, hexp, zpow_sub₀ (inv_ne_zero hz),
      zpow_neg, zpow_natCast, inv_pow, inv_inv, zpow_one, smul_smul]
    congr 1; field_simp [hz]

/-- The singular part $R_{\infty, \mathrm{sg}}(z)$ at $\infty$ is entire on $\mathbb{C}$. -/
theorem differentiable_inftySingularPart (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    Differentiable ℂ (inftySingularPart A₀ A₁) := by
  let p : FormalMultilinearSeries ℂ ℂ (Y →L[ℂ] X) :=
    fun l => ContinuousMultilinearMap.mkPiRing ℂ (Fin l) (inftyLaurentCoeff A₀ A₁ l)
  have hrad : p.radius = ⊤ := by
    refine eq_top_iff.mpr (le_of_forall_lt fun q hq => ?_)
    obtain ⟨q', hqq', _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
    refine lt_of_lt_of_le hqq' (p.le_radius_of_tendsto (l := (0 : ℝ)) (r := q') ?_)
    have htend := (hasSum_inftySingularPart hr hsub (q' : ℝ)).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at htend
    exact htend.congr fun l => by simp [p, norm_smul, Complex.norm_real, mul_comm]
  have hfp : HasFPowerSeriesOnBall (inftySingularPart A₀ A₁) p 0 ⊤ :=
    ⟨hrad.ge, ENNReal.zero_lt_top, fun {z} _ => by
      simpa [p, FormalMultilinearSeries.sum] using hasSum_inftySingularPart hr hsub z⟩
  exact fun z => (hfp.analyticOnNhd z (Metric.mem_eball.mpr (edist_lt_top z 0))).differentiableAt

theorem complProjXInfty_eq (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    complProjXInfty A₀ A₁ = (inftyLaurentCoeff A₀ A₁ (-1)).comp A₁ := by
  change complProjX A₁ A₀ 0 = _; rw [complProjX_eq hr hsub]; simp [inftyLaurentCoeff, shiftedPencil]
theorem complProjYInfty_eq [CompleteSpace Y] (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    complProjYInfty A₀ A₁ = A₁.comp (inftyLaurentCoeff A₀ A₁ (-1)) := by
  change complProjY A₁ A₀ 0 = _; rw [complProjY_eq hr hsub]; simp [inftyLaurentCoeff, shiftedPencil]
theorem projXInfty_mul_self (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    projXInfty A₀ A₁ * projXInfty A₀ A₁ = projXInfty A₀ A₁ := projX_mul_self hr hsub
theorem projYInfty_mul_self (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    projYInfty A₀ A₁ * projYInfty A₀ A₁ = projYInfty A₀ A₁ := projY_mul_self hr hsub
/-- Quasinilpotence of the propagating operator $G_\infty = R_{\infty, 0} A_1 \in \mathcal{B}(X)$
at $\infty$. -/
theorem isQuasinilpotent_inftyLaurentCoeff_zero_mul_A₁ (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    IsQuasinilpotent ((inftyLaurentCoeff A₀ A₁ 0).comp A₁) := by
  simpa [inftyLaurentCoeff, shiftedPencil] using
    isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub
/-- Power formula $R_{\infty, \ell} = (-1)^\ell (R_{\infty, 0} A_1)^\ell R_{\infty, 0}$ for
$\ell \in \mathbb{N}$. -/
theorem laurentCoeff_infty_eq_pow (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) (l : ℕ) :
    inftyLaurentCoeff A₀ A₁ l =
      (-1 : ℂ) ^ l •
        (((inftyLaurentCoeff A₀ A₁ 0).comp A₁) ^ l).comp (inftyLaurentCoeff A₀ A₁ 0) := by
  have h := laurentCoeff_neg_eq_pow hr hsub l
  have hidx : -((l : ℤ) + 1) = -(l : ℤ) - 1 := by ring
  simpa [inftyLaurentCoeff, shiftedPencil, hidx] using h
/-- Intertwining at $\infty$: $Q_\infty A_1 = A_1 P_\infty$. -/
theorem projYInfty_mul_A₁ [CompleteSpace Y] (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    (projYInfty A₀ A₁).comp A₁ = A₁.comp (projXInfty A₀ A₁) := projY_mul_A₀ hr hsub

end IsolatedInfty
end InfinityLaurent
end Papers.arxiv_2609_17960
