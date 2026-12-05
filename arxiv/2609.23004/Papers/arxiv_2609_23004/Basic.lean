module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Zhang, Jingming Zhu, "Quantitative
   decomposition and approximation for quasi-local operators", arXiv:2609.23004,
   https://arxiv.org/abs/2609.23004. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23004/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Metric Geometry and Hilbert Space $\ell^2(X; \mathcal{H}_0)$

This module formalizes the metric-geometric and Hilbert-space foundations from Section 1
(Introduction and Notation) of Jiawen Zhang and Jingming Zhu, *Quantitative decomposition and
approximation for quasi-local operators* (`arXiv:2609.23004`).

## Main definitions

* `Papers.arxiv_2609_23004.ballGrowth`, `Papers.arxiv_2609_23004.HasBoundedGeometry`:
  ball cardinality growth $N_X(R) = \sup_{x \in X} |B(x, R)|$ and bounded geometry.
* `Papers.arxiv_2609_23004.SetSeparatedGt`, `Papers.arxiv_2609_23004.rNeighbourhood`,
  `Papers.arxiv_2609_23004.rBoundary`, `Papers.arxiv_2609_23004.relBoundary`,
  `Papers.arxiv_2609_23004.relInv`, `Papers.arxiv_2609_23004.IsPartialTranslationWithin`,
  `Papers.arxiv_2609_23004.IsPartialTranslation`:
  metric separation $d(A, B) > R$, $R$-neighbourhood $\mathcal{N}_R(A)$, $R$-boundary
  $\partial_R(A)$, relative boundary $\partial_R^Y(A)$, relation inverse $E^{-1}$, and partial
  translations.
* `Papers.arxiv_2609_23004.Ell2`, `Papers.arxiv_2609_23004.deltaTensor`,
  `Papers.arxiv_2609_23004.coordEval`, `Papers.arxiv_2609_23004.matrixEntry`,
  `Papers.arxiv_2609_23004.indicatorProj`, `Papers.arxiv_2609_23004.vecRestrict`:
  the Hilbert space $\ell^2(X; \mathcal{H}_0)$, matrix entries $T_{x, y}$, and coordinate
  projections $\chi_A$.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2609_23004

universe u v

/-! ## Relation Inverse -/

section RelInv

variable {X : Type u}

/-- The inverse $E^{-1} := \{(y, x) \in X \times X : (x, y) \in E\}$ of a subset
$E \subseteq X \times X$ (`Quantitative_decomposition.tex`, line 210). -/
def relInv (E : Set (X × X)) : Set (X × X) :=
  {p : X × X | (p.2, p.1) ∈ E}

lemma relInv_def (E : Set (X × X)) :
    relInv E = {p : X × X | (p.2, p.1) ∈ E} := by rfl

@[simp]
theorem mem_relInv_iff {E : Set (X × X)} {p : X × X} :
    p ∈ relInv E ↔ (p.2, p.1) ∈ E := by rfl

@[simp]
theorem relInv_relInv (E : Set (X × X)) : relInv (relInv E) = E := by
  ext ⟨x, y⟩; rfl

end RelInv

/-! ## Metric Geometry, Neighbourhoods, Boundaries, and Partial Translations -/

section MetricGeometry

/-- Ball growth function $N_X(R) := \sup_{x \in X} |B(x, R)|$ for $R \ge 0$, where $B(x, R)$ is the
closed ball (`Quantitative_decomposition.tex`, line 158). -/
noncomputable def ballGrowth (X : Type u) [PseudoMetricSpace X] (R : ℝ) : ℕ :=
  sSup (Set.range fun x : X ↦ (Metric.closedBall x R).ncard)

lemma ballGrowth_def (X : Type u) [PseudoMetricSpace X] (R : ℝ) :
    ballGrowth X R = sSup (Set.range fun x : X ↦ (Metric.closedBall x R).ncard) := by rfl

/-- A discrete metric space $(X, d)$ has **bounded geometry** if for each $R \ge 0$, every closed
ball $B(x, R)$ is finite with cardinality uniformly bounded (`Quantitative_decomposition.tex`,
line 158). -/
def HasBoundedGeometry (X : Type u) [PseudoMetricSpace X] : Prop :=
  ∀ R ≥ (0 : ℝ), ∃ M : ℕ, ∀ x : X,
    (Metric.closedBall x R).Finite ∧ (Metric.closedBall x R).ncard ≤ M

lemma hasBoundedGeometry_def (X : Type u) [PseudoMetricSpace X] :
    HasBoundedGeometry X =
      (∀ R ≥ (0 : ℝ), ∃ M : ℕ, ∀ x : X,
        (Metric.closedBall x R).Finite ∧ (Metric.closedBall x R).ncard ≤ M) := by rfl

@[simp]
theorem hasBoundedGeometry_iff (X : Type u) [PseudoMetricSpace X] :
    HasBoundedGeometry X ↔
      ∀ R ≥ (0 : ℝ), ∃ M : ℕ, ∀ x : X,
        (Metric.closedBall x R).Finite ∧ (Metric.closedBall x R).ncard ≤ M := by rfl

variable {X : Type u} [PseudoMetricSpace X]

theorem HasBoundedGeometry.finite_closedBall (hX : HasBoundedGeometry X) {R : ℝ} (hR : 0 ≤ R)
    (x : X) : (Metric.closedBall x R).Finite :=
  (hX R hR).choose_spec x |>.1

theorem HasBoundedGeometry.bddAbove_range_ncard_closedBall (hX : HasBoundedGeometry X) {R : ℝ}
    (hR : 0 ≤ R) : BddAbove (Set.range fun x : X ↦ (Metric.closedBall x R).ncard) := by
  obtain ⟨M, hM⟩ := hX R hR
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (hM x).2

theorem HasBoundedGeometry.ncard_closedBall_le_ballGrowth (hX : HasBoundedGeometry X) {R : ℝ}
    (hR : 0 ≤ R) (x : X) : (Metric.closedBall x R).ncard ≤ ballGrowth X R :=
  le_csSup (hX.bddAbove_range_ncard_closedBall hR) ⟨x, rfl⟩

theorem HasBoundedGeometry.pos_ballGrowth [Nonempty X] (hX : HasBoundedGeometry X) {R : ℝ}
    (hR : 0 ≤ R) : 0 < ballGrowth X R := by
  inhabit X
  have hmem : default ∈ Metric.closedBall (default : X) R := Metric.mem_closedBall_self hR
  have hpos : 0 < (Metric.closedBall (default : X) R).ncard :=
    Set.ncard_pos (hX.finite_closedBall hR default) |>.mpr ⟨default, hmem⟩
  exact hpos.trans_le (hX.ncard_closedBall_le_ballGrowth hR default)

theorem HasBoundedGeometry.ballGrowth_mono (hX : HasBoundedGeometry X) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (h12 : R₁ ≤ R₂) : ballGrowth X R₁ ≤ ballGrowth X R₂ := by
  by_cases hne : Nonempty X
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    have hR₂ : 0 ≤ R₂ := hR₁.trans h12
    have hsub : Metric.closedBall x R₁ ⊆ Metric.closedBall x R₂ :=
      Metric.closedBall_subset_closedBall h12
    exact (Set.ncard_le_ncard hsub (hX.finite_closedBall hR₂ x)).trans
      (hX.ncard_closedBall_le_ballGrowth hR₂ x)
  · have hemp : ∀ r : ℝ, (Set.range fun x : X ↦ (Metric.closedBall x r).ncard) = ∅ := fun r ↦ by
      ext n; simp [not_nonempty_iff.mp hne]
    simp [ballGrowth, hemp]

theorem hasBoundedGeometry_of_finite [Finite X] : HasBoundedGeometry X := fun _ _ ↦
  ⟨Nat.card X, fun _ ↦
    ⟨Set.toFinite _, (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
      (Set.ncard_univ X)⟩⟩

/-- Strict metric separation $d(A, B) > R$ between subsets $A, B \subseteq X$:
for all $a \in A$ and $b \in B$, $d(a, b) > R$ (`Quantitative_decomposition.tex`, line 165). -/
def SetSeparatedGt (R : ℝ) (A B : Set X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, R < dist a b

lemma setSeparatedGt_def (R : ℝ) (A B : Set X) :
    SetSeparatedGt R A B = (∀ a ∈ A, ∀ b ∈ B, R < dist a b) := by rfl

@[simp]
theorem setSeparatedGt_iff (R : ℝ) (A B : Set X) :
    SetSeparatedGt R A B ↔ ∀ a ∈ A, ∀ b ∈ B, R < dist a b := by rfl

theorem SetSeparatedGt.lt {R : ℝ} {A B : Set X} (h : SetSeparatedGt R A B)
    {a b : X} (ha : a ∈ A) (hb : b ∈ B) : R < dist a b :=
  h a ha b hb

theorem SetSeparatedGt.symm {R : ℝ} {A B : Set X} (h : SetSeparatedGt R A B) :
    SetSeparatedGt R B A := fun b hb a ha ↦ by
  rw [dist_comm]
  exact h a ha b hb

theorem SetSeparatedGt.mono_left {R : ℝ} {A' A B : Set X} (hA : A' ⊆ A)
    (h : SetSeparatedGt R A B) : SetSeparatedGt R A' B :=
  fun a ha b hb ↦ h a (hA ha) b hb

theorem SetSeparatedGt.mono_right {R : ℝ} {A B' B : Set X} (hB : B' ⊆ B)
    (h : SetSeparatedGt R A B) : SetSeparatedGt R A B' :=
  fun a ha b hb ↦ h a ha b (hB hb)

theorem SetSeparatedGt.of_le {R₁ R₂ : ℝ} {A B : Set X} (hR : R₁ ≤ R₂)
    (h : SetSeparatedGt R₂ A B) : SetSeparatedGt R₁ A B :=
  fun a ha b hb ↦ lt_of_le_of_lt hR (h a ha b hb)

/-- The $R$-neighbourhood $\mathcal{N}_R(A) := \{x \in X : \exists a \in A, d(x, a) \le R\}$
(`Quantitative_decomposition.tex`, line 210). -/
def rNeighbourhood (R : ℝ) (A : Set X) : Set X :=
  {x : X | ∃ a ∈ A, dist x a ≤ R}

lemma rNeighbourhood_def (R : ℝ) (A : Set X) :
    rNeighbourhood R A = {x : X | ∃ a ∈ A, dist x a ≤ R} := by rfl

@[simp]
theorem mem_rNeighbourhood_iff {R : ℝ} {A : Set X} {x : X} :
    x ∈ rNeighbourhood R A ↔ ∃ a ∈ A, dist x a ≤ R := by rfl

theorem self_subset_rNeighbourhood {R : ℝ} (hR : 0 ≤ R) (A : Set X) :
    A ⊆ rNeighbourhood R A := fun x hx ↦ ⟨x, hx, by simpa⟩

theorem rNeighbourhood_mono {R₁ R₂ : ℝ} {A₁ A₂ : Set X} (hR : R₁ ≤ R₂) (hA : A₁ ⊆ A₂) :
    rNeighbourhood R₁ A₁ ⊆ rNeighbourhood R₂ A₂ := by
  rintro x ⟨a, ha, hxa⟩
  exact ⟨a, hA ha, hxa.trans hR⟩

theorem rNeighbourhood_rNeighbourhood_subset (R₁ R₂ : ℝ) (A : Set X) :
    rNeighbourhood R₁ (rNeighbourhood R₂ A) ⊆ rNeighbourhood (R₁ + R₂) A := by
  rintro x ⟨y, ⟨a, ha, hya⟩, hxy⟩
  exact ⟨a, ha, (dist_triangle x y a).trans (add_le_add hxy hya)⟩

theorem setSeparatedGt_compl_rNeighbourhood (R : ℝ) (A : Set X) :
    SetSeparatedGt R A (rNeighbourhood R A)ᶜ := by
  intro a ha x hx
  rw [dist_comm]
  by_contra hle
  exact hx ⟨a, ha, not_lt.mp hle⟩

theorem setSeparatedGt_rNeighbourhood_left {R₁ R₂ : ℝ} {A B : Set X}
    (h : SetSeparatedGt (R₁ + R₂) A B) :
    SetSeparatedGt R₂ (rNeighbourhood R₁ A) B := by
  rintro x ⟨a, ha, hxa⟩ b hb
  have hab : R₁ + R₂ < dist a b := h a ha b hb
  have htri : dist a b ≤ dist x a + dist x b := by
    rw [dist_comm x a]
    exact dist_triangle a x b
  linarith

/-- The $R$-boundary $\partial_R(A) := \mathcal{N}_R(A) \setminus A$
(`Quantitative_decomposition.tex`, line 210). -/
def rBoundary (R : ℝ) (A : Set X) : Set X :=
  rNeighbourhood R A \ A

lemma rBoundary_def (R : ℝ) (A : Set X) :
    rBoundary R A = rNeighbourhood R A \ A := by rfl

@[simp]
theorem mem_rBoundary_iff {R : ℝ} {A : Set X} {x : X} :
    x ∈ rBoundary R A ↔ x ∈ rNeighbourhood R A ∧ x ∉ A := by rfl

theorem disjoint_self_rBoundary (R : ℝ) (A : Set X) :
    Disjoint A (rBoundary R A) :=
  disjoint_sdiff_self_right

theorem union_rBoundary_eq_rNeighbourhood {R : ℝ} (hR : 0 ≤ R) (A : Set X) :
    A ∪ rBoundary R A = rNeighbourhood R A :=
  Set.union_sdiff_cancel (self_subset_rNeighbourhood hR A)

theorem rBoundary_compl_rNeighbourhood_subset (R : ℝ) (A : Set X) :
    rBoundary R (rNeighbourhood R A)ᶜ ⊆ rBoundary R A := by
  rintro x ⟨⟨y, hy, hxy⟩, hx⟩
  rw [Set.notMem_compl_iff] at hx
  refine ⟨hx, fun hxA ↦ hy ⟨x, hxA, ?_⟩⟩
  rwa [dist_comm]

/-- The relative $R$-boundary $\partial^Y_R(A) := \partial_R(A) \cap Y$ for $A \subseteq Y$
(`Quantitative_decomposition.tex`, line 210). -/
def relBoundary (Y : Set X) (R : ℝ) (A : Set X) : Set X :=
  rBoundary R A ∩ Y

lemma relBoundary_def (Y : Set X) (R : ℝ) (A : Set X) :
    relBoundary Y R A = rBoundary R A ∩ Y := by rfl

@[simp]
theorem mem_relBoundary_iff {Y : Set X} {R : ℝ} {A : Set X} {x : X} :
    x ∈ relBoundary Y R A ↔ (∃ a ∈ A, dist x a ≤ R) ∧ x ∉ A ∧ x ∈ Y := by
  simp only [relBoundary, mem_rBoundary_iff, Set.mem_inter_iff, mem_rNeighbourhood_iff, and_assoc]

/-- A subset $K \subseteq X \times X$ is a **partial translation of range at most $R$** if
$K \subseteq \{(x, y) : d(x, y) \le R\}$ and every $x \in X$ has at most one outgoing and at most
one incoming pair in $K$ (`Quantitative_decomposition.tex`, line 212). -/
def IsPartialTranslationWithin (R : ℝ) (K : Set (X × X)) : Prop :=
  (∀ p ∈ K, dist p.1 p.2 ≤ R) ∧
    (∀ x y₁ y₂ : X, (x, y₁) ∈ K → (x, y₂) ∈ K → y₁ = y₂) ∧
    (∀ x z₁ z₂ : X, (z₁, x) ∈ K → (z₂, x) ∈ K → z₁ = z₂)

lemma isPartialTranslationWithin_def (R : ℝ) (K : Set (X × X)) :
    IsPartialTranslationWithin R K =
      ((∀ p ∈ K, dist p.1 p.2 ≤ R) ∧
        (∀ x y₁ y₂ : X, (x, y₁) ∈ K → (x, y₂) ∈ K → y₁ = y₂) ∧
        (∀ x z₁ z₂ : X, (z₁, x) ∈ K → (z₂, x) ∈ K → z₁ = z₂)) := by rfl

@[simp]
theorem isPartialTranslationWithin_iff (R : ℝ) (K : Set (X × X)) :
    IsPartialTranslationWithin R K ↔
      (∀ p ∈ K, dist p.1 p.2 ≤ R) ∧
        (∀ x y₁ y₂ : X, (x, y₁) ∈ K → (x, y₂) ∈ K → y₁ = y₂) ∧
        (∀ x z₁ z₂ : X, (z₁, x) ∈ K → (z₂, x) ∈ K → z₁ = z₂) := by rfl

theorem IsPartialTranslationWithin.relInv {R : ℝ} {K : Set (X × X)}
    (hK : IsPartialTranslationWithin R K) :
    IsPartialTranslationWithin R (relInv K) :=
  ⟨fun ⟨x, y⟩ hxy ↦ by rw [dist_comm]; exact hK.1 (y, x) hxy, hK.2.2, hK.2.1⟩

/-- A subset $K \subseteq X \times X$ is a **partial translation** if it is a partial translation of
range at most $R$ for some $R > 0$ (`Quantitative_decomposition.tex`, line 212). -/
def IsPartialTranslation (K : Set (X × X)) : Prop :=
  ∃ R > (0 : ℝ), IsPartialTranslationWithin R K

lemma isPartialTranslation_def (K : Set (X × X)) :
    IsPartialTranslation K = (∃ R > (0 : ℝ), IsPartialTranslationWithin R K) := by rfl

@[simp]
theorem isPartialTranslation_iff (K : Set (X × X)) :
    IsPartialTranslation K ↔ ∃ R > (0 : ℝ), IsPartialTranslationWithin R K := by rfl

end MetricGeometry

/-! ## Hilbert Space $\ell^2(X; \mathcal{H}_0)$, Matrix Entries, and Indicator Projections -/

section HilbertSpace

variable (X : Type u) (H₀ : Type v) [NormedAddCommGroup H₀]

/-- The Hilbert space $\ell^2(X; \mathcal{H}_0)$ of square-summable $\mathcal{H}_0$-valued functions
on $X$, represented on the canonical Mathlib carrier `lp (fun _ : X ↦ H₀) 2`
(`Quantitative_decomposition.tex`, line 158). -/
abbrev Ell2 : Type (max u v) := lp (fun _ : X ↦ H₀) 2

variable {X H₀}

theorem ell2_norm_sq_eq_tsum (u : Ell2 X H₀) :
    ‖u‖ ^ 2 = ∑' x : X, ‖u x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  have hr : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [hr] at h
  simpa only [Real.rpow_two] using h

variable [InnerProductSpace ℂ H₀]

/-- The canonical isometric embedding $\xi \mapsto \delta_y \otimes \xi$ of $\mathcal{H}_0$ into
the $y$-th coordinate of $\ell^2(X; \mathcal{H}_0)$ (`Quantitative_decomposition.tex`, line 160). -/
noncomputable def deltaTensor (y : X) : H₀ →L[ℂ] Ell2 X H₀ :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ := Classical.decEq X
  lp.singleContinuousLinearMap ℂ (fun _ : X ↦ H₀) 2 y

@[simp]
theorem deltaTensor_apply_self (y : X) (ξ : H₀) :
    deltaTensor y ξ y = ξ := by
  classical
  change (lp.single (E := fun _ : X ↦ H₀) 2 y ξ) y = ξ
  exact lp.single_apply_self (E := fun _ : X ↦ H₀) 2 y ξ

theorem deltaTensor_apply_ne {x y : X} (hxy : x ≠ y) (ξ : H₀) :
    deltaTensor y ξ x = 0 := by
  classical
  change (lp.single (E := fun _ : X ↦ H₀) 2 y ξ) x = 0
  exact lp.single_apply_ne (E := fun _ : X ↦ H₀) 2 y ξ hxy

theorem deltaTensor_apply [DecidableEq X] (y : X) (ξ : H₀) (x : X) :
    deltaTensor y ξ x = if x = y then ξ else 0 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [deltaTensor_apply_ne hxy, hxy]

@[simp]
theorem norm_deltaTensor (y : X) (ξ : H₀) :
    ‖deltaTensor y ξ‖ = ‖ξ‖ := by
  classical
  change ‖lp.single (E := fun _ : X ↦ H₀) 2 y ξ‖ = ‖ξ‖
  exact lp.norm_single (E := fun _ : X ↦ H₀) (by norm_num) y ξ

theorem norm_deltaTensor_le (y : X) :
    ‖(deltaTensor y : H₀ →L[ℂ] Ell2 X H₀)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by simp

/-- Coordinate evaluation $f \mapsto f(x)$ from $\ell^2(X; \mathcal{H}_0)$ to $\mathcal{H}_0$. -/
noncomputable def coordEval (x : X) : Ell2 X H₀ →L[ℂ] H₀ :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  lp.evalCLM ℂ (fun _ : X ↦ H₀) 2 x

@[simp]
theorem coordEval_apply (x : X) (f : Ell2 X H₀) :
    coordEval x f = f x := by rfl

theorem norm_coordEval_le (x : X) :
    ‖(coordEval x : Ell2 X H₀ →L[ℂ] H₀)‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using lp.norm_apply_le_norm (by norm_num) f x

@[simp]
theorem inner_deltaTensor_left (x : X) (ξ : H₀) (f : Ell2 X H₀) :
    ⟪deltaTensor x ξ, f⟫_ℂ = ⟪ξ, f x⟫_ℂ := by
  classical
  rw [lp.inner_eq_tsum, tsum_eq_single x]
  · simp
  · intro z hz
    simp [deltaTensor_apply_ne hz]

@[simp]
theorem inner_deltaTensor_right (f : Ell2 X H₀) (x : X) (η : H₀) :
    ⟪f, deltaTensor x η⟫_ℂ = ⟪f x, η⟫_ℂ := by
  rw [← inner_conj_symm, inner_deltaTensor_left, inner_conj_symm]

theorem hasSum_deltaTensor (f : Ell2 X H₀) :
    HasSum (fun y : X ↦ deltaTensor y (f y)) f := by
  classical
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h := lp.hasSum_single (p := 2) (by norm_num) f
  refine h.congr_fun fun y ↦ ?_
  ext z
  by_cases hz : z = y
  · subst hz; simp
  · simp [deltaTensor_apply_ne hz, Pi.single_eq_of_ne hz]

/-- The $(x, y)$-matrix entry $T_{x, y} \in \mathfrak{B}(\mathcal{H}_0)$ of an operator
$T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ (`Quantitative_decomposition.tex`, line 160). -/
noncomputable def matrixEntry (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (x y : X) : H₀ →L[ℂ] H₀ :=
  (coordEval x).comp (T.comp (deltaTensor y))

lemma matrixEntry_def (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (x y : X) :
    matrixEntry T x y = (coordEval x).comp (T.comp (deltaTensor y)) := by rfl

@[simp]
theorem matrixEntry_apply (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (x y : X) (ξ : H₀) :
    matrixEntry T x y ξ = T (deltaTensor y ξ) x := by rfl

/-- The defining matrix-coefficient relation
$\langle T_{x, y} \xi, \eta \rangle = \langle T(\delta_y \otimes \xi), \delta_x \otimes \eta
\rangle$ (`Quantitative_decomposition.tex`, line 160). -/
theorem inner_matrixEntry (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (x y : X) (ξ η : H₀) :
    ⟪matrixEntry T x y ξ, η⟫_ℂ = ⟪T (deltaTensor y ξ), deltaTensor x η⟫_ℂ := by
  rw [inner_deltaTensor_right, matrixEntry_apply]

theorem inner_matrixEntry_right (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (x y : X) (η ξ : H₀) :
    ⟪η, matrixEntry T x y ξ⟫_ℂ = ⟪deltaTensor x η, T (deltaTensor y ξ)⟫_ℂ := by
  rw [inner_deltaTensor_left, matrixEntry_apply]

theorem norm_matrixEntry_le (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (x y : X) :
    ‖matrixEntry T x y‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ξ ↦ ?_
  have h1 : ‖T (deltaTensor y ξ) x‖ ≤ ‖T (deltaTensor y ξ)‖ :=
    lp.norm_apply_le_norm (by norm_num) (T (deltaTensor y ξ)) x
  have h2 : ‖T (deltaTensor y ξ)‖ ≤ ‖T‖ * ‖deltaTensor y ξ‖ := T.le_opNorm _
  rw [norm_deltaTensor] at h2
  exact h1.trans h2

@[simp]
theorem matrixEntry_zero (x y : X) :
    matrixEntry (0 : Ell2 X H₀ →L[ℂ] Ell2 X H₀) x y = 0 := by
  ext ξ; rfl

@[simp]
theorem matrixEntry_add (T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (x y : X) :
    matrixEntry (T + S) x y = matrixEntry T x y + matrixEntry S x y := by
  ext ξ; rfl

@[simp]
theorem matrixEntry_sub (T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (x y : X) :
    matrixEntry (T - S) x y = matrixEntry T x y - matrixEntry S x y := by
  ext ξ; rfl

@[simp]
theorem matrixEntry_smul (c : ℂ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (x y : X) :
    matrixEntry (c • T) x y = c • matrixEntry T x y := by
  ext ξ; rfl

theorem matrixEntry_star [CompleteSpace H₀] (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (x y : X) :
    matrixEntry (star T) x y = star (matrixEntry T y x) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
  rw [inner_matrixEntry, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, inner_matrixEntry_right]

/-- The coordinate projection $\chi_A \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ restricting
support to a subset $A \subseteq X$ (`Quantitative_decomposition.tex`, line 165). -/
noncomputable def indicatorProj (A : Set X) : Ell2 X H₀ →L[ℂ] Ell2 X H₀ :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  lp.mapCLM 2
    (fun x : X ↦ @ite (H₀ →L[ℂ] H₀) (x ∈ A) (Classical.propDecidable _)
      (ContinuousLinearMap.id ℂ H₀) 0)
    zero_le_one
    (fun x ↦ by split_ifs <;> simp [ContinuousLinearMap.norm_id_le])

theorem indicatorProj_apply_of_mem {A : Set X} (u : Ell2 X H₀) {x : X} (hx : x ∈ A) :
    indicatorProj A u x = u x := by
  change (@ite (H₀ →L[ℂ] H₀) (x ∈ A) (Classical.propDecidable _)
    (ContinuousLinearMap.id ℂ H₀) 0) (u x) = u x
  simp [hx]

theorem indicatorProj_apply_of_notMem {A : Set X} (u : Ell2 X H₀) {x : X} (hx : x ∉ A) :
    indicatorProj A u x = 0 := by
  change (@ite (H₀ →L[ℂ] H₀) (x ∈ A) (Classical.propDecidable _)
    (ContinuousLinearMap.id ℂ H₀) 0) (u x) = 0
  simp [hx]

@[simp]
theorem indicatorProj_apply (A : Set X) (u : Ell2 X H₀) (x : X) [Decidable (x ∈ A)] :
    indicatorProj A u x = if x ∈ A then u x else 0 := by
  by_cases hx : x ∈ A
  · simp [indicatorProj_apply_of_mem u hx, hx]
  · simp [indicatorProj_apply_of_notMem u hx, hx]

/-- Vector restriction $u_A := \chi_A u$ (`Quantitative_decomposition.tex`, line 221). -/
noncomputable abbrev vecRestrict (A : Set X) (u : Ell2 X H₀) : Ell2 X H₀ :=
  indicatorProj A u

@[simp]
theorem indicatorProj_empty :
    indicatorProj (∅ : Set X) = (0 : Ell2 X H₀ →L[ℂ] Ell2 X H₀) := by
  ext u x
  simp

@[simp]
theorem indicatorProj_univ :
    indicatorProj (Set.univ : Set X) = ContinuousLinearMap.id ℂ (Ell2 X H₀) := by
  ext u x
  simp

@[simp]
theorem indicatorProj_comp_indicatorProj (A B : Set X) :
    (indicatorProj A : Ell2 X H₀ →L[ℂ] Ell2 X H₀).comp (indicatorProj B) =
      indicatorProj (A ∩ B) := by
  classical
  ext u x
  simp [Set.mem_inter_iff, ite_and]

theorem indicatorProj_comp_self (A : Set X) :
    (indicatorProj A : Ell2 X H₀ →L[ℂ] Ell2 X H₀).comp (indicatorProj A) = indicatorProj A := by
  rw [indicatorProj_comp_indicatorProj, Set.inter_self]

theorem indicatorProj_add_compl (A : Set X) :
    (indicatorProj A : Ell2 X H₀ →L[ℂ] Ell2 X H₀) + indicatorProj Aᶜ =
      ContinuousLinearMap.id ℂ (Ell2 X H₀) := by
  classical
  ext u x
  by_cases hx : x ∈ A <;> simp [hx]

theorem indicatorProj_union_of_disjoint {A B : Set X} (hAB : Disjoint A B) :
    (indicatorProj (A ∪ B) : Ell2 X H₀ →L[ℂ] Ell2 X H₀) =
      indicatorProj A + indicatorProj B := by
  classical
  ext u x
  by_cases hxA : x ∈ A
  · have hxB : x ∉ B := Disjoint.notMem_of_mem_left hAB hxA
    simp [hxA, hxB]
  · by_cases hxB : x ∈ B <;> simp [hxA, hxB]

theorem norm_indicatorProj_le (A : Set X) :
    ‖(indicatorProj A : Ell2 X H₀ →L[ℂ] Ell2 X H₀)‖ ≤ 1 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [indicatorProj, lp.norm_mapCLM]
  refine Real.iSup_le (fun x ↦ ?_) zero_le_one
  split_ifs <;> simp [ContinuousLinearMap.norm_id_le]

theorem norm_indicatorProj_apply_le (A : Set X) (u : Ell2 X H₀) :
    ‖indicatorProj A u‖ ≤ ‖u‖ := by
  calc
    ‖indicatorProj A u‖ ≤ ‖(indicatorProj A : Ell2 X H₀ →L[ℂ] Ell2 X H₀)‖ * ‖u‖ :=
      (indicatorProj A).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (norm_indicatorProj_le A) (norm_nonneg u)
    _ = ‖u‖ := one_mul _

@[simp]
theorem inner_indicatorProj_left (A : Set X) (u v : Ell2 X H₀) :
    ⟪indicatorProj A u, v⟫_ℂ = ⟪u, indicatorProj A v⟫_ℂ := by
  classical
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

@[simp]
theorem adjoint_indicatorProj [CompleteSpace H₀] (A : Set X) :
    (indicatorProj A : Ell2 X H₀ →L[ℂ] Ell2 X H₀).adjoint = indicatorProj A := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  exact inner_indicatorProj_left A u v

@[simp]
theorem star_indicatorProj [CompleteSpace H₀] (A : Set X) :
    star (indicatorProj A : Ell2 X H₀ →L[ℂ] Ell2 X H₀) = indicatorProj A :=
  adjoint_indicatorProj A

theorem inner_indicatorProj_self_eq_norm_sq (A : Set X) (u : Ell2 X H₀) :
    ⟪indicatorProj A u, u⟫_ℂ = ((‖indicatorProj A u‖ ^ 2 : ℝ) : ℂ) := by
  have h : ⟪indicatorProj A u, u⟫_ℂ = ⟪indicatorProj A u, indicatorProj A u⟫_ℂ := by
    rw [← inner_indicatorProj_left, ← ContinuousLinearMap.comp_apply, indicatorProj_comp_self]
  rw [h, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem norm_indicatorProj_sq_eq_tsum (A : Set X) (u : Ell2 X H₀) [∀ x, Decidable (x ∈ A)] :
    ‖indicatorProj A u‖ ^ 2 = ∑' x : X, if x ∈ A then ‖u x‖ ^ 2 else 0 := by
  rw [ell2_norm_sq_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

theorem norm_indicatorProj_sq_add_of_disjoint {A B : Set X} (hAB : Disjoint A B)
    (u : Ell2 X H₀) :
    ‖indicatorProj (A ∪ B) u‖ ^ 2 =
      ‖indicatorProj A u‖ ^ 2 + ‖indicatorProj B u‖ ^ 2 := by
  classical
  rw [indicatorProj_union_of_disjoint hAB]
  change ‖indicatorProj A u + indicatorProj B u‖ ^ 2 = _
  have horth : ⟪indicatorProj A u, indicatorProj B u⟫_ℂ = 0 := by
    rw [inner_indicatorProj_left, ← ContinuousLinearMap.comp_apply,
      indicatorProj_comp_indicatorProj, hAB.inter_eq, indicatorProj_empty]
    simp
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]

theorem norm_indicatorProj_sq_add_compl (A : Set X) (u : Ell2 X H₀) :
    ‖indicatorProj A u‖ ^ 2 + ‖indicatorProj Aᶜ u‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := norm_indicatorProj_sq_add_of_disjoint disjoint_compl_right (A := A) u
  rw [Set.union_compl_self, indicatorProj_univ, ContinuousLinearMap.id_apply] at h
  exact h.symm

theorem norm_indicatorProj_mono {A B : Set X} (hAB : A ⊆ B) (u : Ell2 X H₀) :
    ‖indicatorProj A u‖ ≤ ‖indicatorProj B u‖ := by
  have h : indicatorProj A u = indicatorProj A (indicatorProj B u) := by
    rw [← ContinuousLinearMap.comp_apply, indicatorProj_comp_indicatorProj,
      Set.inter_eq_left.mpr hAB]
  rw [h]
  exact norm_indicatorProj_apply_le A (indicatorProj B u)

end HilbertSpace

end Papers.arxiv_2609_23004
