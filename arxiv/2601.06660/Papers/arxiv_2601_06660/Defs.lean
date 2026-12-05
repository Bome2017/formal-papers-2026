module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Bedratyuk, "Relative Invariants from
   Moving Frames on an Extended Manifold", arXiv:2601.06660, https://arxiv.org/abs/2601.06660.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Core definitions: multipliers, relative invariants, and the extended manifold

This file introduces the core objects from Leonid Bedratyuk, *Relative Invariants from Moving
Frames on an Extended Manifold* (`arXiv:2601.06660`):

1. **Multipliers** (`\eqref{mult}`, Section 1.1 and Section 2.2): group cocycles
   `μ : G → M → ℝˣ` satisfying `μ (g * h) x = μ g (h • x) * μ h x` and `μ 1 x = 1`, together with
   smooth multipliers `IsSmoothMultiplier`.
2. **Absolute and relative invariants** (`\eqref{m_oz}`, Section 1): absolute invariants
   `IsAbsoluteInvariant`, relative invariants `IsRelativeInvariant`, integer-weighted relative
   invariants `IsWeightedRelativeInvariant`, positive rational-weighted relative invariants
   `IsPosRatWeightedRelativeInvariant`, and algebraic rational-weighted relative invariants
   `IsAlgRatWeightedRelativeInvariant`.
3. **Twisted function action and non-descent** (Section 2.1): the action
   `g ∘ F (x) = μ(g⁻¹, x)⁻¹ F(g⁻¹ • x)` on functions `M → ℝ`, the equivalence between its fixed
   points and `μ`-relative invariants, and the proof that for any nontrivial multiplier this action
   fails to preserve `1` and products and hence is not induced by any point action on `M`.
4. **Extended manifold carrier** (`\eqref{twisted-xn1}`, Section 2.2): the raw twisted action
   `twistedProdAction` on `M × ℝˣ` and the manifold `ExtendedManifold μ` modelled on
   `ModelProd H' ℝ` via `homeomorphProd.pullbackChartedSpace`, with canonical projection `proj`,
   weight coordinate `weight`, and `C^∞` diffeomorphism `diffeomorphProd` to `M × ℝˣ`.

## Main declarations

* `Papers.arxiv_2601_06660.IsMultiplier`, `Papers.arxiv_2601_06660.IsSmoothMultiplier`
* `Papers.arxiv_2601_06660.IsAbsoluteInvariant`, `Papers.arxiv_2601_06660.IsRelativeInvariant`,
  `Papers.arxiv_2601_06660.IsWeightedRelativeInvariant`,
  `Papers.arxiv_2601_06660.IsPosRatWeightedRelativeInvariant`,
  `Papers.arxiv_2601_06660.IsAlgRatWeightedRelativeInvariant`
* `Papers.arxiv_2601_06660.twistedFunAction`,
  `Papers.arxiv_2601_06660.twistedFunAction_fixed_iff`,
  `Papers.arxiv_2601_06660.twistedFunAction_not_induced_by_point_action`
* `Papers.arxiv_2601_06660.twistedProdAction`,
  `Papers.arxiv_2601_06660.ExtendedManifold`,
  `Papers.arxiv_2601_06660.ExtendedManifold.diffeomorphProd`

## Source correspondence

* `arXiv:2601.06660`, Section 1 (`\eqref{m_oz}`): `IsAbsoluteInvariant`, `IsRelativeInvariant`,
  `IsWeightedRelativeInvariant`, `IsPosRatWeightedRelativeInvariant`,
  `IsAlgRatWeightedRelativeInvariant`.
* `arXiv:2601.06660`, Section 1.1 & Section 2.2 (`\eqref{mult}`): `IsMultiplier`,
  `IsSmoothMultiplier`.
* `arXiv:2601.06660`, Section 2.1: `twistedFunAction`, `twistedFunAction_one`,
  `twistedFunAction_mul`, `twistedFunAction_fixed_iff`, `twistedFunAction_apply_one`,
  `twistedFunAction_ne_one_of_nontrivial`, `twistedFunAction_not_mul_preserving`,
  `twistedFunAction_not_induced_by_point_action`.
* `arXiv:2601.06660`, Section 2.2 (`\eqref{twisted-xn1}`): `twistedProdAction`,
  `ExtendedManifold`, `ExtendedManifold.proj`, `ExtendedManifold.diffeomorphProd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_06660

open scoped Manifold ContDiff

/-! ### 1. Multipliers -/

section Multipliers

/-- A function `μ : G → M → ℝˣ` is a multiplier (1-cocycle) for the action of `G` on `M` if
`μ (g * h) x = μ g (h • x) * μ h x` and `μ 1 x = 1` for all `g, h ∈ G` and `x ∈ M`. -/
def IsMultiplier (G M : Type*) [Group G] [MulAction G M] (μ : G → M → ℝˣ) : Prop :=
  (∀ g h : G, ∀ x : M, μ (g * h) x = μ g (h • x) * μ h x) ∧ ∀ x : M, μ 1 x = 1

/-- The constant map `1` is a multiplier for every group action. -/
theorem isMultiplier_const_one (G M : Type*) [Group G] [MulAction G M] :
    IsMultiplier G M (fun _ _ ↦ (1 : ℝˣ)) :=
  ⟨fun _ _ _ ↦ by simp, fun _ ↦ rfl⟩

variable {G M : Type*} [Group G] [MulAction G M]

@[simp]
theorem isMultiplier_iff {μ : G → M → ℝˣ} :
    IsMultiplier G M μ ↔
      (∀ g h : G, ∀ x : M, μ (g * h) x = μ g (h • x) * μ h x) ∧ ∀ x : M, μ 1 x = 1 := by
  rfl

theorem IsMultiplier.map_mul {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) (g h : G) (x : M) :
    μ (g * h) x = μ g (h • x) * μ h x :=
  hμ.1 g h x

theorem IsMultiplier.map_one {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) (x : M) :
    μ 1 x = 1 :=
  hμ.2 x

/-- The cocycle law alone implies the normalization `μ 1 x = 1`, hence `IsMultiplier G M μ`. -/
theorem isMultiplier_of_map_mul {μ : G → M → ℝˣ}
    (hmul : ∀ g h : G, ∀ x : M, μ (g * h) x = μ g (h • x) * μ h x) :
    IsMultiplier G M μ := by
  refine ⟨hmul, fun x ↦ ?_⟩
  have h1 := hmul 1 1 x
  rw [mul_one, one_smul] at h1
  exact mul_left_cancel (by rw [mul_one]; exact h1.symm)

/-- For a multiplier `μ`, evaluating at `g⁻¹` and `g • x` inverts `μ g x`. -/
theorem IsMultiplier.map_inv {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) (g : G) (x : M) :
    μ g⁻¹ (g • x) = (μ g x)⁻¹ := by
  have h1 := hμ.map_mul g⁻¹ g x
  rw [inv_mul_cancel, hμ.map_one] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- For a multiplier `μ`, `μ (g * h⁻¹) (h • x) = μ g x * (μ h x)⁻¹`. -/
theorem IsMultiplier.map_mul_inv {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) (g h : G) (x : M) :
    μ (g * h⁻¹) (h • x) = μ g x * (μ h x)⁻¹ := by
  rw [hμ.map_mul, inv_smul_smul, hμ.map_inv]

/-- Any integer power of a multiplier is again a multiplier. -/
theorem IsMultiplier.zpow {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) (k : ℤ) :
    IsMultiplier G M (fun g x ↦ (μ g x) ^ k) :=
  ⟨fun g h x ↦ by dsimp only; rw [hμ.map_mul, mul_zpow],
    fun x ↦ by dsimp only; rw [hμ.map_one, one_zpow]⟩

/-- The pointwise product of two multipliers is a multiplier. -/
theorem IsMultiplier.mul {μ₁ μ₂ : G → M → ℝˣ}
    (h₁ : IsMultiplier G M μ₁) (h₂ : IsMultiplier G M μ₂) :
    IsMultiplier G M (fun g x ↦ μ₁ g x * μ₂ g x) :=
  ⟨fun g h x ↦ by dsimp only; rw [h₁.map_mul, h₂.map_mul]; ac_rfl,
    fun x ↦ by dsimp only; rw [h₁.map_one, h₂.map_one, mul_one]⟩

/-- The pointwise inverse of a multiplier is a multiplier. -/
theorem IsMultiplier.inv {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) :
    IsMultiplier G M (fun g x ↦ (μ g x)⁻¹) :=
  ⟨fun g h x ↦ by dsimp only; rw [hμ.map_mul, mul_inv, mul_comm],
    fun x ↦ by dsimp only; rw [hμ.map_one, inv_one]⟩

end Multipliers

section SmoothMultipliers

/-- A multiplier `μ : G → M → ℝˣ` is smooth if it satisfies the cocycle axioms and the uncurried
map `G × M → ℝˣ` is `C^∞` with respect to `I.prod J` and `𝓘(ℝ, ℝ)`. -/
def IsSmoothMultiplier {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
    (G M : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    (μ : G → M → ℝˣ) : Prop :=
  IsMultiplier G M μ ∧ ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ (fun p : G × M ↦ μ p.1 p.2)

variable {E H F H' G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

@[simp]
theorem isSmoothMultiplier_iff {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {μ : G → M → ℝˣ} :
    IsSmoothMultiplier I J G M μ ↔
      IsMultiplier G M μ ∧ ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ (fun p : G × M ↦ μ p.1 p.2) := by
  rfl

theorem IsSmoothMultiplier.isMultiplier {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F H'} {μ : G → M → ℝˣ} (hμ : IsSmoothMultiplier I J G M μ) :
    IsMultiplier G M μ :=
  hμ.1

theorem IsSmoothMultiplier.contMDiff {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F H'} {μ : G → M → ℝˣ} (hμ : IsSmoothMultiplier I J G M μ) :
    ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ (fun p : G × M ↦ μ p.1 p.2) :=
  hμ.2

/-- The real-valued function `(g, x) ↦ (μ g x : ℝ)` underlying a smooth multiplier is `C^∞`. -/
theorem IsSmoothMultiplier.contMDiff_val {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F H'} {μ : G → M → ℝˣ} (hμ : IsSmoothMultiplier I J G M μ) :
    ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ (fun p : G × M ↦ (μ p.1 p.2 : ℝ)) :=
  (Units.contMDiff_val (𝕜 := ℝ) (R := ℝ)).comp hμ.2

end SmoothMultipliers

/-! ### 2. Absolute and Relative Invariants -/

section Invariants

/-- A function `f : M → α` is an absolute `G`-invariant if `f (g • x) = f x` for all `g, x`. -/
def IsAbsoluteInvariant (G : Type*) {M α : Type*} [SMul G M] (f : M → α) : Prop :=
  ∀ g : G, ∀ x : M, f (g • x) = f x

@[simp]
theorem isAbsoluteInvariant_iff {G M α : Type*} [SMul G M] {f : M → α} :
    IsAbsoluteInvariant G f ↔ ∀ g : G, ∀ x : M, f (g • x) = f x := by
  rfl

/-- Every constant function is an absolute invariant. -/
theorem isAbsoluteInvariant_const (G : Type*) {M α : Type*} [SMul G M] (c : α) :
    IsAbsoluteInvariant G (fun _ : M ↦ c) :=
  fun _ _ ↦ rfl

theorem IsAbsoluteInvariant.mul {G M α : Type*} [SMul G M] [Mul α] {f₁ f₂ : M → α}
    (h₁ : IsAbsoluteInvariant G f₁) (h₂ : IsAbsoluteInvariant G f₂) :
    IsAbsoluteInvariant G (fun x ↦ f₁ x * f₂ x) :=
  fun g x ↦ by dsimp only; rw [h₁ g x, h₂ g x]

theorem IsAbsoluteInvariant.add {G M α : Type*} [SMul G M] [Add α] {f₁ f₂ : M → α}
    (h₁ : IsAbsoluteInvariant G f₁) (h₂ : IsAbsoluteInvariant G f₂) :
    IsAbsoluteInvariant G (fun x ↦ f₁ x + f₂ x) :=
  fun g x ↦ by dsimp only; rw [h₁ g x, h₂ g x]

theorem IsAbsoluteInvariant.inv {G M α : Type*} [SMul G M] [Inv α] {f : M → α}
    (hf : IsAbsoluteInvariant G f) :
    IsAbsoluteInvariant G (fun x ↦ (f x)⁻¹) :=
  fun g x ↦ by dsimp only; rw [hf g x]

theorem IsAbsoluteInvariant.zpow {G M α : Type*} [SMul G M] [DivInvMonoid α] {f : M → α}
    (hf : IsAbsoluteInvariant G f) (k : ℤ) :
    IsAbsoluteInvariant G (fun x ↦ (f x) ^ k) :=
  fun g x ↦ by dsimp only; rw [hf g x]

theorem IsAbsoluteInvariant.comp {G M α β : Type*} [SMul G M] {f : M → α}
    (hf : IsAbsoluteInvariant G f) (φ : α → β) :
    IsAbsoluteInvariant G (φ ∘ f) :=
  fun g x ↦ congrArg φ (hf g x)

/-- A real-valued function `f : M → ℝ` is a relative invariant with multiplier `μ` if
`f (g • x) = (μ g x : ℝ) * f x` for all `g ∈ G` and `x ∈ M`. -/
def IsRelativeInvariant (G : Type*) {M : Type*} [SMul G M]
    (μ : G → M → ℝˣ) (f : M → ℝ) : Prop :=
  ∀ g : G, ∀ x : M, f (g • x) = (μ g x : ℝ) * f x

@[simp]
theorem isRelativeInvariant_iff {G M : Type*} [SMul G M] {μ : G → M → ℝˣ} {f : M → ℝ} :
    IsRelativeInvariant G μ f ↔ ∀ g : G, ∀ x : M, f (g • x) = (μ g x : ℝ) * f x := by
  rfl

/-- A function `f : M → ℝ` is a relative invariant of integer weight `w : ℤ` with respect to `μ`
if `f (g • x) = (μ g x : ℝ) ^ w * f x` for all `g ∈ G` and `x ∈ M`. -/
def IsWeightedRelativeInvariant (G : Type*) {M : Type*} [SMul G M]
    (μ : G → M → ℝˣ) (w : ℤ) (f : M → ℝ) : Prop :=
  ∀ g : G, ∀ x : M, f (g • x) = ((μ g x : ℝ) ^ w) * f x

@[simp]
theorem isWeightedRelativeInvariant_iff {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} {w : ℤ} {f : M → ℝ} :
    IsWeightedRelativeInvariant G μ w f ↔
      ∀ g : G, ∀ x : M, f (g • x) = ((μ g x : ℝ) ^ w) * f x := by
  rfl

/-- Relative invariants of weight `0` are precisely absolute invariants. -/
theorem isWeightedRelativeInvariant_zero_iff {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} {f : M → ℝ} :
    IsWeightedRelativeInvariant G μ 0 f ↔ IsAbsoluteInvariant G f := by
  simp [IsWeightedRelativeInvariant, IsAbsoluteInvariant]

/-- Relative invariants of weight `1` are precisely relative invariants with multiplier `μ`. -/
theorem isWeightedRelativeInvariant_one_iff {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} {f : M → ℝ} :
    IsWeightedRelativeInvariant G μ 1 f ↔ IsRelativeInvariant G μ f := by
  simp [IsWeightedRelativeInvariant, IsRelativeInvariant]

/-- The product of weighted relative invariants of weights `w₁` and `w₂` has weight `w₁ + w₂`. -/
theorem IsWeightedRelativeInvariant.mul {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} {w₁ w₂ : ℤ} {f₁ f₂ : M → ℝ}
    (h₁ : IsWeightedRelativeInvariant G μ w₁ f₁)
    (h₂ : IsWeightedRelativeInvariant G μ w₂ f₂) :
    IsWeightedRelativeInvariant G μ (w₁ + w₂) (fun x ↦ f₁ x * f₂ x) := by
  intro g x
  dsimp only
  rw [h₁ g x, h₂ g x, zpow_add₀ (Units.ne_zero (μ g x))]
  ring

/-- The pointwise reciprocal of a relative invariant of weight `w` has weight `-w`. -/
theorem IsWeightedRelativeInvariant.inv {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} {w : ℤ} {f : M → ℝ}
    (hf : IsWeightedRelativeInvariant G μ w f) :
    IsWeightedRelativeInvariant G μ (-w) (fun x ↦ (f x)⁻¹) := by
  intro g x
  dsimp only
  rw [hf g x, mul_inv, zpow_neg]

/-- Raising a relative invariant of weight `w` to an integer power `k` multiplies its weight by
`k`. -/
theorem IsWeightedRelativeInvariant.zpow {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} {w : ℤ} {f : M → ℝ}
    (hf : IsWeightedRelativeInvariant G μ w f) (k : ℤ) :
    IsWeightedRelativeInvariant G μ (k * w) (fun x ↦ (f x) ^ k) := by
  intro g x
  dsimp only
  rw [hf g x, mul_zpow, ← zpow_mul, mul_comm w k]

/-- Multiplying a relative invariant of weight `w` by an absolute invariant preserves its weight. -/
theorem IsWeightedRelativeInvariant.smul_abs {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} {w : ℤ} {a f : M → ℝ}
    (ha : IsAbsoluteInvariant G a) (hf : IsWeightedRelativeInvariant G μ w f) :
    IsWeightedRelativeInvariant G μ w (fun x ↦ a x * f x) := by
  intro g x
  dsimp only
  rw [ha g x, hf g x]
  ring

/-- A function `f : M → ℝ` is a positive rational-weighted relative invariant of weight `w : ℚ`
with respect to `μ` if `f (g • x) = Real.rpow (μ g x : ℝ) (w : ℝ) * f x` for all `g, x`.
Lemmas relating rational powers to multiplication or integer roots take positivity of `μ`
explicitly as a hypothesis. -/
def IsPosRatWeightedRelativeInvariant (G : Type*) {M : Type*} [SMul G M]
    (μ : G → M → ℝˣ) (w : ℚ) (f : M → ℝ) : Prop :=
  ∀ g : G, ∀ x : M, f (g • x) = (μ g x : ℝ) ^ (w : ℝ) * f x

@[simp]
theorem isPosRatWeightedRelativeInvariant_iff {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} {w : ℚ} {f : M → ℝ} :
    IsPosRatWeightedRelativeInvariant G μ w f ↔
      ∀ g : G, ∀ x : M, f (g • x) = (μ g x : ℝ) ^ (w : ℝ) * f x := by
  rfl

/-- An algebraic rational-weighted relative invariant of fractional weight `p / q` (`p : ℤ`,
`q : ℕ`): `f (g • x) ^ q = (μ g x : ℝ) ^ p * f x ^ q` for all `g ∈ G` and `x ∈ M`. This form
remains well-defined even when the multiplier `μ` takes negative values. -/
def IsAlgRatWeightedRelativeInvariant (G : Type*) {M : Type*} [SMul G M]
    (μ : G → M → ℝˣ) (p : ℤ) (q : ℕ) (f : M → ℝ) : Prop :=
  ∀ g : G, ∀ x : M, f (g • x) ^ q = ((μ g x : ℝ) ^ p) * f x ^ q

@[simp]
theorem isAlgRatWeightedRelativeInvariant_iff {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} {p : ℤ} {q : ℕ} {f : M → ℝ} :
    IsAlgRatWeightedRelativeInvariant G μ p q f ↔
      ∀ g : G, ∀ x : M, f (g • x) ^ q = ((μ g x : ℝ) ^ p) * f x ^ q := by
  rfl

/-- For a positive multiplier `μ`, a positive function `f`, and `q ≠ 0`, positive rational-weighted
invariance of weight `p / q` is equivalent to algebraic rational-weighted invariance with
exponents `(p, q)`. -/
theorem isPosRatWeightedRelativeInvariant_iff_isAlgRatWeightedRelativeInvariant
    {G M : Type*} [SMul G M] {μ : G → M → ℝˣ} {p : ℤ} {q : ℕ} {f : M → ℝ}
    (hq : q ≠ 0) (hμ : ∀ g : G, ∀ x : M, 0 < (μ g x : ℝ)) (hf : ∀ x : M, 0 < f x) :
    IsPosRatWeightedRelativeInvariant G μ ((p : ℚ) / (q : ℚ)) f ↔
      IsAlgRatWeightedRelativeInvariant G μ p q f := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hrpow_pow : ∀ g x,
      ((μ g x : ℝ) ^ (((p : ℚ) / (q : ℚ) : ℚ) : ℝ)) ^ q = (μ g x : ℝ) ^ p := by
    intro g x
    have hpos : 0 ≤ (μ g x : ℝ) := (hμ g x).le
    rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hpos]
    push_cast
    rw [div_mul_cancel₀ _ hqR, Real.rpow_intCast]
  constructor
  · intro h g x
    rw [h g x, mul_pow, hrpow_pow g x]
  · intro h g x
    have hpos : 0 < (μ g x : ℝ) ^ (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) :=
      Real.rpow_pos_of_pos (hμ g x) _
    have hpow : f (g • x) ^ q =
        ((μ g x : ℝ) ^ (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) * f x) ^ q := by
      rw [mul_pow, hrpow_pow g x, h g x]
    exact (pow_left_inj₀ (hf (g • x)).le (mul_pos hpos (hf x)).le hq).mp hpow

end Invariants

/-! ### 3. Twisted Function Action and Non-Descent (Section 2.1) -/

section TwistedFunAction

variable {G M : Type*} [Group G] [MulAction G M]

/-- The twisted group action `g ∘ F (x) = (μ g⁻¹ x)⁻¹ * F (g⁻¹ • x)` on real-valued functions
`F : M → ℝ` associated with a multiplier `μ : G → M → ℝˣ`. -/
noncomputable def twistedFunAction (μ : G → M → ℝˣ) (g : G) (F : M → ℝ) (x : M) : ℝ :=
  ((μ g⁻¹ x : ℝ)⁻¹) * F (g⁻¹ • x)

theorem twistedFunAction_def (μ : G → M → ℝˣ) (g : G) (F : M → ℝ) :
    twistedFunAction μ g F = fun x ↦ ((μ g⁻¹ x : ℝ)⁻¹) * F (g⁻¹ • x) := by
  rfl

@[simp]
theorem twistedFunAction_apply (μ : G → M → ℝˣ) (g : G) (F : M → ℝ) (x : M) :
    twistedFunAction μ g F x = ((μ g⁻¹ x : ℝ)⁻¹) * F (g⁻¹ • x) := by
  rfl

/-- The identity element acts trivially under `twistedFunAction` whenever `μ` is a multiplier. -/
theorem twistedFunAction_one {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) (F : M → ℝ) :
    twistedFunAction μ 1 F = F := by
  funext x
  simp [hμ.map_one]

/-- When `μ` is a multiplier, `twistedFunAction` is a left action of `G` on `M → ℝ`. -/
theorem twistedFunAction_mul {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ)
    (g h : G) (F : M → ℝ) :
    twistedFunAction μ (g * h) F = twistedFunAction μ g (twistedFunAction μ h F) := by
  funext x
  simp only [twistedFunAction_apply, mul_inv_rev, mul_smul]
  rw [hμ.map_mul h⁻¹ g⁻¹ x, Units.val_mul, mul_inv, mul_assoc]
  ring

/-- A function `F : M → ℝ` is fixed by `twistedFunAction μ` if and only if `F` is a
`μ`-relative invariant. -/
theorem twistedFunAction_fixed_iff {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {F : M → ℝ} :
    (∀ g : G, twistedFunAction μ g F = F) ↔ IsRelativeInvariant G μ F := by
  constructor
  · intro hfix g x
    have hgx := congrFun (hfix g) (g • x)
    simp only [twistedFunAction_apply, inv_smul_smul, hμ.map_inv, Units.val_inv_eq_inv_val,
      inv_inv] at hgx
    exact hgx.symm
  · intro hrel g
    funext x
    rw [twistedFunAction_apply, hrel g⁻¹ x, ← mul_assoc,
      inv_mul_cancel₀ (Units.ne_zero (μ g⁻¹ x)), one_mul]

/-- Evaluating `twistedFunAction μ g` on the constant function `1` yields `x ↦ (μ g⁻¹ x : ℝ)⁻¹`. -/
theorem twistedFunAction_apply_one (μ : G → M → ℝˣ) (g : G) (x : M) :
    twistedFunAction μ g (fun _ ↦ (1 : ℝ)) x = ((μ g⁻¹ x : ℝ)⁻¹) := by
  simp

/-- If `μ` is nontrivial, `twistedFunAction μ` does not preserve the constant function `1`. -/
theorem twistedFunAction_ne_one_of_nontrivial {μ : G → M → ℝˣ}
    (hnt : ∃ g : G, ∃ x : M, μ g x ≠ 1) :
    ∃ g : G, twistedFunAction μ g (fun _ ↦ (1 : ℝ)) ≠ fun _ ↦ (1 : ℝ) := by
  rcases hnt with ⟨g, x, hne⟩
  refine ⟨g⁻¹, fun h ↦ hne ?_⟩
  have hx := congrFun h x
  simp only [twistedFunAction_apply_one, inv_inv, inv_eq_one] at hx
  exact Units.ext hx

/-- If `μ` is nontrivial, `twistedFunAction μ` does not preserve pointwise products of functions. -/
theorem twistedFunAction_not_mul_preserving {μ : G → M → ℝˣ}
    (hnt : ∃ g : G, ∃ x : M, μ g x ≠ 1) :
    ∃ g : G, ∃ F₁ F₂ : M → ℝ,
      twistedFunAction μ g (F₁ * F₂) ≠ twistedFunAction μ g F₁ * twistedFunAction μ g F₂ := by
  rcases hnt with ⟨g, x, hne⟩
  refine ⟨g⁻¹, fun _ ↦ 1, fun _ ↦ 1, fun h ↦ hne ?_⟩
  have hx := congrFun h x
  simp only [Pi.mul_apply, mul_one, twistedFunAction_apply, inv_inv] at hx
  have hnz : ((μ g x : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Units.ne_zero (μ g x))
  have h1 : (μ g x : ℝ)⁻¹ = 1 := mul_left_cancel₀ hnz (by simpa using hx.symm)
  exact Units.ext (inv_eq_one.mp h1)

/-- If `μ` is nontrivial, `twistedFunAction μ` cannot be induced by pullback along any point
action `act : G → M → M`. -/
theorem twistedFunAction_not_induced_by_point_action {μ : G → M → ℝˣ}
    (hnt : ∃ g : G, ∃ x : M, μ g x ≠ 1) :
    ¬ ∃ act : G → M → M, ∀ g : G, ∀ F : M → ℝ, ∀ x : M,
      twistedFunAction μ g F x = F (act g x) := by
  rintro ⟨act, hact⟩
  rcases twistedFunAction_ne_one_of_nontrivial hnt with ⟨g, hg⟩
  apply hg
  funext x
  exact hact g (fun _ ↦ 1) x

end TwistedFunAction

/-! ### 4. Extended Manifold Carrier (`\eqref{twisted-xn1}`) -/

section ExtendedManifoldDefs

/-- The raw twisted action of `G` on `M × ℝˣ` given by `g • (x, u) = (g • x, u * μ g x)`. -/
def twistedProdAction {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (g : G)
    (p : M × ℝˣ) : M × ℝˣ :=
  (g • p.1, p.2 * μ g p.1)

@[simp]
theorem twistedProdAction_apply {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (g : G)
    (p : M × ℝˣ) :
    twistedProdAction μ g p = (g • p.1, p.2 * μ g p.1) := by
  rfl

theorem twistedProdAction_fst {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (g : G)
    (p : M × ℝˣ) :
    (twistedProdAction μ g p).1 = g • p.1 := by
  rfl

theorem twistedProdAction_snd {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (g : G)
    (p : M × ℝˣ) :
    (twistedProdAction μ g p).2 = p.2 * μ g p.1 := by
  rfl

/-- The extended manifold `M̂ = M × ℝˣ` associated with a multiplier `μ : G → M → ℝˣ`.
Parameterizing the type by `μ` allows equipping `ExtendedManifold μ` with the twisted smooth
action of `G` without introducing orphan instances on `M × ℝˣ`. -/
@[ext]
structure ExtendedManifold {G M : Type*} (μ : G → M → ℝˣ) where
  /-- The underlying point in the base manifold `M`. -/
  base : M
  /-- The added nonzero weight coordinate in `ℝˣ`. -/
  weight : ℝˣ

namespace ExtendedManifold

variable {G M : Type*} {μ : G → M → ℝˣ}

/-- The canonical projection `M̂ → M × ℝˣ` sending `p` to `(p.base, p.weight)`. -/
def toProd (p : ExtendedManifold μ) : M × ℝˣ :=
  (p.base, p.weight)

/-- Construct a point of `ExtendedManifold μ` from a pair in `M × ℝˣ`. -/
def ofProd (p : M × ℝˣ) : ExtendedManifold μ :=
  ⟨p.1, p.2⟩

/-- The canonical projection `π : M̂ → M` onto the base manifold. -/
def proj (p : ExtendedManifold μ) : M :=
  p.base

/-- The canonical bijection between `ExtendedManifold μ` and `M × ℝˣ`. -/
def equivProd : ExtendedManifold μ ≃ M × ℝˣ where
  toFun := toProd
  invFun := ofProd
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem toProd_mk (x : M) (u : ℝˣ) :
    toProd (⟨x, u⟩ : ExtendedManifold μ) = (x, u) := by
  rfl

@[simp]
theorem ofProd_apply (p : M × ℝˣ) :
    ofProd (μ := μ) p = ⟨p.1, p.2⟩ := by
  rfl

@[simp]
theorem proj_mk (x : M) (u : ℝˣ) :
    proj (⟨x, u⟩ : ExtendedManifold μ) = x := by
  rfl

theorem toProd_ofProd (p : M × ℝˣ) :
    toProd (ofProd (μ := μ) p) = p := by
  rfl

theorem ofProd_toProd (p : ExtendedManifold μ) :
    ofProd (toProd p) = p := by
  rfl

@[simp]
theorem equivProd_apply (p : ExtendedManifold μ) :
    equivProd p = (p.base, p.weight) := by
  rfl

@[simp]
theorem equivProd_symm_apply (p : M × ℝˣ) :
    equivProd.symm p = (⟨p.1, p.2⟩ : ExtendedManifold μ) := by
  rfl

@[simp]
theorem fst_toProd (p : ExtendedManifold μ) :
    (toProd p).1 = p.proj := by
  rfl

@[simp]
theorem snd_toProd (p : ExtendedManifold μ) :
    (toProd p).2 = p.weight := by
  rfl

end ExtendedManifold

end ExtendedManifoldDefs

section ExtendedManifoldTopology

variable {G M : Type*} [TopologicalSpace M] {μ : G → M → ℝˣ}

namespace ExtendedManifold

/-- The product topology on `ExtendedManifold μ`, induced from `M × ℝˣ` via `toProd`. -/
instance instTopologicalSpace : TopologicalSpace (ExtendedManifold μ) :=
  TopologicalSpace.induced toProd inferInstance

/-- The canonical homeomorphism `ExtendedManifold μ ≃ₜ M × ℝˣ`. -/
def homeomorphProd : ExtendedManifold μ ≃ₜ M × ℝˣ where
  toEquiv := equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem coe_homeomorphProd :
    ⇑(homeomorphProd (μ := μ)) = toProd := by
  rfl

@[simp]
theorem coe_homeomorphProd_symm :
    ⇑(homeomorphProd (μ := μ)).symm = ofProd := by
  rfl

@[simp]
theorem homeomorphProd_toEquiv :
    (homeomorphProd (μ := μ)).toEquiv = equivProd := by
  rfl

/-- `ExtendedManifold μ` is Hausdorff whenever `M` is Hausdorff. -/
instance instT2Space [T2Space M] : T2Space (ExtendedManifold μ) :=
  (homeomorphProd (μ := μ)).isEmbedding.t2Space

/-- `ExtendedManifold μ` is second-countable whenever `M` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology M] :
    SecondCountableTopology (ExtendedManifold μ) := by
  have : SecondCountableTopology ℝˣ :=
    (Units.isOpenEmbedding_val (R := ℝ)).isEmbedding.secondCountableTopology
  exact (homeomorphProd (μ := μ)).isInducing.secondCountableTopology

end ExtendedManifold

end ExtendedManifoldTopology

section ExtendedManifoldSmooth

variable {F H' G M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H' M] {μ : G → M → ℝˣ}

namespace ExtendedManifold

/-- The charted-space structure on `ExtendedManifold μ` pulled back from `M × ℝˣ` along
`homeomorphProd`. -/
noncomputable instance instChartedSpace : ChartedSpace (ModelProd H' ℝ) (ExtendedManifold μ) :=
  (homeomorphProd (μ := μ)).pullbackChartedSpace (H := ModelProd H' ℝ)

/-- `ExtendedManifold μ` is a `C^n` manifold modelled on `J.prod 𝓘(ℝ, ℝ)` whenever `M` is a
`C^n` manifold modelled on `J`. -/
instance instIsManifold {J : ModelWithCorners ℝ F H'} {n : ℕ∞ω} [IsManifold J n M] :
    IsManifold (J.prod 𝓘(ℝ, ℝ)) n (ExtendedManifold μ) :=
  (homeomorphProd (μ := μ)).pullback_isManifold (J.prod 𝓘(ℝ, ℝ)) n

/-- The canonical `C^∞` diffeomorphism between `ExtendedManifold μ` and `M × ℝˣ`. -/
noncomputable def diffeomorphProd (J : ModelWithCorners ℝ F H') :
    ExtendedManifold μ ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), J.prod 𝓘(ℝ, ℝ)⟯ (M × ℝˣ) :=
  (homeomorphProd (μ := μ)).pullbackDiffeomorph (J.prod 𝓘(ℝ, ℝ)) ∞

@[simp]
theorem coe_diffeomorphProd (J : ModelWithCorners ℝ F H') :
    ⇑(diffeomorphProd (μ := μ) J) = toProd := by
  rw [diffeomorphProd, Homeomorph.coe_pullbackDiffeomorph, coe_homeomorphProd]

@[simp]
theorem coe_diffeomorphProd_symm (J : ModelWithCorners ℝ F H') :
    ⇑(diffeomorphProd (μ := μ) J).symm = ofProd := by
  rw [diffeomorphProd, Homeomorph.coe_pullbackDiffeomorph_symm, coe_homeomorphProd_symm]

@[simp]
theorem diffeomorphProd_toHomeomorph (J : ModelWithCorners ℝ F H') :
    (diffeomorphProd (μ := μ) J).toHomeomorph = homeomorphProd := by
  rw [diffeomorphProd, Homeomorph.pullbackDiffeomorph_toHomeomorph]

/-- The canonical projection `proj : ExtendedManifold μ → M` is `C^∞`. -/
theorem contMDiff_proj {J : ModelWithCorners ℝ F H'} :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) J ∞ (proj (μ := μ)) := by
  have h : (proj (μ := μ)) = Prod.fst ∘ ⇑(diffeomorphProd (μ := μ) J) := by
    ext p
    simp
  rw [h]
  exact contMDiff_fst.comp (diffeomorphProd (μ := μ) J).contMDiff

/-- The weight coordinate `weight : ExtendedManifold μ → ℝˣ` is `C^∞`. -/
theorem contMDiff_weight {J : ModelWithCorners ℝ F H'} :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (weight (μ := μ)) := by
  have h : (weight (μ := μ)) = Prod.snd ∘ ⇑(diffeomorphProd (μ := μ) J) := by
    ext p
    simp
  rw [h]
  exact contMDiff_snd.comp (diffeomorphProd (μ := μ) J).contMDiff

/-- A map into `ExtendedManifold μ` is `C^∞` whenever its base and weight components are `C^∞`. -/
theorem contMDiff_mk {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {f : N → M} {u : N → ℝˣ}
    (hf : ContMDiff I J ∞ f) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff I (J.prod 𝓘(ℝ, ℝ)) ∞ (fun y : N ↦ (⟨f y, u y⟩ : ExtendedManifold μ)) := by
  have h : (fun y : N ↦ (⟨f y, u y⟩ : ExtendedManifold μ)) =
      ⇑(diffeomorphProd (μ := μ) J).symm ∘ fun y ↦ (f y, u y) := by
    ext y <;> simp
  rw [h]
  exact (diffeomorphProd (μ := μ) J).symm.contMDiff.comp (hf.prodMk hu)

end ExtendedManifold

end ExtendedManifoldSmooth

end Papers.arxiv_2601_06660
