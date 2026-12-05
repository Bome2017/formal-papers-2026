module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Deutsch, Samuele Riccò, "A regularity
   result for $BV^{\mathcal{A}}(Ω)$", arXiv:2605.19504, https://arxiv.org/abs/2605.19504.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Normed.Module.Complexification

/-!
# Core Definitions for $BV^{\mathcal{A}}(\Omega)$ and First-Order Differential Operators

This module introduces the paper's core definitions from Sections 2 and 3 of Deutsch–Riccò
(`arXiv:2605.19504`), built on canonical `Mathlib` and `TauCeti` carriers:

- `HomogeneousPDO`: constant-coefficient homogeneous linear differential operators of order `k`
  on $\mathbb{R}^n$ with real and complex principal symbols (`realSymbol`, `complexSymbol`),
  constant rank, $\mathbb{R}$- and $\mathbb{C}$-ellipticity, and the algebraic mixing condition.
- `FirstOrderPDO`: coordinate-free first-order homogeneous linear differential operators between
  finite-dimensional real Euclidean spaces, together with their distributional action `applyDist`,
  vector-valued test pairing `pairedDist`, total variation `totalVariationOn`, the space
  `MemBVA` ($BV^{\mathcal{A}}(\Omega; V)$), directional spectrum `directionalSpectrum`,
  rank-one vectors `rankOneVectors`, active target subspace `imageSubspace`, and the rank-one
  property `IsRankOne`.
-/

public section

noncomputable section

open scoped Distributions ENNReal RealInnerProductSpace TensorProduct LineDeriv
open MeasureTheory TopologicalSpace Set

namespace Papers.arxiv_2605_19504

/-! ### Multi-indices and Homogeneous Order-`k` Differential Operators (Section 2) -/

/-- The finite type of `n`-dimensional multi-indices `α : Fin n → ℕ` of total order `k`. -/
abbrev MultiIndex (n k : ℕ) : Type :=
  {α : Fin n → ℕ // ∑ i : Fin n, α i = k}

/-- Monomial `ξ ^ α = ∏ i, (ξ i) ^ (α i)` evaluated over a commutative monoid `𝕜`. -/
def multiIndexPow {n k : ℕ} {𝕜 : Type*} [CommMonoid 𝕜]
    (ξ : Fin n → 𝕜) (α : MultiIndex n k) : 𝕜 :=
  ∏ i : Fin n, (ξ i) ^ (α.1 i)

theorem multiIndexPow_def {n k : ℕ} {𝕜 : Type*} [CommMonoid 𝕜]
    (ξ : Fin n → 𝕜) (α : MultiIndex n k) :
    multiIndexPow ξ α = ∏ i : Fin n, (ξ i) ^ (α.1 i) := by rfl

@[simp]
theorem multiIndexPow_smul {n k : ℕ} {𝕜 : Type*} [CommMonoid 𝕜]
    (c : 𝕜) (ξ : Fin n → 𝕜) (α : MultiIndex n k) :
    multiIndexPow (fun i => c * ξ i) α = c ^ k * multiIndexPow ξ α := by
  simp only [multiIndexPow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, α.2]

/-- Fintype instance on `MultiIndex n k`. -/
scoped instance instFintypeMultiIndex (n k : ℕ) : Fintype (MultiIndex n k) := by
  have hfin : Finite (MultiIndex n k) := by
    let f : MultiIndex n k → (Fin n → Fin (k + 1)) := fun α i =>
      ⟨α.1 i, Nat.lt_succ_of_le (by
        have h := Finset.single_le_sum (fun j _ => Nat.zero_le (α.1 j)) (Finset.mem_univ i)
        omega)⟩
    refine Finite.of_injective f fun α β h => Subtype.ext <| funext fun i => ?_
    exact congrArg Fin.val (congrFun h i)
  exact @Fintype.ofFinite _ hfin

/-- A homogeneous linear partial differential operator of order `k` on `ℝ^n` with constant
coefficients `A_α ∈ Lin(V; W)` (Section 2, eq. (2.1)). -/
@[ext]
structure HomogeneousPDO (n k : ℕ) (V W : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- Constant coefficient operator `A_α : V →L[ℝ] W` for each multi-index `|α| = k`. -/
  coeff : MultiIndex n k → (V →L[ℝ] W)

namespace HomogeneousPDO

variable {n k : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Real principal symbol `𝔸(ξ) = ∑_{|α|=k} ξ^α A_α : V →L[ℝ] W`. -/
def realSymbol (A : HomogeneousPDO n k V W) (ξ : EuclideanSpace ℝ (Fin n)) : V →L[ℝ] W :=
  ∑ α : MultiIndex n k, multiIndexPow (fun i => ξ i) α • A.coeff α

theorem realSymbol_def (A : HomogeneousPDO n k V W) (ξ : EuclideanSpace ℝ (Fin n)) :
    A.realSymbol ξ = ∑ α : MultiIndex n k, multiIndexPow (fun i => ξ i) α • A.coeff α := by rfl

@[simp]
theorem realSymbol_apply (A : HomogeneousPDO n k V W) (ξ : EuclideanSpace ℝ (Fin n)) (v : V) :
    A.realSymbol ξ v = ∑ α : MultiIndex n k, multiIndexPow (fun i => ξ i) α • A.coeff α v := by
  simp [realSymbol]

@[simp]
theorem realSymbol_smul (A : HomogeneousPDO n k V W) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    A.realSymbol (c • ξ) = c ^ k • A.realSymbol ξ := by
  ext v
  simp only [realSymbol_apply, FunLike.coe_smul, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul, multiIndexPow_smul, mul_smul, Finset.smul_sum]

/-- Complexified principal symbol `𝔸_ℂ(ξ) = ∑_{|α|=k} ξ^α A_α^ℂ` acting on
`TauCeti.Complexification V →L[ℂ] TauCeti.Complexification W`. -/
def complexSymbol (A : HomogeneousPDO n k V W) (ξ : EuclideanSpace ℂ (Fin n)) :
    TauCeti.Complexification V →L[ℂ] TauCeti.Complexification W :=
  ∑ α : MultiIndex n k, multiIndexPow (fun i => ξ i) α • (A.coeff α).complexify

theorem complexSymbol_def (A : HomogeneousPDO n k V W) (ξ : EuclideanSpace ℂ (Fin n)) :
    A.complexSymbol ξ =
      ∑ α : MultiIndex n k, multiIndexPow (fun i => ξ i) α • (A.coeff α).complexify := by rfl

@[simp]
theorem complexSymbol_apply (A : HomogeneousPDO n k V W) (ξ : EuclideanSpace ℂ (Fin n))
    (v : TauCeti.Complexification V) :
    A.complexSymbol ξ v =
      ∑ α : MultiIndex n k, multiIndexPow (fun i => ξ i) α • (A.coeff α).complexify v := by
  simp [complexSymbol]

@[simp]
theorem complexSymbol_smul (A : HomogeneousPDO n k V W) (c : ℂ)
    (ξ : EuclideanSpace ℂ (Fin n)) :
    A.complexSymbol (c • ξ) = c ^ k • A.complexSymbol ξ := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [complexSymbol_apply, FunLike.coe_smul, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul, multiIndexPow_smul, mul_smul, Finset.smul_sum]

/-- Real constant-rank condition (Definition 2.1 for `𝕂 = ℝ`). -/
def HasRealConstantRank (A : HomogeneousPDO n k V W) : Prop :=
  ∃ r : ℕ, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
    Module.finrank ℝ (LinearMap.range (A.realSymbol ξ).toLinearMap) = r

theorem hasRealConstantRank_def (A : HomogeneousPDO n k V W) :
    A.HasRealConstantRank =
      (∃ r : ℕ, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
        Module.finrank ℝ (LinearMap.range (A.realSymbol ξ).toLinearMap) = r) := by rfl

/-- Complex constant-rank condition (Definition 2.1 for `𝕂 = ℂ`). -/
def HasComplexConstantRank (A : HomogeneousPDO n k V W) : Prop :=
  ∃ r : ℕ, ∀ ξ : EuclideanSpace ℂ (Fin n), ξ ≠ 0 →
    Module.finrank ℂ (LinearMap.range (A.complexSymbol ξ).toLinearMap) = r

theorem hasComplexConstantRank_def (A : HomogeneousPDO n k V W) :
    A.HasComplexConstantRank =
      (∃ r : ℕ, ∀ ξ : EuclideanSpace ℂ (Fin n), ξ ≠ 0 →
        Module.finrank ℂ (LinearMap.range (A.complexSymbol ξ).toLinearMap) = r) := by rfl

/-- `ℝ`-ellipticity (Definition 2.2 for `𝕂 = ℝ`): `ker(𝔸(ξ)) = {0}` for all `ξ ∈ ℝ^n \ {0}`. -/
def IsRealElliptic (A : HomogeneousPDO n k V W) : Prop :=
  ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
    LinearMap.ker (A.realSymbol ξ).toLinearMap = ⊥

theorem isRealElliptic_iff (A : HomogeneousPDO n k V W) :
    A.IsRealElliptic ↔ ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → ∀ v : V,
      A.realSymbol ξ v = 0 → v = 0 := by
  simp only [IsRealElliptic, Submodule.eq_bot_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- `ℂ`-ellipticity (Definition 2.2 for `𝕂 = ℂ`): `ker(𝔸_ℂ(ξ)) = {0}` for all
`ξ ∈ ℂ^n \ {0}`. -/
def IsComplexElliptic (A : HomogeneousPDO n k V W) : Prop :=
  ∀ ξ : EuclideanSpace ℂ (Fin n), ξ ≠ 0 →
    LinearMap.ker (A.complexSymbol ξ).toLinearMap = ⊥

theorem isComplexElliptic_iff (A : HomogeneousPDO n k V W) :
    A.IsComplexElliptic ↔ ∀ ξ : EuclideanSpace ℂ (Fin n), ξ ≠ 0 →
      ∀ v : TauCeti.Complexification V, A.complexSymbol ξ v = 0 → v = 0 := by
  simp only [IsComplexElliptic, Submodule.eq_bot_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- Algebraic mixing condition `(m)` (Definition 2.3): the intersection over all hyperplanes
`π ≤ ℝ^n` of dimension `n - 1` of `span {𝔸(η) v | η ∈ π, v ∈ V}` is `{0}`. -/
def SatisfiesMixing (A : HomogeneousPDO n k V W) : Prop :=
  (⨅ (π : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (_ : Module.finrank ℝ π = n - 1),
    Submodule.span ℝ {w : W | ∃ η ∈ π, ∃ v : V, A.realSymbol η v = w}) = ⊥

theorem satisfiesMixing_def (A : HomogeneousPDO n k V W) :
    A.SatisfiesMixing =
      ((⨅ (π : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
          (_ : Module.finrank ℝ π = n - 1),
        Submodule.span ℝ {w : W | ∃ η ∈ π, ∃ v : V, A.realSymbol η v = w}) = ⊥) := by rfl

end HomogeneousPDO

/-! ### First-Order Homogeneous Differential Operators (Sections 2 & 3) -/

/-- A first-order homogeneous linear constant-coefficient differential operator acting from
`V`-valued to `W`-valued distributions on an inner product space `E`, encoded by its linear
principal symbol `symbol : E →L[ℝ] (V →L[ℝ] W)`. -/
@[ext]
structure FirstOrderPDO (E V W : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- Principal symbol `ξ ↦ 𝔸(ξ) ∈ Lin(V; W)`. -/
  symbol : E →L[ℝ] (V →L[ℝ] W)

namespace FirstOrderPDO

section LinearAlgebra

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Construct a `FirstOrderPDO` on `ℝ^n` from coordinate coefficient operators `A_1, ..., A_n`
(Section 3, eq. (3.1)). -/
def ofCoeffs {n : ℕ} (coeffs : Fin n → (V →L[ℝ] W)) :
    FirstOrderPDO (EuclideanSpace ℝ (Fin n)) V W where
  symbol := ∑ i : Fin n, (EuclideanSpace.proj i).smulRight (coeffs i)

@[simp]
theorem ofCoeffs_symbol_apply {n : ℕ} (coeffs : Fin n → (V →L[ℝ] W))
    (ξ : EuclideanSpace ℝ (Fin n)) (v : V) :
    (ofCoeffs coeffs).symbol ξ v = ∑ i : Fin n, ξ i • coeffs i v := by
  simp [ofCoeffs]

/-- Convert a `FirstOrderPDO` on `ℝ^n` to a `HomogeneousPDO n 1 V W`. -/
def toHomogeneousPDO {n : ℕ} (A : FirstOrderPDO (EuclideanSpace ℝ (Fin n)) V W) :
    HomogeneousPDO n 1 V W where
  coeff α :=
    if h : ∃ i : Fin n, α.1 i = 1 then
      A.symbol (EuclideanSpace.single h.choose 1)
    else 0

private lemma exists_unique_one_of_sum_eq_one {n : ℕ} (α : MultiIndex n 1) :
    ∃! i : Fin n, α.1 i = 1 ∧ ∀ j : Fin n, j ≠ i → α.1 j = 0 := by
  have hsum : ∑ i : Fin n, α.1 i = 1 := α.2
  obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, α.1 i ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ i : Fin n, α.1 i = 0 := Finset.sum_eq_zero h
    omega
  have hi_le : α.1 i ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (α.1 j)) (Finset.mem_univ i)
    omega
  have hi1 : α.1 i = 1 := by omega
  have hzero : ∀ j : Fin n, j ≠ i → α.1 j = 0 := by
    intro j hj
    have hsplit : α.1 j + α.1 i ≤ ∑ k : Fin n, α.1 k := by
      rw [← Finset.sum_pair hj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    omega
  refine ⟨i, ⟨hi1, hzero⟩, fun j ⟨hj1, _⟩ => ?_⟩
  by_contra hji
  have := hzero j hji
  omega

/-- The real principal symbol of `A.toHomogeneousPDO` agrees with `A.symbol`. -/
@[simp]
theorem toHomogeneousPDO_realSymbol {n : ℕ} (A : FirstOrderPDO (EuclideanSpace ℝ (Fin n)) V W)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toHomogeneousPDO.realSymbol ξ = A.symbol ξ := by
  ext v
  simp only [HomogeneousPDO.realSymbol_apply, toHomogeneousPDO]
  let singleIdx : Fin n → MultiIndex n 1 := fun i =>
    ⟨fun j => if j = i then 1 else 0, by simp⟩
  have hsingle_bij : Function.Bijective singleIdx := by
    refine ⟨fun i j hij => ?_, fun α => ?_⟩
    · have := congrFun (congrArg Subtype.val hij) i
      by_contra hne
      simp [singleIdx, hne] at this
    · obtain ⟨i, ⟨hi1, hzero⟩, _⟩ := exists_unique_one_of_sum_eq_one α
      refine ⟨i, Subtype.ext <| funext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [singleIdx, hi1]
      · simp [singleIdx, hji, hzero j hji]
  let e : Fin n ≃ MultiIndex n 1 := Equiv.ofBijective singleIdx hsingle_bij
  have hsum : ∑ α : MultiIndex n 1, multiIndexPow (fun i => ξ i) α •
      (if h : ∃ i, α.1 i = 1 then A.symbol (EuclideanSpace.single h.choose 1) else 0) v =
      ∑ i : Fin n, ξ i • A.symbol (EuclideanSpace.single i 1) v := by
    refine Fintype.sum_equiv e.symm _ _ fun α => ?_
    set i := e.symm α
    have hα : singleIdx i = α := e.apply_symm_apply α
    have hex : ∃ j, α.1 j = 1 := ⟨i, by rw [← hα]; simp [singleIdx]⟩
    have hchoose : hex.choose = i := by
      have hc : (singleIdx i).1 hex.choose = 1 := by
        rw [congrFun (congrArg Subtype.val hα) hex.choose]
        exact hex.choose_spec
      by_contra hne
      simp [singleIdx, hne] at hc
    have hpow : multiIndexPow (fun j => ξ j) α = ξ i := by
      rw [← hα, multiIndexPow_def]
      rw [Finset.prod_eq_single i]
      · simp [singleIdx]
      · intro j _ hji; simp [singleIdx, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [hex, ↓reduceDIte, hchoose, hpow]
  rw [hsum]
  have hdecomp : ξ = ∑ i : Fin n, ξ i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hdecomp]
  simp [map_sum, map_smul]

/-- Complexified principal symbol `𝔸_ℂ(ξ) : Complexification V →L[ℂ] Complexification W`
for `ξ : Complexification E`. -/
def complexSymbol (A : FirstOrderPDO E V W) (ξ : TauCeti.Complexification E) :
    TauCeti.Complexification V →L[ℂ] TauCeti.Complexification W :=
  (A.symbol ξ.re).complexify + Complex.I • (A.symbol ξ.im).complexify

theorem complexSymbol_def (A : FirstOrderPDO E V W) (ξ : TauCeti.Complexification E) :
    A.complexSymbol ξ =
      (A.symbol ξ.re).complexify + Complex.I • (A.symbol ξ.im).complexify := by rfl

@[simp]
theorem complexSymbol_apply_re (A : FirstOrderPDO E V W)
    (ξ : TauCeti.Complexification E) (v : TauCeti.Complexification V) :
    (A.complexSymbol ξ v).re = A.symbol ξ.re v.re - A.symbol ξ.im v.im := by
  simp [complexSymbol, TauCeti.Complexification.add_re, TauCeti.Complexification.smul_re,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    sub_eq_add_neg]

@[simp]
theorem complexSymbol_apply_im (A : FirstOrderPDO E V W)
    (ξ : TauCeti.Complexification E) (v : TauCeti.Complexification V) :
    (A.complexSymbol ξ v).im = A.symbol ξ.re v.im + A.symbol ξ.im v.re := by
  simp [complexSymbol, TauCeti.Complexification.add_im, TauCeti.Complexification.smul_im,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]

/-- `ℝ`-ellipticity for a first-order operator: `ker(𝔸(ξ)) = {0}` for all `ξ ∈ E \ {0}`. -/
def IsRealElliptic (A : FirstOrderPDO E V W) : Prop :=
  ∀ ξ : E, ξ ≠ 0 → LinearMap.ker (A.symbol ξ).toLinearMap = ⊥

theorem isRealElliptic_iff (A : FirstOrderPDO E V W) :
    A.IsRealElliptic ↔ ∀ ξ : E, ξ ≠ 0 → ∀ v : V, A.symbol ξ v = 0 → v = 0 := by
  simp only [IsRealElliptic, Submodule.eq_bot_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- `ℂ`-ellipticity for a first-order operator: `ker(𝔸_ℂ(ξ)) = {0}` for all
`ξ ∈ E_ℂ \ {0}`. -/
def IsComplexElliptic (A : FirstOrderPDO E V W) : Prop :=
  ∀ ξ : TauCeti.Complexification E, ξ ≠ 0 →
    LinearMap.ker (A.complexSymbol ξ).toLinearMap = ⊥

theorem isComplexElliptic_iff (A : FirstOrderPDO E V W) :
    A.IsComplexElliptic ↔ ∀ ξ : TauCeti.Complexification E, ξ ≠ 0 →
      ∀ v : TauCeti.Complexification V, A.complexSymbol ξ v = 0 → v = 0 := by
  simp only [IsComplexElliptic, Submodule.eq_bot_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- Algebraic mixing condition `(m)` for a first-order operator on `E` (Definition 2.3). -/
def SatisfiesMixing (A : FirstOrderPDO E V W) : Prop :=
  (⨅ (π : Submodule ℝ E) (_ : Module.finrank ℝ π = Module.finrank ℝ E - 1),
    Submodule.span ℝ {w : W | ∃ η ∈ π, ∃ v : V, A.symbol η v = w}) = ⊥

theorem satisfiesMixing_def (A : FirstOrderPDO E V W) :
    A.SatisfiesMixing =
      ((⨅ (π : Submodule ℝ E) (_ : Module.finrank ℝ π = Module.finrank ℝ E - 1),
        Submodule.span ℝ {w : W | ∃ η ∈ π, ∃ v : V, A.symbol η v = w}) = ⊥) := by rfl

/-- Associated bilinear map `f_𝒜(ξ, v) = 𝔸(ξ) v` (Section 3). -/
def bilinearMap (A : FirstOrderPDO E V W) : E →ₗ[ℝ] V →ₗ[ℝ] W where
  toFun ξ := (A.symbol ξ).toLinearMap
  map_add' ξ₁ ξ₂ := by ext v; simp
  map_smul' c ξ := by ext v; simp

@[simp]
theorem bilinearMap_apply (A : FirstOrderPDO E V W) (ξ : E) (v : V) :
    A.bilinearMap ξ v = A.symbol ξ v := by rfl

/-- Tensor lift `\overline{f_𝒜} : E ⊗[ℝ] V →ₗ[ℝ] W` (Section 3). -/
def tensorLift (A : FirstOrderPDO E V W) : E ⊗[ℝ] V →ₗ[ℝ] W :=
  TensorProduct.lift A.bilinearMap

@[simp]
theorem tensorLift_tmul (A : FirstOrderPDO E V W) (ξ : E) (v : V) :
    A.tensorLift (ξ ⊗ₜ[ℝ] v) = A.symbol ξ v := by rfl

/-- Pullback map `g_𝒜 : W^* →ₗ[ℝ] (E ⊗[ℝ] V)^*`, `w^* ↦ w^* ∘ \overline{f_𝒜}`
(Section 3, eq. (3.2)). -/
def pullback (A : FirstOrderPDO E V W) :
    Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ (E ⊗[ℝ] V) :=
  A.tensorLift.dualMap

@[simp]
theorem pullback_apply_tmul (A : FirstOrderPDO E V W) (w' : Module.Dual ℝ W) (ξ : E) (v : V) :
    A.pullback w' (ξ ⊗ₜ[ℝ] v) = w' (A.symbol ξ v) := by rfl

/-- Active target subspace `W_𝒜 = span (⋃_{‖ξ‖ = 1} Im 𝔸(ξ))` (Section 3). -/
def imageSubspace (A : FirstOrderPDO E V W) : Submodule ℝ W :=
  Submodule.span ℝ {w : W | ∃ ξ : E, ‖ξ‖ = 1 ∧ ∃ v : V, A.symbol ξ v = w}

theorem imageSubspace_def (A : FirstOrderPDO E V W) :
    A.imageSubspace =
      Submodule.span ℝ {w : W | ∃ ξ : E, ‖ξ‖ = 1 ∧ ∃ v : V, A.symbol ξ v = w} := by rfl

/-- For any `ξ : E` and `v : V`, `A.symbol ξ v ∈ A.imageSubspace`. -/
theorem symbol_mem_imageSubspace (A : FirstOrderPDO E V W) (ξ : E) (v : V) :
    A.symbol ξ v ∈ A.imageSubspace := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    have hunit : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hξ),
        inv_mul_cancel₀ hnorm]
    have hmem : A.symbol (‖ξ‖⁻¹ • ξ) v ∈ A.imageSubspace :=
      Submodule.subset_span ⟨‖ξ‖⁻¹ • ξ, hunit, v, rfl⟩
    have hsmul : ‖ξ‖ • A.symbol (‖ξ‖⁻¹ • ξ) v = A.symbol ξ v := by
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_inv_smul₀ hnorm]
    rw [← hsmul]
    exact A.imageSubspace.smul_mem ‖ξ‖ hmem

/-- `imageSubspace` equals the span of all `A.symbol ξ v` as `(ξ, v)` ranges over `E × V`. -/
theorem imageSubspace_eq_span_all (A : FirstOrderPDO E V W) :
    A.imageSubspace = Submodule.span ℝ {w : W | ∃ ξ : E, ∃ v : V, A.symbol ξ v = w} := by
  refine le_antisymm ?_ ?_
  · exact Submodule.span_mono fun w ⟨ξ, _, v, hw⟩ => ⟨ξ, v, hw⟩
  · rw [Submodule.span_le]
    rintro w ⟨ξ, v, rfl⟩
    exact A.symbol_mem_imageSubspace ξ v

/-- Restriction of a continuous linear functional `w' : StrongDual ℝ W` to `A.imageSubspace`. -/
def restrictToImageDual (A : FirstOrderPDO E V W) :
    StrongDual ℝ W →ₗ[ℝ] StrongDual ℝ A.imageSubspace where
  toFun w' := w'.comp A.imageSubspace.subtypeL
  map_add' w₁ w₂ := by ext x; simp
  map_smul' c w := by ext x; simp

@[simp]
theorem restrictToImageDual_apply (A : FirstOrderPDO E V W)
    (w' : StrongDual ℝ W) (x : A.imageSubspace) :
    A.restrictToImageDual w' x = w' (x : W) := by rfl

end LinearAlgebra

section InnerProduct

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Directional spectrum `∂σ(𝒜)` (Definition 2.6): pairs `(ξ, v^*) ∈ E × V^*` for which
there exists `w^* ∈ W^*` satisfying `⟨w^*, 𝔸(η) v⟩ = ⟨ξ, η⟩ ⟨v^*, v⟩` for all `(η, v)`. -/
def directionalSpectrum (A : FirstOrderPDO E V W) : Set (E × StrongDual ℝ V) :=
  {p | ∃ w' : StrongDual ℝ W, ∀ (η : E) (v : V), w' (A.symbol η v) = ⟪p.1, η⟫ * p.2 v}

theorem mem_directionalSpectrum_iff (A : FirstOrderPDO E V W) (ξ : E) (v' : StrongDual ℝ V) :
    (ξ, v') ∈ A.directionalSpectrum ↔
      ∃ w' : StrongDual ℝ W, ∀ (η : E) (v : V), w' (A.symbol η v) = ⟪ξ, η⟫ * v' v := by
  rfl

/-- Nondegenerate directional spectrum `∂σ^×(𝒜)`: pairs `(ξ, v^*) ∈ ∂σ(𝒜)` with
`ξ ≠ 0` and `v^* ≠ 0`. -/
def nondegenerateDirectionalSpectrum (A : FirstOrderPDO E V W) : Set (E × StrongDual ℝ V) :=
  {p ∈ A.directionalSpectrum | p.1 ≠ 0 ∧ p.2 ≠ 0}

theorem mem_nondegenerateDirectionalSpectrum_iff (A : FirstOrderPDO E V W)
    (ξ : E) (v' : StrongDual ℝ V) :
    (ξ, v') ∈ A.nondegenerateDirectionalSpectrum ↔
      (ξ, v') ∈ A.directionalSpectrum ∧ ξ ≠ 0 ∧ v' ≠ 0 := by
  rfl

/-- Set of rank-one vectors `𝒜_1^⊗ ⊆ W^*` (Section 3): functionals `w^* ∈ W^*` whose pullback
`g_𝒜(w^*)` is a rank-one tensor `⟨ξ, ·⟩ ⊗ v^*`. -/
def rankOneVectors (A : FirstOrderPDO E V W) : Set (StrongDual ℝ W) :=
  {w' | ∃ (ξ : E) (v' : StrongDual ℝ V),
    ∀ (η : E) (v : V), w' (A.symbol η v) = ⟪ξ, η⟫ * v' v}

theorem mem_rankOneVectors_iff (A : FirstOrderPDO E V W) (w' : StrongDual ℝ W) :
    w' ∈ A.rankOneVectors ↔
      ∃ (ξ : E) (v' : StrongDual ℝ V),
        ∀ (η : E) (v : V), w' (A.symbol η v) = ⟪ξ, η⟫ * v' v := by
  rfl

/-- Rank-one property (Definition 3.1): `span 𝒜_1^⊗ = (W_𝒜)^*`, i.e., restrictions of rank-one
vectors span the dual space `(W_𝒜)^*`. -/
def IsRankOne (A : FirstOrderPDO E V W) : Prop :=
  Submodule.span ℝ (A.restrictToImageDual '' A.rankOneVectors) = ⊤

theorem isRankOne_def (A : FirstOrderPDO E V W) :
    A.IsRankOne = (Submodule.span ℝ (A.restrictToImageDual '' A.rankOneVectors) = ⊤) := by rfl

end InnerProduct

section DistributionalAction

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Distributional action `𝒜 u ∈ 𝓓'(Ω, W)` of a first-order operator `A` on `u ∈ 𝓓'(Ω, V)`,
computed using the standard orthonormal basis of `E`:
`𝒜 u = ∑_i A(e_i) ∂_{e_i} u`. -/
def applyDist (A : FirstOrderPDO E V W) (Ω : Opens E) (u : 𝓓'(Ω, V)) : 𝓓'(Ω, W) :=
  ∑ i : Fin (Module.finrank ℝ E),
    Distribution.mapCLM (A.symbol (stdOrthonormalBasis ℝ E i))
      (∂_{stdOrthonormalBasis ℝ E i} u)

theorem applyDist_apply (A : FirstOrderPDO E V W) (Ω : Opens E) (u : 𝓓'(Ω, V))
    (φ : 𝓓(Ω, ℝ)) :
    A.applyDist Ω u φ =
      ∑ i : Fin (Module.finrank ℝ E),
        A.symbol (stdOrthonormalBasis ℝ E i) (u (-∂_{stdOrthonormalBasis ℝ E i} φ)) := by
  simp [applyDist, Distribution.lineDerivOp_apply_apply]

end DistributionalAction

section PairedDist

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Pairing of the `W`-valued distribution `𝒜 u` against `W`-valued test functions `Φ ∈ 𝓓(Ω, W)`,
defined via `Φ ↦ ∑_j ⟨e_j, (𝒜 u)(⟨e_j, Φ⟩)⟩`. Its `Distribution.mass` equals the total variation
`|𝒜 u|(Ω)` of `𝒜 u` as a `W`-valued Radon measure. -/
def pairedDist (A : FirstOrderPDO E V W) (Ω : Opens E) (u : 𝓓'(Ω, V)) : 𝓓(Ω, W) →L[ℝ] ℝ :=
  ∑ j : Fin (Module.finrank ℝ W),
    { toLinearMap :=
        (innerSL ℝ (stdOrthonormalBasis ℝ W j)).toLinearMap.comp
          ((A.applyDist Ω u).toLinearMap.comp
            (TestFunction.postcompCLM (innerSL ℝ (stdOrthonormalBasis ℝ W j))).toLinearMap)
      cont :=
        (innerSL ℝ (stdOrthonormalBasis ℝ W j)).continuous.comp
          ((A.applyDist Ω u).continuous.comp
            (TestFunction.postcompCLM (innerSL ℝ (stdOrthonormalBasis ℝ W j))).continuous) }

theorem pairedDist_apply (A : FirstOrderPDO E V W) (Ω : Opens E) (u : 𝓓'(Ω, V))
    (Φ : 𝓓(Ω, W)) :
    A.pairedDist Ω u Φ =
      ∑ j : Fin (Module.finrank ℝ W),
        ⟪stdOrthonormalBasis ℝ W j,
          A.applyDist Ω u
            (TestFunction.postcompCLM (innerSL ℝ (stdOrthonormalBasis ℝ W j)) Φ)⟫ := by
  simp only [pairedDist, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  rfl

/-- Evaluating `pairedDist` on a rank-one test function `x ↦ φ(x) • w` reproduces
`⟪w, (𝒜 u)(φ)⟫`. -/
theorem pairedDist_smulRight (A : FirstOrderPDO E V W) (Ω : Opens E) (u : 𝓓'(Ω, V))
    (φ : 𝓓(Ω, ℝ)) (w : W) :
    A.pairedDist Ω u
      (TestFunction.postcompCLM (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) φ) =
      ⟪w, A.applyDist Ω u φ⟫ := by
  rw [pairedDist_apply]
  let b := stdOrthonormalBasis ℝ W
  have hterm : ∀ j : Fin (Module.finrank ℝ W),
      TestFunction.postcompCLM (innerSL ℝ (b j))
        (TestFunction.postcompCLM (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) φ) =
        ⟪b j, w⟫ • φ := by
    intro j
    ext x
    simp [TestFunction.postcompCLM_apply, Function.comp_apply, inner_smul_right, mul_comm]
  change ∑ j : Fin (Module.finrank ℝ W),
      ⟪b j, A.applyDist Ω u (TestFunction.postcompCLM (innerSL ℝ (b j))
        (TestFunction.postcompCLM (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) φ))⟫ = _
  simp_rw [hterm, map_smul, inner_smul_right]
  have hparseval := b.sum_inner_mul_inner w (A.applyDist Ω u φ)
  simpa only [real_inner_comm (b _) w] using hparseval

/-- Total variation `|𝒜 u|(Ω) ∈ [0, ∞]` of the distribution `𝒜 u` on `Ω` as a `W`-valued
Radon measure, defined via `Distribution.mass` of `A.pairedDist Ω u`. -/
def totalVariationOn (A : FirstOrderPDO E V W) (Ω : Opens E) (u : 𝓓'(Ω, V)) : ℝ≥0∞ :=
  Distribution.mass (A.pairedDist Ω u)

theorem totalVariationOn_def (A : FirstOrderPDO E V W) (Ω : Opens E) (u : 𝓓'(Ω, V)) :
    A.totalVariationOn Ω u = Distribution.mass (A.pairedDist Ω u) := by rfl

/-- Pairing `𝒜 u` with any `w' : StrongDual ℝ W` and any scalar test function `φ : 𝓓(Ω, ℝ)`
satisfying `|φ x| ≤ 1` is bounded by `‖w'‖ₑ * |𝒜 u|(Ω)`. -/
theorem enorm_dual_applyDist_le (A : FirstOrderPDO E V W) (Ω : Opens E) (u : 𝓓'(Ω, V))
    (w' : StrongDual ℝ W) (φ : 𝓓(Ω, ℝ)) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖w' (A.applyDist Ω u φ)‖ₑ ≤ ‖w'‖ₑ * A.totalVariationOn Ω u := by
  let w : W := (InnerProductSpace.toDual ℝ W).symm w'
  have hw_eq : ∀ z : W, w' z = ⟪w, z⟫ := fun z => by
    simp [w]
  have hw_enorm : ‖w‖ₑ = ‖w'‖ₑ := by
    simp [w]
  rw [hw_eq, ← hw_enorm]
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let w₀ : W := ‖w‖⁻¹ • w
    have hw₀_norm : ‖w₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos, inv_mul_cancel₀ hwpos.ne']
    let Φ : 𝓓(Ω, W) :=
      TestFunction.postcompCLM (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w₀) φ
    have hΦ : ∀ x, ‖Φ x‖ ≤ 1 := by
      intro x
      simp only [Φ, TestFunction.postcompCLM_apply, Function.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul, hw₀_norm, mul_one]
      exact hφ x
    have hpair : A.pairedDist Ω u Φ = ‖w‖⁻¹ * ⟪w, A.applyDist Ω u φ⟫ := by
      rw [pairedDist_smulRight]
      simp [w₀, inner_smul_left]
    have hmass : ‖A.pairedDist Ω u Φ‖ₑ ≤ A.totalVariationOn Ω u :=
      Distribution.enorm_le_mass hΦ
    rw [hpair, eNorm_mul] at hmass
    have h1 : ‖w‖ₑ * (‖‖w‖⁻¹‖ₑ * ‖⟪w, A.applyDist Ω u φ⟫‖ₑ) ≤
        ‖w‖ₑ * A.totalVariationOn Ω u := by gcongr
    have hinv : ‖w‖ₑ * ‖‖w‖⁻¹‖ₑ = 1 := by
      rw [← eNorm_norm w, ← eNorm_mul, mul_inv_cancel₀ hwpos.ne', eNorm_one]
    rw [← mul_assoc, hinv, one_mul] at h1
    exact h1

/-- Predicate stating that `𝒜 u ∈ ℳ(Ω; W)` (finite total variation on `Ω`). -/
def HasBoundedVariationDist (A : FirstOrderPDO E V W) (Ω : Opens E) (u : 𝓓'(Ω, V)) : Prop :=
  A.totalVariationOn Ω u < ∞

/-- Membership in `BV^𝒜(Ω; V)` (Section 2, eq. (2.2)): `u ∈ L^1(Ω; V)` and
`𝒜 u ∈ ℳ(Ω; W)`. -/
def MemBVA (A : FirstOrderPDO E V W) [MeasureSpace E] [BorelSpace E]
    (Ω : Opens E) (u : E → V) : Prop :=
  IntegrableOn u (Ω : Set E) volume ∧
    A.HasBoundedVariationDist Ω (Distribution.ofFun Ω u volume ⊤)

theorem memBVA_def (A : FirstOrderPDO E V W) [MeasureSpace E] [BorelSpace E]
    (Ω : Opens E) (u : E → V) :
    A.MemBVA Ω u =
      (IntegrableOn u (Ω : Set E) volume ∧
        A.totalVariationOn Ω (Distribution.ofFun Ω u volume ⊤) < ∞) := by rfl

/-- The `BV^𝒜(Ω; V)` norm `‖u‖_{L^1(Ω; V)} + |𝒜 u|(Ω)` (Section 2). -/
def bvaNorm (A : FirstOrderPDO E V W) [MeasureSpace E] [BorelSpace E]
    (Ω : Opens E) (u : E → V) : ℝ :=
  (∫⁻ x in (Ω : Set E), ‖u x‖ₑ ∂volume).toReal +
    (A.totalVariationOn Ω (Distribution.ofFun Ω u volume ⊤)).toReal

theorem bvaNorm_def (A : FirstOrderPDO E V W) [MeasureSpace E] [BorelSpace E]
    (Ω : Opens E) (u : E → V) :
    A.bvaNorm Ω u =
      (∫⁻ x in (Ω : Set E), ‖u x‖ₑ ∂volume).toReal +
        (A.totalVariationOn Ω (Distribution.ofFun Ω u volume ⊤)).toReal := by rfl

end PairedDist

end FirstOrderPDO

end Papers.arxiv_2605_19504
