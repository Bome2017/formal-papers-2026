module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, "Failure of
   Nehari's Theorem for Multiplicative Hankel Forms in Schatten Classes II", arXiv:2610.06728v1,
   https://arxiv.org/abs/2610.06728v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DirichletGroup.Ergodic
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.RepresentationTheory.Compact.Circle

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.PNat.Basic
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Definitions for Failure of Nehari's Theorem for Multiplicative Hankel Forms

This module defines the canonical mathematical objects for Konstantinos Bampouras,
*Failure of Nehari's Theorem for Multiplicative Hankel Forms in Schatten Classes II*
(`arXiv:2610.06728`):

1. Product tori $\mathbb{T}^\iota = (\iota \to \mathrm{Circle})$ equipped with normalized Haar
   probability measure `torusHaar`, monomial characters `torusChar`, and Fourier coefficients
   `torusFourierCoeff` / `lpFourierCoeff`.
2. Hardy spaces $H^p(\mathbb{T}^\iota)$ (`HardyLpSpace`) for $1 \le p \le \infty$ and the
   Hilbert space $H^2(\mathbb{T}^\iota)$ (`HardySpace`) with orthonormal monomial basis
   `hardyBasis`.
3. Hankel operators on $H^2(\mathbb{T}^\iota)$ (`IsHankelOperator`), bounded Hankel operators
   with $L^\infty$ symbol (`hankelOfLInf`), analytic polynomial Hankel operators
   (`polyOfFinsupp`, `hankelOfPoly`), and bounded-symbol solvability (`AdmitsBoundedSymbol`).
4. The Bohr prime-factorization bijection `bohrExponent : ℕ+ ≃ (ℕ →₀ ℕ)`, the Bohr unitary
   isomorphism `bohrIso : lp (fun _ : ℕ+ ↦ ℂ) 2 ≃ₗᵢ[ℂ] HardySpace ℕ`, and multiplicative
   Hankel forms `multHankelForm`.
5. The finite-dimensional test functions $L$, $F$, $F_t$, $\phi_t$ and auxiliary Mellin
   integrals $D_\eta(u)$, $I_\kappa(\eta)$ used in the proof of the main theorem.

## Main declarations

- `Papers.«arxiv-2610.06728».torusHaar`, `Papers.«arxiv-2610.06728».natFinsuppToInt`,
  `Papers.«arxiv-2610.06728».torusChar`, `Papers.«arxiv-2610.06728».torusFourierCoeff`,
  `Papers.«arxiv-2610.06728».lpFourierCoeff`.
- `Papers.«arxiv-2610.06728».hardyLpSubmodule`, `Papers.«arxiv-2610.06728».HardyLpSpace`,
  `Papers.«arxiv-2610.06728».hardySubmodule`, `Papers.«arxiv-2610.06728».HardySpace`,
  `Papers.«arxiv-2610.06728».hardyBasis`.
- `Papers.«arxiv-2610.06728».IsHankelOperator`, `Papers.«arxiv-2610.06728».hankelOfLInf`,
  `Papers.«arxiv-2610.06728».polyOfFinsupp`, `Papers.«arxiv-2610.06728».hankelOfPoly`,
  `Papers.«arxiv-2610.06728».AdmitsBoundedSymbol`.
- `Papers.«arxiv-2610.06728».bohrExponent`, `Papers.«arxiv-2610.06728».multHankelForm`,
  `Papers.«arxiv-2610.06728».finitelySupportedToLp`, `Papers.«arxiv-2610.06728».bohrIso`.
- `Papers.«arxiv-2610.06728».bampourasL`, `Papers.«arxiv-2610.06728».bampourasF`,
  `Papers.«arxiv-2610.06728».bampourasFt`, `Papers.«arxiv-2610.06728».bampourasPhit`,
  `Papers.«arxiv-2610.06728».bampourasD`, `Papers.«arxiv-2610.06728».bampourasI`.

## Source correspondence

- `TorusSchatten.tex` (`arXiv:2610.06728`, Section 1, lines 89–126;
  Section 2, lines 161–194 and 236).
-/

public section

noncomputable section

open Filter MeasureTheory Set Submodule Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_06728

/-! ### 1. Product Tori, Characters, and Fourier Coefficients -/

/-- Normalized Haar probability measure $m_\iota$ on the product torus
$\mathbb{T}^\iota = (\iota \to \mathrm{Circle})$ for a countable index type $\iota$. -/
abbrev torusHaar (ι : Type*) [Countable ι] : Measure (ι → Circle) :=
  TauCeti.haarProb (ι → Circle)

/-- Canonical embedding of nonnegative multi-indices $\mathbb{N}_0^{(\iota)}$ into
$\mathbb{Z}^{(\iota)}$. -/
def natFinsuppToInt (ι : Type*) : (ι →₀ ℕ) ↪ (ι →₀ ℤ) where
  toFun α := α.mapRange Nat.cast Nat.cast_zero
  inj' α β h := by
    ext i
    exact Int.ofNat.inj (DFunLike.congr_fun h i)

@[simp]
theorem natFinsuppToInt_apply (ι : Type*) (α : ι →₀ ℕ) (i : ι) :
    natFinsuppToInt ι α i = (α i : ℤ) := by
  rw [natFinsuppToInt]
  rfl

@[simp]
theorem natFinsuppToInt_zero (ι : Type*) :
    natFinsuppToInt ι 0 = 0 := by
  ext i; simp

@[simp]
theorem natFinsuppToInt_add (ι : Type*) (α β : ι →₀ ℕ) :
    natFinsuppToInt ι (α + β) = natFinsuppToInt ι α + natFinsuppToInt ι β := by
  ext i; simp

theorem mem_range_natFinsuppToInt_iff {ι : Type*} (n : ι →₀ ℤ) :
    n ∈ Set.range (natFinsuppToInt ι) ↔ ∀ i, 0 ≤ n i := by
  refine ⟨?_, fun hn ↦ ?_⟩
  · rintro ⟨α, rfl⟩ i; simp
  · refine ⟨n.mapRange Int.toNat rfl, ?_⟩
    ext i
    simp [Int.toNat_of_nonneg (hn i)]

/-- Finitely supported monomial character $z^\alpha$ on $\mathbb{T}^\iota$ for
$\alpha \in \mathbb{Z}^{(\iota)}$. -/
def torusChar {ι : Type*} (α : ι →₀ ℤ) : PontryaginDual (ι → Circle) :=
  PontryaginDual.piCircleMonomial α

theorem torusChar_def {ι : Type*} (α : ι →₀ ℤ) :
    torusChar α = PontryaginDual.piCircleMonomial α := by
  rw [torusChar]

@[simp]
theorem torusChar_apply {ι : Type*} (α : ι →₀ ℤ) (z : ι → Circle) :
    torusChar α z = α.prod fun i k ↦ z i ^ k := by
  rw [torusChar_def, PontryaginDual.piCircleMonomial_apply]

@[simp]
theorem torusChar_zero (ι : Type*) :
    torusChar (0 : ι →₀ ℤ) = 1 := by
  rw [torusChar_def, PontryaginDual.piCircleMonomial_zero]

@[simp]
theorem torusChar_add {ι : Type*} (α β : ι →₀ ℤ) :
    torusChar (α + β) = torusChar α * torusChar β := by
  rw [torusChar_def, torusChar_def, torusChar_def, PontryaginDual.piCircleMonomial_add]

theorem torusChar_injective (ι : Type*) :
    Function.Injective (torusChar (ι := ι)) := by
  intro α β h
  exact PontryaginDual.piCircleMonomial_injective h

theorem torusChar_surjective (ι : Type*) :
    Function.Surjective (torusChar (ι := ι)) :=
  PontryaginDual.surjective_piCircleMonomial

/-- The $\alpha$-th Fourier coefficient
$\widehat{f}(\alpha) = \int_{\mathbb{T}^\iota} f(z) z^{-\alpha}\,dm_\iota(z)$
of a function $f : \mathbb{T}^\iota \to \mathbb{C}$. -/
def torusFourierCoeff {ι : Type*} [Countable ι] (f : (ι → Circle) → ℂ) (α : ι →₀ ℤ) : ℂ :=
  PontryaginDual.fourierCoeff f (torusChar α)

theorem torusFourierCoeff_def {ι : Type*} [Countable ι] (f : (ι → Circle) → ℂ) (α : ι →₀ ℤ) :
    torusFourierCoeff f α = ∫ z : ι → Circle, star (torusChar α z : ℂ) * f z ∂torusHaar ι := by
  rw [torusFourierCoeff, PontryaginDual.fourierCoeff_def]

theorem torusFourierCoeff_congr_ae {ι : Type*} [Countable ι] {f g : (ι → Circle) → ℂ}
    (h : f =ᵐ[torusHaar ι] g) (α : ι →₀ ℤ) :
    torusFourierCoeff f α = torusFourierCoeff g α := by
  rw [torusFourierCoeff_def, torusFourierCoeff_def]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

@[simp]
theorem torusFourierCoeff_zero {ι : Type*} [Countable ι] (α : ι →₀ ℤ) :
    torusFourierCoeff (0 : (ι → Circle) → ℂ) α = 0 := by
  rw [torusFourierCoeff, PontryaginDual.fourierCoeff_zero]

@[simp]
theorem torusFourierCoeff_smul {ι : Type*} [Countable ι] (c : ℂ) (f : (ι → Circle) → ℂ)
    (α : ι →₀ ℤ) :
    torusFourierCoeff (c • f) α = c * torusFourierCoeff f α := by
  rw [torusFourierCoeff, torusFourierCoeff, PontryaginDual.fourierCoeff_smul]

theorem torusFourierCoeff_add {ι : Type*} [Countable ι] {f g : (ι → Circle) → ℂ}
    (hf : Integrable f (torusHaar ι)) (hg : Integrable g (torusHaar ι)) (α : ι →₀ ℤ) :
    torusFourierCoeff (f + g) α = torusFourierCoeff f α + torusFourierCoeff g α := by
  rw [torusFourierCoeff, torusFourierCoeff, torusFourierCoeff,
    PontryaginDual.fourierCoeff_add hf hg]

@[simp]
theorem torusFourierCoeff_toContinuousMap {ι : Type*} [Countable ι] (α β : ι →₀ ℤ)
    [Decidable (torusChar β = torusChar α)] :
    torusFourierCoeff (PontryaginDual.toContinuousMap (torusChar α)) β =
      if torusChar β = torusChar α then 1 else 0 := by
  rw [torusFourierCoeff, PontryaginDual.fourierCoeff_toContinuousMap]

/-- Fourier coefficient $\widehat{f}(\alpha)$ of an $L^p(\mathbb{T}^\iota)$ class. -/
def lpFourierCoeff {ι : Type*} [Countable ι] {p : ℝ≥0∞}
    (f : Lp ℂ p (torusHaar ι)) (α : ι →₀ ℤ) : ℂ :=
  torusFourierCoeff (f : (ι → Circle) → ℂ) α

theorem lpFourierCoeff_def {ι : Type*} [Countable ι] {p : ℝ≥0∞}
    (f : Lp ℂ p (torusHaar ι)) (α : ι →₀ ℤ) :
    lpFourierCoeff f α = torusFourierCoeff (f : (ι → Circle) → ℂ) α := by
  rw [lpFourierCoeff]

theorem norm_lpFourierCoeff_le {ι : Type*} [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusHaar ι)) (α : ι →₀ ℤ) :
    ‖lpFourierCoeff f α‖ ≤ ‖f‖ := by
  calc ‖lpFourierCoeff f α‖
      = ‖∫ z : ι → Circle, star (torusChar α z : ℂ) * (f : (ι → Circle) → ℂ) z
          ∂torusHaar ι‖ := by rw [lpFourierCoeff_def, torusFourierCoeff_def]
    _ ≤ ∫ z : ι → Circle, ‖star (torusChar α z : ℂ) * (f : (ι → Circle) → ℂ) z‖
          ∂torusHaar ι := norm_integral_le_integral_norm _
    _ = ∫ z : ι → Circle, ‖(f : (ι → Circle) → ℂ) z‖ ∂torusHaar ι := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
    _ = (∫⁻ z : ι → Circle, ‖(f : (ι → Circle) → ℂ) z‖ₑ ∂torusHaar ι).toReal :=
        integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)
    _ = (eLpNorm (f : (ι → Circle) → ℂ) 1 (torusHaar ι)).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    _ ≤ (eLpNorm (f : (ι → Circle) → ℂ) p (torusHaar ι)).toReal :=
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
          (eLpNorm_le_eLpNorm_of_exponent_le Fact.out)
    _ = ‖f‖ := (Lp.norm_def f).symm

theorem lpFourierCoeff_add {ι : Type*} [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f g : Lp ℂ p (torusHaar ι)) (α : ι →₀ ℤ) :
    lpFourierCoeff (f + g) α = lpFourierCoeff f α + lpFourierCoeff g α := by
  rw [lpFourierCoeff_def, lpFourierCoeff_def, lpFourierCoeff_def,
    ← torusFourierCoeff_add ((Lp.memLp f).integrable Fact.out)
      ((Lp.memLp g).integrable Fact.out)]
  exact torusFourierCoeff_congr_ae (Lp.coeFn_add f g) α

theorem lpFourierCoeff_smul {ι : Type*} [Countable ι] {p : ℝ≥0∞}
    (c : ℂ) (f : Lp ℂ p (torusHaar ι)) (α : ι →₀ ℤ) :
    lpFourierCoeff (c • f) α = c * lpFourierCoeff f α := by
  rw [lpFourierCoeff_def, lpFourierCoeff_def, ← torusFourierCoeff_smul c]
  exact torusFourierCoeff_congr_ae (Lp.coeFn_smul c f) α

/-- Continuous linear functional extracting the $\alpha$-th Fourier coefficient on
$L^p(\mathbb{T}^\iota)$ ($p \ge 1$). -/
def lpFourierCoeffCLM (ι : Type*) [Countable ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ι →₀ ℤ) :
    Lp ℂ p (torusHaar ι) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ lpFourierCoeff f α
      map_add' := fun f g ↦ lpFourierCoeff_add f g α
      map_smul' := fun c f ↦ by simp [lpFourierCoeff_smul] }
    1 (fun f ↦ by simpa using norm_lpFourierCoeff_le f α)

@[simp]
theorem lpFourierCoeffCLM_apply {ι : Type*} [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (α : ι →₀ ℤ) (f : Lp ℂ p (torusHaar ι)) :
    lpFourierCoeffCLM ι p α f = lpFourierCoeff f α := by
  rw [lpFourierCoeffCLM]
  rfl

/-! ### 2. Hardy Spaces $H^p(\mathbb{T}^\iota)$ and $H^2(\mathbb{T}^\iota)$ -/

/-- The Hardy submodule $H^p(\mathbb{T}^\iota) \subseteq L^p(\mathbb{T}^\iota)$ ($p \ge 1$) of
functions whose Fourier coefficients vanish outside $\mathbb{N}_0^{(\iota)}$. -/
def hardyLpSubmodule (ι : Type*) [Countable ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (Lp ℂ p (torusHaar ι)) where
  carrier := {f | ∀ α : ι →₀ ℤ, α ∉ Set.range (natFinsuppToInt ι) → lpFourierCoeff f α = 0}
  zero_mem' α _ := by
    rw [lpFourierCoeff_def]
    exact (torusFourierCoeff_congr_ae (Lp.coeFn_zero ℂ p (torusHaar ι)) α).trans
      (torusFourierCoeff_zero α)
  add_mem' {f g} hf hg α hα := by
    rw [lpFourierCoeff_add, hf α hα, hg α hα, add_zero]
  smul_mem' c {f} hf α hα := by
    rw [lpFourierCoeff_smul, hf α hα, mul_zero]

/-- The Hardy Banach space $H^p(\mathbb{T}^\iota)$ ($p \ge 1$), endowed with the
$L^p(\mathbb{T}^\iota)$ norm. -/
abbrev HardyLpSpace (ι : Type*) [Countable ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  ↥(hardyLpSubmodule ι p)

theorem mem_hardyLpSubmodule_iff {ι : Type*} [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusHaar ι)) :
    f ∈ hardyLpSubmodule ι p ↔
      ∀ α : ι →₀ ℤ, α ∉ Set.range (natFinsuppToInt ι) → lpFourierCoeff f α = 0 := by
  rw [hardyLpSubmodule]
  rfl

theorem isClosed_hardyLpSubmodule (ι : Type*) [Countable ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (hardyLpSubmodule ι p : Set (Lp ℂ p (torusHaar ι))) := by
  have heq : (hardyLpSubmodule ι p : Set (Lp ℂ p (torusHaar ι))) =
      ⋂ α : {α : ι →₀ ℤ // α ∉ Set.range (natFinsuppToInt ι)},
        (lpFourierCoeffCLM ι p α.1) ⁻¹' {0} := by
    ext f; simp [mem_hardyLpSubmodule_iff]
  rw [heq]
  exact isClosed_iInter fun α ↦ isClosed_singleton.preimage (lpFourierCoeffCLM ι p α.1).continuous

instance instCompleteSpaceHardyLpSpace (ι : Type*) [Countable ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (HardyLpSpace ι p) :=
  (isClosed_hardyLpSubmodule ι p).completeSpace_coe

/-- The $L^2$-Hardy submodule $H^2(\mathbb{T}^\iota) \subseteq L^2(\mathbb{T}^\iota)$. -/
abbrev hardySubmodule (ι : Type*) [Countable ι] : Submodule ℂ (Lp ℂ 2 (torusHaar ι)) :=
  hardyLpSubmodule ι 2

/-- The Hardy Hilbert space $H^2(\mathbb{T}^\iota)$ over $\mathbb{T}^\iota$. -/
abbrev HardySpace (ι : Type*) [Countable ι] := HardyLpSpace ι 2

theorem isClosed_hardySubmodule (ι : Type*) [Countable ι] :
    IsClosed (hardySubmodule ι : Set (Lp ℂ 2 (torusHaar ι))) :=
  isClosed_hardyLpSubmodule ι 2

instance instHasOrthogonalProjectionHardySubmodule (ι : Type*) [Countable ι] :
    (hardySubmodule ι).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_hardySubmodule ι)

private def hardyMode (ι : Type*) [Countable ι] (α : ι →₀ ℕ) : HardySpace ι :=
  ⟨PontryaginDual.toLp (torusChar (natFinsuppToInt ι α)), by
    rw [mem_hardyLpSubmodule_iff]
    intro β hβ
    rw [lpFourierCoeff_def, torusFourierCoeff_congr_ae (PontryaginDual.coeFn_toLp _)]
    have hcont : (fun g : ι → Circle ↦ (torusChar (natFinsuppToInt ι α) g : ℂ)) =
        ⇑(PontryaginDual.toContinuousMap (torusChar (natFinsuppToInt ι α))) :=
      funext fun g ↦ (PontryaginDual.toContinuousMap_apply _ g).symm
    rw [hcont]
    classical
    rw [torusFourierCoeff_toContinuousMap]
    exact ite_eq_right fun heq ↦ hβ ⟨α, torusChar_injective ι heq.symm⟩⟩

private theorem coe_hardyMode (ι : Type*) [Countable ι] (α : ι →₀ ℕ) :
    (hardyMode ι α : Lp ℂ 2 (torusHaar ι)) =
      PontryaginDual.toLp (torusChar (natFinsuppToInt ι α)) := rfl

private theorem orthonormal_hardyMode (ι : Type*) [Countable ι] :
    Orthonormal ℂ (hardyMode ι) := by
  classical
  rw [orthonormal_iff_ite]
  intro α β
  change ⟪(hardyMode ι α : Lp ℂ 2 (torusHaar ι)),
    (hardyMode ι β : Lp ℂ 2 (torusHaar ι))⟫_ℂ = if α = β then 1 else 0
  rw [coe_hardyMode, coe_hardyMode, PontryaginDual.inner_toLp_eq_ite]
  by_cases h : α = β
  · subst h; simp
  · have hne : torusChar (natFinsuppToInt ι α) ≠ torusChar (natFinsuppToInt ι β) :=
      fun heq ↦ h ((natFinsuppToInt ι).injective (torusChar_injective ι heq))
    simp [h, hne]

private theorem orthogonal_span_hardyMode_eq_bot (ι : Type*) [Countable ι] :
    (Submodule.span ℂ (Set.range (hardyMode ι)))ᗮ = (⊥ : Submodule ℂ (HardySpace ι)) := by
  refine le_antisymm (fun x hx ↦ Subtype.ext ?_) bot_le
  simp only [Submodule.coe_zero]
  refine (PontryaginDual.hilbertBasis (ι → Circle)).repr.injective ?_
  rw [map_zero]
  refine lp.ext (funext fun χ ↦ ?_)
  simp only [lp.coeFn_zero, Pi.zero_apply, PontryaginDual.hilbertBasis_repr_apply]
  obtain ⟨β, rfl⟩ := torusChar_surjective ι χ
  by_cases hβ : β ∈ Set.range (natFinsuppToInt ι)
  · obtain ⟨α, rfl⟩ := hβ
    have hinner := (Submodule.mem_orthogonal _ _).mp hx (hardyMode ι α)
      (Submodule.subset_span ⟨α, rfl⟩)
    change ⟪(hardyMode ι α : Lp ℂ 2 (torusHaar ι)), x.val⟫_ℂ = 0 at hinner
    rw [coe_hardyMode, ← PontryaginDual.coe_hilbertBasis,
      ← HilbertBasis.repr_apply_apply, PontryaginDual.hilbertBasis_repr_apply] at hinner
    exact hinner
  · exact (mem_hardyLpSubmodule_iff x.val).mp x.property β hβ

/-- The canonical orthonormal monomial Hilbert basis
$\{z^\alpha : \alpha \in \mathbb{N}_0^{(\iota)}\}$ of $H^2(\mathbb{T}^\iota)$. -/
def hardyBasis (ι : Type*) [Countable ι] : HilbertBasis (ι →₀ ℕ) ℂ (HardySpace ι) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hardyMode ι) (orthogonal_span_hardyMode_eq_bot ι)

private theorem hardyBasis_apply (ι : Type*) [Countable ι] (α : ι →₀ ℕ) :
    hardyBasis ι α = hardyMode ι α := by
  rw [hardyBasis]
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) α

@[simp]
theorem coe_hardyBasis (ι : Type*) [Countable ι] (α : ι →₀ ℕ) :
    (hardyBasis ι α : Lp ℂ 2 (torusHaar ι)) =
      PontryaginDual.toLp (torusChar (natFinsuppToInt ι α)) := by
  rw [hardyBasis_apply, coe_hardyMode]

theorem hardyBasis_repr (ι : Type*) [Countable ι] (f : HardySpace ι) (α : ι →₀ ℕ) :
    (hardyBasis ι).repr f α = lpFourierCoeff f.val (natFinsuppToInt ι α) := by
  rw [HilbertBasis.repr_apply_apply]
  change ⟪(hardyBasis ι α : Lp ℂ 2 (torusHaar ι)), f.val⟫_ℂ = _
  rw [coe_hardyBasis, ← PontryaginDual.coe_hilbertBasis,
    ← HilbertBasis.repr_apply_apply, PontryaginDual.hilbertBasis_repr_apply, lpFourierCoeff_def]
  rfl

/-! ### 3. Hankel Operators and Bounded Symbols -/

/-- A bounded linear operator $T : H^2(\mathbb{T}^\iota) \to H^2(\mathbb{T}^\iota)$ is a Hankel
operator with symbol $\phi \in L^2(\mathbb{T}^\iota)$ if
$\langle T z^\beta, z^\alpha \rangle = \widehat{\phi}(\alpha + \beta)$ for all
$\alpha, \beta \in \mathbb{N}_0^{(\iota)}$. -/
def IsHankelOperator {ι : Type*} [Countable ι] (T : HardySpace ι →L[ℂ] HardySpace ι)
    (ϕ : Lp ℂ 2 (torusHaar ι)) : Prop :=
  ∀ α β : ι →₀ ℕ,
    ⟪hardyBasis ι α, T (hardyBasis ι β)⟫_ℂ = lpFourierCoeff ϕ (natFinsuppToInt ι (α + β))

theorem isHankelOperator_iff {ι : Type*} [Countable ι] (T : HardySpace ι →L[ℂ] HardySpace ι)
    (ϕ : Lp ℂ 2 (torusHaar ι)) :
    IsHankelOperator T ϕ ↔
      ∀ α β : ι →₀ ℕ,
        ⟪hardyBasis ι α, T (hardyBasis ι β)⟫_ℂ = lpFourierCoeff ϕ (natFinsuppToInt ι (α + β)) := by
  rw [IsHankelOperator]

private lemma measurePreserving_inv_torus (ι : Type*) [Countable ι] :
    MeasurePreserving (Inv.inv : (ι → Circle) → (ι → Circle)) (torusHaar ι) (torusHaar ι) :=
  ⟨measurable_inv, (Measure.inv_def (torusHaar ι)).symm.trans (Measure.inv_eq_self (torusHaar ι))⟩

private def flipL2 (ι : Type*) [Countable ι] :
    Lp ℂ 2 (torusHaar ι) →ₗᵢ[ℂ] Lp ℂ 2 (torusHaar ι) :=
  Lp.compMeasurePreservingₗᵢ ℂ Inv.inv (measurePreserving_inv_torus ι)

private lemma norm_hankelOfLInf_aux (ι : Type*) [Countable ι] (ψ : Lp ℂ ∞ (torusHaar ι)) :
    ‖(hardySubmodule ι).orthogonalProjectionOnto ∘L
      Lp.multiplicationOperator ψ ∘L
      (flipL2 ι).toContinuousLinearMap ∘L
      (hardySubmodule ι).subtypeL‖ ≤ ‖ψ‖ := by
  calc _ ≤ ‖(hardySubmodule ι).orthogonalProjectionOnto‖ *
        (‖Lp.multiplicationOperator (E := ℂ) ψ‖ *
          (‖(flipL2 ι).toContinuousLinearMap‖ *
            ‖(hardySubmodule ι).subtypeL‖)) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans <|
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            (norm_nonneg _)
    _ ≤ 1 * (‖ψ‖ * (1 * 1)) := by
        gcongr
        · exact (hardySubmodule ι).orthogonalProjectionOnto_norm_le
        · exact Lp.norm_multiplicationOperator_le ψ
        · exact (flipL2 ι).norm_toContinuousLinearMap_le
        · exact Submodule.norm_subtypeL_le _
    _ = ‖ψ‖ := by ring

/-- The bounded Hankel operator $\Ha_\psi : H^2(\mathbb{T}^\iota) \to H^2(\mathbb{T}^\iota)$
associated to an essentially bounded symbol $\psi \in L^\infty(\mathbb{T}^\iota)$, defined by
$\Ha_\psi f = P_{H^2}(\psi \cdot f(\cdot^{-1}))$. -/
def hankelOfLInf (ι : Type*) [Countable ι] :
    Lp ℂ ∞ (torusHaar ι) →L[ℂ] HardySpace ι →L[ℂ] HardySpace ι :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        (hardySubmodule ι).orthogonalProjectionOnto ∘L
          Lp.multiplicationOperator ψ ∘L
          (flipL2 ι).toContinuousLinearMap ∘L
          (hardySubmodule ι).subtypeL
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [Lp.multiplicationOperator_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add]
      map_smul' := fun c ψ ↦ by
        simp only [Lp.multiplicationOperator_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, RingHom.id_apply] }
    1 (fun ψ ↦ (one_mul ‖ψ‖).symm ▸ norm_hankelOfLInf_aux ι ψ)

theorem norm_hankelOfLInf_le {ι : Type*} [Countable ι] (ψ : Lp ℂ ∞ (torusHaar ι)) :
    ‖hankelOfLInf ι ψ‖ ≤ ‖ψ‖ := by
  have h1 : ‖hankelOfLInf ι‖ ≤ 1 := by
    rw [hankelOfLInf]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖hankelOfLInf ι ψ‖
      ≤ ‖hankelOfLInf ι‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm (hankelOfLInf ι) ψ
    _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg ψ)
    _ = ‖ψ‖ := one_mul ‖ψ‖

theorem inner_hankelOfLInf_hardyBasis {ι : Type*} [Countable ι] (ψ : Lp ℂ ∞ (torusHaar ι))
    (α β : ι →₀ ℕ) :
    ⟪hardyBasis ι α, hankelOfLInf ι ψ (hardyBasis ι β)⟫_ℂ =
      lpFourierCoeff ψ (natFinsuppToInt ι (α + β)) := by
  rw [hankelOfLInf]
  change ⟪hardyBasis ι α,
    (hardySubmodule ι).orthogonalProjectionOnto
      (Lp.multiplicationOperator ψ (flipL2 ι (hardyBasis ι β).val))⟫_ℂ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Lp.multiplicationOperator_apply, coe_hardyBasis, L2.inner_def]
  have hflip : (flipL2 ι (hardyBasis ι β).val : (ι → Circle) → ℂ) =ᵐ[torusHaar ι]
      fun z ↦ star ((torusChar (natFinsuppToInt ι β) z : Circle) : ℂ) := by
    have h1 := Lp.coeFn_compMeasurePreserving (hardyBasis ι β).val
      (measurePreserving_inv_torus ι)
    have h2 : (hardyBasis ι β).val =ᵐ[torusHaar ι]
        fun z ↦ (torusChar (natFinsuppToInt ι β) z : ℂ) := by
      rw [coe_hardyBasis]; exact PontryaginDual.coeFn_toLp _
    have h3 := (measurePreserving_inv_torus ι).quasiMeasurePreserving.ae_eq_comp h2
    have hfl : (flipL2 ι (hardyBasis ι β).val : (ι → Circle) → ℂ) =
        (Lp.compMeasurePreserving Inv.inv (measurePreserving_inv_torus ι)
          (hardyBasis ι β).val : (ι → Circle) → ℂ) := by
      rw [flipL2, Lp.compMeasurePreservingₗᵢ_apply]
    rw [hfl]
    filter_upwards [h1, h3] with z hz1 hz2
    refine (hz1.trans hz2).trans ?_
    dsimp only [Function.comp_apply]
    rw [map_inv, Circle.coe_inv_eq_conj, Complex.star_def]
  rw [lpFourierCoeff_def, torusFourierCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [PontryaginDual.coeFn_toLp (torusChar (natFinsuppToInt ι α)),
    Lp.coeFn_lpSMul (r := 2) ψ (flipL2 ι (hardyBasis ι β).val), hflip] with z hα hsmul hβ
  rw [hα, hsmul, Pi.smul_apply', hβ, smul_eq_mul, RCLike.inner_apply,
    natFinsuppToInt_add, torusChar_add, PontryaginDual.mul_apply, Circle.coe_mul]
  change (ψ : (ι → Circle) → ℂ) z * star ((torusChar (natFinsuppToInt ι β) z : Circle) : ℂ) *
      star ((torusChar (natFinsuppToInt ι α) z : Circle) : ℂ) =
    star (((torusChar (natFinsuppToInt ι α) z : Circle) : ℂ) *
      ((torusChar (natFinsuppToInt ι β) z : Circle) : ℂ)) * (ψ : (ι → Circle) → ℂ) z
  rw [star_mul']
  ring

/-- Canonical coercion from $L^\infty(\mathbb{T}^\iota)$ to $L^2(\mathbb{T}^\iota)$. -/
def lpInfToLpTwo {ι : Type*} [Countable ι] (ψ : Lp ℂ ∞ (torusHaar ι)) : Lp ℂ 2 (torusHaar ι) :=
  ((Lp.memLp ψ).mono_exponent le_top).toLp ψ

theorem isHankelOperator_hankelOfLInf {ι : Type*} [Countable ι] (ψ : Lp ℂ ∞ (torusHaar ι)) :
    IsHankelOperator (hankelOfLInf ι ψ) (lpInfToLpTwo ψ) := fun α β ↦ by
  rw [inner_hankelOfLInf_hardyBasis, lpFourierCoeff_def, lpFourierCoeff_def, lpInfToLpTwo]
  exact (torusFourierCoeff_congr_ae
    (MemLp.coeFn_toLp ((Lp.memLp ψ).mono_exponent le_top)) _).symm

/-- Predicate asserting that a bounded operator
$T : H^2(\mathbb{T}^\iota) \to H^2(\mathbb{T}^\iota)$ admits a bounded symbol
$\psi \in L^\infty(\mathbb{T}^\iota)$ with $T = \Ha_\psi$. -/
def AdmitsBoundedSymbol {ι : Type*} [Countable ι] (T : HardySpace ι →L[ℂ] HardySpace ι) : Prop :=
  ∃ ψ : Lp ℂ ∞ (torusHaar ι), T = hankelOfLInf ι ψ

theorem admitsBoundedSymbol_iff {ι : Type*} [Countable ι]
    (T : HardySpace ι →L[ℂ] HardySpace ι) :
    AdmitsBoundedSymbol T ↔ ∃ ψ : Lp ℂ ∞ (torusHaar ι), T = hankelOfLInf ι ψ := by
  rw [AdmitsBoundedSymbol]

/-- Analytic trigonometric polynomial $\sum_{\alpha} c_\alpha z^\alpha$ on $\mathbb{T}^\iota$
associated to a finitely supported coefficient family
$c : \mathbb{N}_0^{(\iota)} \to_0 \mathbb{C}$. -/
def polyOfFinsupp {ι : Type*} (c : (ι →₀ ℕ) →₀ ℂ) : C(ι → Circle, ℂ) :=
  ∑ α ∈ c.support, c α • PontryaginDual.toContinuousMap (torusChar (natFinsuppToInt ι α))

@[simp]
theorem polyOfFinsupp_apply {ι : Type*} (c : (ι →₀ ℕ) →₀ ℂ) (z : ι → Circle) :
    polyOfFinsupp c z =
      ∑ α ∈ c.support, c α * (torusChar (natFinsuppToInt ι α) z : ℂ) := by
  rw [polyOfFinsupp]
  simp [ContinuousMap.sum_apply]

/-- The bounded Hankel operator on $H^2(\mathbb{T}^\iota)$ associated to an analytic polynomial
$c : \mathbb{N}_0^{(\iota)} \to_0 \mathbb{C}$. -/
def hankelOfPoly {ι : Type*} [Countable ι] (c : (ι →₀ ℕ) →₀ ℂ) :
    HardySpace ι →L[ℂ] HardySpace ι :=
  hankelOfLInf ι (ContinuousMap.toLp ∞ (torusHaar ι) ℂ (polyOfFinsupp c))

theorem hankelOfPoly_def {ι : Type*} [Countable ι] (c : (ι →₀ ℕ) →₀ ℂ) :
    hankelOfPoly c =
      hankelOfLInf ι (ContinuousMap.toLp ∞ (torusHaar ι) ℂ (polyOfFinsupp c)) := by
  rw [hankelOfPoly]

/-! ### 4. Multiplicative Hankel Forms and the Bohr Correspondence -/

/-- Prime-factorization bijection $\alpha : \mathbb{N}_+ \simeq \mathbb{N}_0^{(\mathbb{N})}$
mapping $k = \prod_{j=0}^\infty p_j^{\alpha_j}$ to $(\alpha_0, \alpha_1, \dots)$. -/
def bohrExponent : ℕ+ ≃ (ℕ →₀ ℕ) where
  toFun n :=
    Finsupp.comapDomain (Nat.nth Nat.Prime) n.1.factorization
      (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn
  invFun α :=
    ⟨α.prod fun k e ↦ Nat.nth Nat.Prime k ^ e,
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦
        pow_ne_zero _ (Nat.prime_nth_prime k).ne_zero)⟩
  left_inv n := by
    apply PNat.eq
    change (∏ k ∈ (Finsupp.comapDomain (Nat.nth Nat.Prime) n.1.factorization
        (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn).support,
      Nat.nth Nat.Prime k ^ n.1.factorization (Nat.nth Nat.Prime k)) = n.1
    have hn : n.1 ≠ 0 := Nat.ne_of_gt n.2
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    refine Finset.prod_nbij (Nat.nth Nat.Prime) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hk
      exact Finsupp.mem_support_iff.mpr hk
    · exact (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn
    · intro p hp
      rw [Finset.mem_coe] at hp
      obtain ⟨k, rfl⟩ := Nat.subset_range_nth
        (Nat.prime_of_mem_primeFactors (Nat.support_factorization n.1 ▸ hp))
      refine ⟨k, Finset.mem_coe.mpr ?_, rfl⟩
      rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
      exact Finsupp.mem_support_iff.mp hp
  right_inv α := by
    classical
    ext k
    change (α.prod fun j e ↦ Nat.nth Nat.Prime j ^ e).factorization (Nat.nth Nat.Prime k) = α k
    let g : ℕ →₀ ℕ := α.mapDomain (Nat.nth Nat.Prime)
    have hprod : (α.prod fun j e ↦ Nat.nth Nat.Prime j ^ e) =
        g.prod fun p e ↦ p ^ e := by
      dsimp only [g]
      rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ a b ↦ pow_add _ a b)]
    rw [hprod, Nat.factorization_prod_pow_eq_self]
    · exact Finsupp.mapDomain_apply_of_injective
        (Nat.nth_injective Nat.infinite_setOfPred_prime) α k
    · intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
      exact Nat.prime_nth_prime j

theorem bohrExponent_apply (n : ℕ+) (k : ℕ) :
    bohrExponent n k = n.1.factorization (Nat.nth Nat.Prime k) := by
  rw [bohrExponent]
  exact Finsupp.comapDomain_apply _ _ _ _

/-- The multiplicative Hankel form
$\varrho(a, b) = \sum_{n,m=1}^\infty \varrho_{nm} a_n \overline{b_m}$
for finitely supported sequences $a, b : \mathbb{N}_+ \to_0 \mathbb{C}$. -/
def multHankelForm (ϱ : ℕ+ → ℂ) (a b : ℕ+ →₀ ℂ) : ℂ :=
  ∑ n ∈ a.support, ∑ m ∈ b.support, ϱ (n * m) * a n * star (b m)

theorem multHankelForm_def (ϱ : ℕ+ → ℂ) (a b : ℕ+ →₀ ℂ) :
    multHankelForm ϱ a b =
      ∑ n ∈ a.support, ∑ m ∈ b.support, ϱ (n * m) * a n * star (b m) := by
  rw [multHankelForm]

/-- Embedding of finitely supported sequences $\mathbb{N}_+ \to_0 \mathbb{C}$ into
$\ell^2(\mathbb{N}_+)$. -/
def finitelySupportedToLp (a : ℕ+ →₀ ℂ) : lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  ∑ n ∈ a.support, lp.single 2 n (a n)

@[simp]
theorem finitelySupportedToLp_apply (a : ℕ+ →₀ ℂ) (n : ℕ+) :
    finitelySupportedToLp a n = a n := by
  classical
  rw [finitelySupportedToLp, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  simp [eq_comm]

private def lpTwoReindex {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 where
  toFun x := ⟨fun b ↦ x (e.symm b), by
    change Memℓp (fun b ↦ x (e.symm b)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact e.symm.summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x))⟩
  invFun y := ⟨fun a ↦ y (e a), by
    change Memℓp (fun a ↦ y (e a)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact e.summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp y))⟩
  left_inv x := by ext a; exact congrArg x (e.symm_apply_apply a)
  right_inv y := by ext b; exact congrArg y (e.apply_symm_apply b)
  map_add' x₁ x₂ := by ext b; rfl
  map_smul' c x := by ext b; rfl
  norm_map' x := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    let y : lp (fun _ : β ↦ ℂ) 2 := ⟨fun b ↦ x (e.symm b), by
      change Memℓp (fun b ↦ x (e.symm b)) 2
      rw [memℓp_gen_iff hp]
      exact e.symm.summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp x))⟩
    change ‖y‖ = ‖x‖
    have h1 := lp.norm_rpow_eq_tsum hp x
    have h2 := lp.norm_rpow_eq_tsum hp y
    have htsum : (∑' b : β, ‖y b‖ ^ (2 : ℝ≥0∞).toReal) =
        ∑' a : α, ‖x a‖ ^ (2 : ℝ≥0∞).toReal :=
      e.symm.tsum_eq (fun a ↦ ‖x a‖ ^ (2 : ℝ≥0∞).toReal)
    rw [htsum, ← h1] at h2
    exact Real.rpow_left_injOn hp.ne' (norm_nonneg y) (norm_nonneg x) h2

/-- The Bohr isometric isomorphism $\ell^2(\mathbb{N}_+) \simeq_{\mathbb{C}} H^2(\mathbb{T}^\infty)$
mapping the standard basis vector at $n \in \mathbb{N}_+$ to $z^{\alpha(n)}$. -/
def bohrIso : lp (fun _ : ℕ+ ↦ ℂ) 2 ≃ₗᵢ[ℂ] HardySpace ℕ :=
  (lpTwoReindex bohrExponent).trans (hardyBasis ℕ).repr.symm

@[simp]
theorem bohrIso_single (n : ℕ+) (c : ℂ) :
    bohrIso (lp.single 2 n c) = c • hardyBasis ℕ (bohrExponent n) := by
  classical
  rw [bohrIso, LinearIsometryEquiv.trans_apply]
  have hsingle : lpTwoReindex bohrExponent (lp.single 2 n c) =
      lp.single (E := fun _ ↦ ℂ) 2 (bohrExponent n) c := by
    ext α
    change (lp.single (E := fun _ ↦ ℂ) 2 n c) (bohrExponent.symm α) =
      (lp.single (E := fun _ ↦ ℂ) 2 (bohrExponent n) c) α
    simp only [lp.coeFn_single, Pi.single_apply]
    by_cases h : α = bohrExponent n
    · subst h; simp
    · have hne : bohrExponent.symm α ≠ n := fun hc ↦ h (bohrExponent.symm_apply_eq.mp hc)
      simp [h, hne]
  rw [hsingle]
  have h1 : lp.single (E := fun _ ↦ ℂ) 2 (bohrExponent n) c =
      c • lp.single (E := fun _ ↦ ℂ) 2 (bohrExponent n) (1 : ℂ) := by
    ext α
    simp [lp.coeFn_smul, lp.coeFn_single, Pi.single_apply]
  rw [h1, LinearIsometryEquiv.map_smul]
  exact congrArg (c • ·) ((hardyBasis ℕ).repr.symm_apply_eq.mpr ((hardyBasis ℕ).repr_self _).symm)

@[simp]
theorem bohrIso_symm_hardyBasis (α : ℕ →₀ ℕ) :
    bohrIso.symm (hardyBasis ℕ α) = lp.single 2 (bohrExponent.symm α) 1 := by
  apply bohrIso.injective
  simp

/-! ### 5. Section 2 Test Functions and Auxiliary Integrals -/

/-- The normalized linear form $L(z_1, \dots, z_N) = \frac{z_1 + \dots + z_N}{\sqrt{N}}$ on
$\mathbb{T}^N$. -/
def bampourasL (N : ℕ) (z : Fin N → Circle) : ℂ :=
  (∑ r : Fin N, (z r : ℂ)) / (Real.sqrt (N : ℝ) : ℂ)

theorem bampourasL_def (N : ℕ) (z : Fin N → Circle) :
    bampourasL N z = (∑ r : Fin N, (z r : ℂ)) / (Real.sqrt (N : ℝ) : ℂ) := by
  rw [bampourasL]

/-- The $m$-fold block product $F(z^{(1)}, \dots, z^{(m)}) = \prod_{j=1}^m L(z^{(j)})$ on
$\mathbb{T}^{mN}$. -/
def bampourasF (m N : ℕ) (z : Fin m × Fin N → Circle) : ℂ :=
  ∏ j : Fin m, bampourasL N (fun r ↦ z (j, r))

theorem bampourasF_def (m N : ℕ) (z : Fin m × Fin N → Circle) :
    bampourasF m N z = ∏ j : Fin m, bampourasL N (fun r ↦ z (j, r)) := by
  rw [bampourasF]

/-- The test function $F_t = (1 + t F)^2 - \eta t^2 F^2$ on $\mathbb{T}^{mN}$. -/
def bampourasFt (m N : ℕ) (t η : ℝ) (z : Fin m × Fin N → Circle) : ℂ :=
  (1 + (t : ℂ) * bampourasF m N z) ^ 2 - (η : ℂ) * (t : ℂ) ^ 2 * bampourasF m N z ^ 2

theorem bampourasFt_def (m N : ℕ) (t η : ℝ) (z : Fin m × Fin N → Circle) :
    bampourasFt m N t η z =
      (1 + (t : ℂ) * bampourasF m N z) ^ 2 - (η : ℂ) * (t : ℂ) ^ 2 * bampourasF m N z ^ 2 := by
  rw [bampourasFt]

/-- The test symbol $\phi_t = 1 - t^2 + t F$ on $\mathbb{T}^{mN}$. -/
def bampourasPhit (m N : ℕ) (t : ℝ) (z : Fin m × Fin N → Circle) : ℂ :=
  1 - (t : ℂ) ^ 2 + (t : ℂ) * bampourasF m N z

theorem bampourasPhit_def (m N : ℕ) (t : ℝ) (z : Fin m × Fin N → Circle) :
    bampourasPhit m N t z = 1 - (t : ℂ) ^ 2 + (t : ℂ) * bampourasF m N z := by
  rw [bampourasPhit]

/-- The auxiliary circle-average function
$D_\eta(u) = 1 + u^2 - \int_{\mathbb{T}} |(1 + u\zeta)^2 - \eta u^2 \zeta^2|\,dm_1(\zeta)$. -/
def bampourasD (η u : ℝ) : ℝ :=
  1 + u ^ 2 -
    ∫ ζ : Circle,
      ‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2‖
      ∂TauCeti.haarProb Circle

theorem bampourasD_def (η u : ℝ) :
    bampourasD η u =
      1 + u ^ 2 -
        ∫ ζ : Circle,
          ‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2‖
          ∂TauCeti.haarProb Circle := by
  rw [bampourasD]

/-- The weighted Mellin integral $I_\kappa(\eta) = \int_0^\infty \frac{D_\eta(u)}{u^{\kappa+1}}
\,du$. -/
def bampourasI (κ η : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), bampourasD η u / u ^ (κ + 1)

theorem bampourasI_def (κ η : ℝ) :
    bampourasI κ η = ∫ u in Set.Ioi (0 : ℝ), bampourasD η u / u ^ (κ + 1) := by
  rw [bampourasI]

end Papers.arxiv_2610_06728
