module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ben Taher, K. Schmüdgen, E. H.
   Zerouali, "The Quaternionic Moment Problem", arXiv:2608.00188,
   https://arxiv.org/abs/2608.00188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00188.QuatPrelims
public import Papers.arxiv_2608_00188.QuatChoquet
public import Papers.arxiv_2608_00188.PolySpacesHermitian

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Basic.Complex.Basic

/-!
# The Quaternionic Moment Problem for Polynomial Spaces `\mathbb{H}^k[q^*, q]`

Formalizes Section 6 (`\label{mphk}`, lines 1918–2008) of *The Quaternionic Moment Problem*
(`arXiv:2608.00188`): the nonnegative hermitian polynomial cones `E^k(K)_+`, `K`-positivity and
weak `K`-positivity, the quaternionic Haviland theorem for all `k ∈ ℕ₀ ∪ {∞}` and closed `K ⊆
ℍ`, and Remark
`\label{rem6.3}` establishing that `x_1 ∈ \mathbb{H}^k[q^*, q]_{\mathrm{her}}`,
`x_1^{k+2} ∉ \mathbb{H}^k[q^*, q]_{\mathrm{her}}`, hence `\mathbb{H}^k[q^*, q]_{\mathrm{her}}`
is not an algebra for `k : ℕ`, while remaining a module over `\mathbb{R}[x_0, x_1^2+x_2^2+x_3^2]`.

## Main declarations

- `Papers.arxiv_2608_00188.polyHerPosCone`: the nonnegative hermitian polynomial cone `E^k(K)_+`
  inside `C(ℍ, ℝ)` (`L1926–1937`).
- `Papers.arxiv_2608_00188.IsPolyKPositive`, `Papers.arxiv_2608_00188.IsWeaklyPolyKPositive`,
  `Papers.arxiv_2608_00188.IsPolyKPositive.isWeaklyPolyKPositive`: `K`-positivity and weak
  `K`-positivity.
- `Papers.arxiv_2608_00188.quaternionic_haviland_tfae`,
  `Papers.arxiv_2608_00188.exists_isQuatKMomentFun_polySpaceWithTop_iff`,
  `Papers.arxiv_2608_00188.exists_isQuatKMomentFun_polySpaceWithTop_iff_weak`: the quaternionic
  Haviland theorem.
- `Papers.arxiv_2608_00188.coordCMap_one_mem_hermitianPart_polySpace`,
  `Papers.arxiv_2608_00188.coordCMap_one_pow_notMem_hermitianPart_polySpace`,
  `Papers.arxiv_2608_00188.not_isSubalgebra_hermitianPart_polySpace`,
  `Papers.arxiv_2608_00188.hermitianPartPolySymmSubmodule`,
  `Papers.arxiv_2608_00188.symmPolySubalg_smul_mem_hermitianPart_polySpace`: Remark
  `\label{rem6.3}`.

## Source correspondence

Formalizes Section 6 (`\label{mphk}`, lines 1918–2008) of
`TheQuaternionicMP.tex` (`arXiv:2608.00188`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes

Line 1928 prints `x_1^2 + x_2^2 + x_3^3` with exponent `3` on `x_3` (repeating the typo of
`\label{herhk}`) in place of `x_1^2 + x_2^2 + x_3^2`; as verified by the proof of Theorem
`\label{thm:quaternion_haviland}` (lines 1990–1993), the intended cone `E^k(K)_+` of elements in
`\mathbb{H}^k[q^*, q]_{\mathrm{her}}` nonnegative on `K` is formalized.
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Quaternion

namespace Papers.arxiv_2608_00188

open scoped Papers.arxiv_2608_00188

/-! ### 1. Positive cones `E^k(K)_+` and `K`-positivity -/

section KPositivity

/-- The nonnegative hermitian polynomial cone `E^k(K)_+` inside `C(ℍ, ℝ)` for `k : ℕ∞` and
`K : Set ℍ` (`L1926–1937`), repairing the `x_3^3` exponent typo at line 1928 so that `E^k(K)_+`
consists of all `f ∈ \mathbb{H}^k[q^*, q]_{\mathrm{her}}` nonnegative on `K`. -/
def polyHerPosCone (k : ℕ∞) (K : Set ℍ) : PointedCone ℝ C(ℍ, ℝ) :=
  quatPosConeOn K (polySpaceWithTop k)

lemma polyHerPosCone_def (k : ℕ∞) (K : Set ℍ) :
    polyHerPosCone k K = quatPosConeOn K (polySpaceWithTop k) := by
  rfl

theorem coe_polyHerPosCone (k : ℕ∞) (K : Set ℍ) :
    (polyHerPosCone k K : Set C(ℍ, ℝ)) =
      { f ∈ hermitianPart (polySpaceWithTop k) | ∀ q ∈ K, 0 ≤ f q } := by
  rw [polyHerPosCone_def, quatPosConeOn_def]

@[simp, grind =]
theorem mem_polyHerPosCone_iff {k : ℕ∞} {K : Set ℍ} {f : C(ℍ, ℝ)} :
    f ∈ polyHerPosCone k K ↔ f ∈ hermitianPart (polySpaceWithTop k) ∧ ∀ q ∈ K, 0 ≤ f q := by
  rw [polyHerPosCone_def, mem_quatPosConeOn_iff]

theorem one_mem_polyHerPosCone (k : ℕ∞) (K : Set ℍ) :
    (1 : C(ℍ, ℝ)) ∈ polyHerPosCone k K := by
  refine mem_polyHerPosCone_iff.mpr ⟨?_, fun _ _ ↦ zero_le_one⟩
  have h0 : ((0 : ℕ) : ℕ∞) ≤ k := by simp
  refine hermitianPart_mono (polySpaceWithTop_mono h0) ?_
  rw [polySpaceWithTop_natCast]
  exact symmPolySubalg_mem_hermitianPart_polySpace 0 symmPolySubalg.one_mem

theorem normSqCMap_add_one_mem_polyHerPosCone (k : ℕ∞) (K : Set ℍ) :
    normSqCMap + 1 ∈ polyHerPosCone k K := by
  refine mem_polyHerPosCone_iff.mpr ⟨normSqCMap_add_one_mem_hermitianPart k, fun q _ ↦ ?_⟩
  simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, normSqCMap_eq_norm_sq]
  positivity

theorem polyHerPosCone_mono {k l : ℕ∞} (hkl : k ≤ l) (K : Set ℍ) :
    polyHerPosCone k K ≤ polyHerPosCone l K := fun _ hf ↦
  mem_polyHerPosCone_iff.mpr
    ⟨hermitianPart_mono (polySpaceWithTop_mono hkl) (mem_polyHerPosCone_iff.mp hf).1,
      (mem_polyHerPosCone_iff.mp hf).2⟩

theorem polyHerPosCone_antitone (k : ℕ∞) {K₁ K₂ : Set ℍ} (hK : K₁ ⊆ K₂) :
    polyHerPosCone k K₂ ≤ polyHerPosCone k K₁ := fun _ hf ↦
  mem_polyHerPosCone_iff.mpr
    ⟨(mem_polyHerPosCone_iff.mp hf).1, fun q hq ↦ (mem_polyHerPosCone_iff.mp hf).2 q (hK hq)⟩

/-- Explicit characterization of `E^k(K)_+` for finite `k : ℕ` (`L1926–1932`) via
`\sum_{|\alpha| \le k+1} x^\alpha \mathbb{R}[x_0, x_1^2 + x_2^2 + x_3^2]`. -/
theorem mem_polyHerPosCone_natCast_iff (k : ℕ) {K : Set ℍ} {f : C(ℍ, ℝ)} :
    f ∈ polyHerPosCone (k : ℕ∞) K ↔
      (∃ p : multiIdxFinset k → C(ℍ, ℝ),
        (∀ α, p α ∈ symmPolySubalg) ∧ f = ∑ α : multiIdxFinset k, imagMonom α.1 * p α) ∧
        ∀ q ∈ K, 0 ≤ f q := by
  rw [mem_polyHerPosCone_iff, polySpaceWithTop_natCast, mem_hermitianPart_polySpace_iff]

/-- Polynomial-parameterized characterization of `E^k(K)_+` for finite `k : ℕ`. -/
theorem mem_polyHerPosCone_natCast_iff_mvPoly (k : ℕ) {K : Set ℍ} {f : C(ℍ, ℝ)} :
    f ∈ polyHerPosCone (k : ℕ∞) K ↔
      (∃ P : multiIdxFinset k → MvPolynomial (Fin 2) ℝ,
        f = ∑ α : multiIdxFinset k,
          imagMonom α.1 * MvPolynomial.aeval ![coordCMap 0, imagNormSqCMap] (P α)) ∧
        ∀ q ∈ K, 0 ≤ f q := by
  rw [mem_polyHerPosCone_natCast_iff]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    have hex : ∀ α : multiIdxFinset k,
        ∃ Q : MvPolynomial (Fin 2) ℝ,
          p α = MvPolynomial.aeval ![coordCMap 0, imagNormSqCMap] Q :=
      fun α ↦ mem_symmPolySubalg_iff.mp (hp α)
    choose P hP using hex
    exact ⟨P, Finset.sum_congr rfl fun α _ ↦ by rw [hP α]⟩
  · rintro ⟨P, rfl⟩
    exact ⟨fun α ↦ MvPolynomial.aeval ![coordCMap 0, imagNormSqCMap] (P α),
      fun α ↦ mem_symmPolySubalg_iff.mpr ⟨P α, rfl⟩, rfl⟩

/-- Explicit characterization of `E^\infty(K)_+` (`L1934–1937`) via
`\mathbb{R}[x_0, x_1, x_2, x_3]`. -/
theorem mem_polyHerPosCone_top_iff {K : Set ℍ} {f : C(ℍ, ℝ)} :
    f ∈ polyHerPosCone ⊤ K ↔ f ∈ mvPolyToCMap.range ∧ ∀ q ∈ K, 0 ≤ f q := by
  rw [mem_polyHerPosCone_iff, ← Subalgebra.mem_toSubmodule, hermitianPart_fullPolySpace]

theorem mem_polyHerPosCone_top_iff_exists {K : Set ℍ} {f : C(ℍ, ℝ)} :
    f ∈ polyHerPosCone ⊤ K ↔
      (∃ P : MvPolynomial (Fin 4) ℝ, mvPolyToCMap P = f) ∧ ∀ q ∈ K, 0 ≤ f q := by
  rw [mem_polyHerPosCone_top_iff]
  rfl

/-- Identification of the restriction of `E^k(K)_+` to `K` with the positive hermitian cone
`posHerCone K (restrictQuatSubmodule K (polySpaceWithTop k))` (`L1990–1993`). -/
theorem restrictRealMap_image_polyHerPosCone (k : ℕ∞) (K : Set ℍ) :
    restrictRealMap K '' (polyHerPosCone k K : Set C(ℍ, ℝ)) =
      (posHerCone K (restrictQuatSubmodule K (polySpaceWithTop k)) : Set C(K, ℝ)) := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, mem_polyHerPosCone_iff] at hf
    rw [SetLike.mem_coe, mem_posHerCone_iff,
      hermitianPart_restrictQuatSubmodule (isStarInvariant_polySpaceWithTop k)]
    exact ⟨Submodule.mem_map_of_mem hf.1, fun x ↦ by
      rw [restrictRealMap_apply]; exact hf.2 x.1 x.2⟩
  · intro hg
    rw [SetLike.mem_coe, mem_posHerCone_iff,
      hermitianPart_restrictQuatSubmodule (isStarInvariant_polySpaceWithTop k),
      Submodule.mem_map] at hg
    rcases hg with ⟨⟨f, hf_her, rfl⟩, hnn⟩
    refine ⟨f, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_polyHerPosCone_iff]
    exact ⟨hf_her, fun q hq ↦ by simpa [restrictRealMap_apply] using hnn ⟨q, hq⟩⟩

/-- Definition `\label{kpositivity}`: a real-linear functional
`L : \mathbb{H}^k[q^*, q] → \mathbb{H}` is `K`-positive if `L(f) ∈ [0, ∞)` (`IsNonnegRealQuat`)
for every hermitian polynomial `f` that is nonnegative on `K`. -/
def IsPolyKPositive (k : ℕ∞) (K : Set ℍ) (L : polySpaceWithTop k →ₗ[ℝ] ℍ) : Prop :=
  ∀ f : hermitianPart (polySpaceWithTop k), (∀ q ∈ K, 0 ≤ f.1 q) →
    IsNonnegRealQuat (L ⟨toQuatCMap f.1, toQuatCMap_mem_of_mem_hermitianPart f.2⟩)

lemma isPolyKPositive_def (k : ℕ∞) (K : Set ℍ) (L : polySpaceWithTop k →ₗ[ℝ] ℍ) :
    IsPolyKPositive k K L =
      (∀ f : hermitianPart (polySpaceWithTop k), (∀ q ∈ K, 0 ≤ f.1 q) →
        IsNonnegRealQuat (L ⟨toQuatCMap f.1, toQuatCMap_mem_of_mem_hermitianPart f.2⟩)) := by
  rfl

@[simp, grind =]
theorem isPolyKPositive_iff {k : ℕ∞} {K : Set ℍ} {L : polySpaceWithTop k →ₗ[ℝ] ℍ} :
    IsPolyKPositive k K L ↔
      ∀ f : hermitianPart (polySpaceWithTop k), (∀ q ∈ K, 0 ≤ f.1 q) →
        IsNonnegRealQuat (L ⟨toQuatCMap f.1, toQuatCMap_mem_of_mem_hermitianPart f.2⟩) :=
  Iff.rfl

theorem isPolyKPositive_iff_polyHerPosCone {k : ℕ∞} {K : Set ℍ}
    {L : polySpaceWithTop k →ₗ[ℝ] ℍ} :
    IsPolyKPositive k K L ↔
      ∀ (f : C(ℍ, ℝ)) (hf : f ∈ polyHerPosCone k K),
        IsNonnegRealQuat
          (L ⟨toQuatCMap f,
            toQuatCMap_mem_of_mem_hermitianPart (mem_polyHerPosCone_iff.mp hf).1⟩) :=
  ⟨fun h f hf ↦ h ⟨f, (mem_polyHerPosCone_iff.mp hf).1⟩ (mem_polyHerPosCone_iff.mp hf).2,
    fun h f hf ↦ h f.1 (mem_polyHerPosCone_iff.mpr ⟨f.2, hf⟩)⟩

theorem IsPolyKPositive.apply_nonneg {k : ℕ∞} {K : Set ℍ} {L : polySpaceWithTop k →ₗ[ℝ] ℍ}
    (hL : IsPolyKPositive k K L) {f : C(ℍ, ℝ)} (hf : f ∈ polyHerPosCone k K) :
    IsNonnegRealQuat
      (L ⟨toQuatCMap f, toQuatCMap_mem_of_mem_hermitianPart (mem_polyHerPosCone_iff.mp hf).1⟩) :=
  isPolyKPositive_iff_polyHerPosCone.mp hL f hf

theorem IsPolyKPositive.mono_set {k : ℕ∞} {K₁ K₂ : Set ℍ} (hK : K₁ ⊆ K₂)
    {L : polySpaceWithTop k →ₗ[ℝ] ℍ} (hL : IsPolyKPositive k K₁ L) :
    IsPolyKPositive k K₂ L :=
  fun f hf ↦ hL f fun q hq ↦ hf q (hK hq)

/-- Definition `\label{kpositivity}`: a real-linear functional
`L : \mathbb{H}^k[q^*, q] → \mathbb{H}` is weakly `K`-positive if for every `f ∈ E^k(K)_+`,
there exists `h ∈ E^k(K)_+` such that `L(f + ε h) ∈ [0, ∞)` for all `ε > 0`. -/
def IsWeaklyPolyKPositive (k : ℕ∞) (K : Set ℍ) (L : polySpaceWithTop k →ₗ[ℝ] ℍ) : Prop :=
  ∀ f : hermitianPart (polySpaceWithTop k), (∀ q ∈ K, 0 ≤ f.1 q) →
    ∃ h : hermitianPart (polySpaceWithTop k), (∀ q ∈ K, 0 ≤ h.1 q) ∧ ∀ ε : ℝ, 0 < ε →
      IsNonnegRealQuat (L ⟨toQuatCMap (f + ε • h).1,
        toQuatCMap_mem_of_mem_hermitianPart (f + ε • h).2⟩)

lemma isWeaklyPolyKPositive_def (k : ℕ∞) (K : Set ℍ) (L : polySpaceWithTop k →ₗ[ℝ] ℍ) :
    IsWeaklyPolyKPositive k K L =
      (∀ f : hermitianPart (polySpaceWithTop k), (∀ q ∈ K, 0 ≤ f.1 q) →
        ∃ h : hermitianPart (polySpaceWithTop k), (∀ q ∈ K, 0 ≤ h.1 q) ∧ ∀ ε : ℝ, 0 < ε →
          IsNonnegRealQuat (L ⟨toQuatCMap (f + ε • h).1,
            toQuatCMap_mem_of_mem_hermitianPart (f + ε • h).2⟩)) := by
  rfl

@[simp, grind =]
theorem isWeaklyPolyKPositive_iff {k : ℕ∞} {K : Set ℍ} {L : polySpaceWithTop k →ₗ[ℝ] ℍ} :
    IsWeaklyPolyKPositive k K L ↔
      ∀ f : hermitianPart (polySpaceWithTop k), (∀ q ∈ K, 0 ≤ f.1 q) →
        ∃ h : hermitianPart (polySpaceWithTop k), (∀ q ∈ K, 0 ≤ h.1 q) ∧ ∀ ε : ℝ, 0 < ε →
          IsNonnegRealQuat (L ⟨toQuatCMap (f + ε • h).1,
            toQuatCMap_mem_of_mem_hermitianPart (f + ε • h).2⟩) :=
  Iff.rfl

theorem isWeaklyPolyKPositive_iff_polyHerPosCone {k : ℕ∞} {K : Set ℍ}
    {L : polySpaceWithTop k →ₗ[ℝ] ℍ} :
    IsWeaklyPolyKPositive k K L ↔
      ∀ (f : C(ℍ, ℝ)) (hf : f ∈ polyHerPosCone k K),
        ∃ (h : C(ℍ, ℝ)) (hh : h ∈ polyHerPosCone k K), ∀ ε : ℝ, 0 < ε →
          IsNonnegRealQuat (L ⟨toQuatCMap (f + ε • h),
            toQuatCMap_mem_of_mem_hermitianPart
              ((hermitianPart (polySpaceWithTop k)).add_mem (mem_polyHerPosCone_iff.mp hf).1
                ((hermitianPart (polySpaceWithTop k)).smul_mem ε
                  (mem_polyHerPosCone_iff.mp hh).1))⟩) := by
  constructor
  · intro hweak f hf
    obtain ⟨h, hh, hε⟩ :=
      hweak ⟨f, (mem_polyHerPosCone_iff.mp hf).1⟩ (mem_polyHerPosCone_iff.mp hf).2
    exact ⟨h.1, mem_polyHerPosCone_iff.mpr ⟨h.2, hh⟩, hε⟩
  · intro hweak f hf
    obtain ⟨h, hh, hε⟩ := hweak f.1 (mem_polyHerPosCone_iff.mpr ⟨f.2, hf⟩)
    exact ⟨⟨h, (mem_polyHerPosCone_iff.mp hh).1⟩, (mem_polyHerPosCone_iff.mp hh).2, hε⟩

/-- Every `K`-positive functional on `\mathbb{H}^k[q^*, q]` is weakly `K`-positive (`L1953`). -/
theorem IsPolyKPositive.isWeaklyPolyKPositive {k : ℕ∞} {K : Set ℍ}
    {L : polySpaceWithTop k →ₗ[ℝ] ℍ} (hpos : IsPolyKPositive k K L) :
    IsWeaklyPolyKPositive k K L := by
  intro f hf
  refine ⟨0, fun _ _ ↦ le_rfl, fun ε _ ↦ ?_⟩
  simpa only [smul_zero, add_zero] using hpos f hf

end KPositivity

/-! ### 2. Quaternionic Haviland Theorem -/

section QuatHaviland

/-- **Quaternionic Haviland Theorem** (`\label{thm:quaternion_haviland}`, lines 1960–1994):
for any `k ∈ ℕ₀ ∪ {∞}`, closed subset `K ⊆ ℍ`, and two-sided `ℍ`-linear functional
`L : \mathbb{H}^k[q^*, q] → \mathbb{H}`, `K`-positivity, weak `K`-positivity, and
representability as a `K`-moment functional on `\mathbb{H}^k[q^*, q]` are equivalent. -/
theorem quaternionic_haviland_tfae (k : ℕ∞) {K : Set ℍ} (hK : IsClosed K)
    (L : polySpaceWithTop k →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop k) L) :
    List.TFAE [
      IsPolyKPositive k K L,
      IsWeaklyPolyKPositive k K L,
      ∃ μ : Measure ℍ, IsQuatKMomentFun K (polySpaceWithTop k) L μ
    ] :=
  exists_quatAmbientMoment_tfae_of_adapted hK (polySpaceWithTop k)
    (isStarInvariant_polySpaceWithTop k) (isTwoSidedHSubspace_polySpaceWithTop k)
    (isAdaptedSubspace_polySpaceWithTop k hK) L hL

/-- Equivalence `(iii) ↔ (i)` in Theorem `\label{thm:quaternion_haviland}`: `L` is a `K`-moment
functional on `\mathbb{H}^k[q^*, q]` iff `L` is `K`-positive. -/
theorem exists_isQuatKMomentFun_polySpaceWithTop_iff (k : ℕ∞) {K : Set ℍ} (hK : IsClosed K)
    (L : polySpaceWithTop k →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop k) L) :
    (∃ μ : Measure ℍ, IsQuatKMomentFun K (polySpaceWithTop k) L μ) ↔ IsPolyKPositive k K L :=
  (quaternionic_haviland_tfae k hK L hL).out 3 1

/-- Equivalence `(iii) ↔ (ii)` in Theorem `\label{thm:quaternion_haviland}`: `L` is a `K`-moment
functional on `\mathbb{H}^k[q^*, q]` iff `L` is weakly `K`-positive. -/
theorem exists_isQuatKMomentFun_polySpaceWithTop_iff_weak (k : ℕ∞) {K : Set ℍ} (hK : IsClosed K)
    (L : polySpaceWithTop k →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop k) L) :
    (∃ μ : Measure ℍ, IsQuatKMomentFun K (polySpaceWithTop k) L μ) ↔
      IsWeaklyPolyKPositive k K L :=
  (quaternionic_haviland_tfae k hK L hL).out 3 2

/-- Equivalence `(i) ↔ (ii)` in Theorem `\label{thm:quaternion_haviland}`. -/
theorem isPolyKPositive_iff_isWeaklyPolyKPositive (k : ℕ∞) {K : Set ℍ} (hK : IsClosed K)
    (L : polySpaceWithTop k →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop k) L) :
    IsPolyKPositive k K L ↔ IsWeaklyPolyKPositive k K L :=
  (quaternionic_haviland_tfae k hK L hL).out 1 2

/-- Point evaluation functional `f ↦ f q₀` on `\mathbb{H}^k[q^*, q]`, witnessing joint
satisfiability of all hypotheses in Theorem `\label{thm:quaternion_haviland}`. -/
def evalPolyFunctional (k : ℕ∞) (q₀ : ℍ) : polySpaceWithTop k →ₗ[ℝ] ℍ where
  toFun f := f.1 q₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem evalPolyFunctional_apply (k : ℕ∞) (q₀ : ℍ) (f : polySpaceWithTop k) :
    evalPolyFunctional k q₀ f = f.1 q₀ := by
  rfl

theorem isHLinearOnSubspace_evalPolyFunctional (k : ℕ∞) (q₀ : ℍ) :
    IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop k) (evalPolyFunctional k q₀) := by
  rw [isHLinearOnSubspace_iff]
  intro a b f
  rfl

theorem evalPolyFunctional_isPolyKPositive (k : ℕ∞) {K : Set ℍ} {q₀ : ℍ} (hq₀ : q₀ ∈ K) :
    IsPolyKPositive k K (evalPolyFunctional k q₀) := by
  intro f hf
  rw [evalPolyFunctional_apply, toQuatCMap_apply]
  exact isNonnegRealQuat_coe_iff.mpr (hf q₀ hq₀)

theorem evalPolyFunctional_isQuatKMomentFun_dirac (k : ℕ∞) {K : Set ℍ} {q₀ : ℍ} (hq₀ : q₀ ∈ K) :
    IsQuatKMomentFun K (polySpaceWithTop k) (evalPolyFunctional k q₀) (Measure.dirac q₀) := by
  rw [isQuatKMomentFun_iff]
  have hreg : (Measure.dirac q₀).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (Measure.dirac q₀)
  refine ⟨hreg, ?_, fun f ↦ ?_⟩
  · refine (Measure.support_subset_of_isClosed isClosed_singleton (mem_ae_iff.mpr ?_)).trans
      (Set.singleton_subset_iff.mpr hq₀)
    rw [Measure.dirac_apply' q₀ isClosed_singleton.isOpen_compl.measurableSet]
    simp
  · refine ⟨integrable_dirac (eNorm_lt_top), ?_⟩
    rw [evalPolyFunctional_apply]
    exact (integral_dirac' f.1 q₀ f.1.continuous.stronglyMeasurable).symm

end QuatHaviland

/-! ### 3. Remark `\label{rem6.3}`: non-algebra structure and module action -/

section Remark63

private lemma imagMonom_mem_hermitianPart_polySpace (k : ℕ) {α : Fin 3 → ℕ}
    (hα : α ∈ multiIdxFinset k) : imagMonom α ∈ hermitianPart (polySpace k) := by
  rw [hermitianPart_polySpace]
  exact Submodule.mem_iSup_of_mem α
    (Submodule.mem_iSup_of_mem hα ⟨1, symmPolySubalg.one_mem, mul_one _⟩)

/-- Every coordinate function `x_i` (`i : Fin 4`) belongs to `\mathbb{H}^k[q^*, q]_{\mathrm{her}}`
for all `k : ℕ`. -/
theorem coordCMap_mem_hermitianPart_polySpace (k : ℕ) (i : Fin 4) :
    coordCMap i ∈ hermitianPart (polySpace k) := by
  fin_cases i
  · exact symmPolySubalg_mem_hermitianPart_polySpace k coordCMap_zero_mem_symmPolySubalg
  · change coordCMap 1 ∈ hermitianPart (polySpace k)
    rw [show coordCMap 1 = imagMonom ![1, 0, 0] from by ext q; simp [imagMonom_apply]]
    exact imagMonom_mem_hermitianPart_polySpace k (mem_multiIdxFinset_iff.mpr (by simp))
  · change coordCMap 2 ∈ hermitianPart (polySpace k)
    rw [show coordCMap 2 = imagMonom ![0, 1, 0] from by ext q; simp [imagMonom_apply]]
    exact imagMonom_mem_hermitianPart_polySpace k (mem_multiIdxFinset_iff.mpr (by simp))
  · change coordCMap 3 ∈ hermitianPart (polySpace k)
    rw [show coordCMap 3 = imagMonom ![0, 0, 1] from by ext q; simp [imagMonom_apply]]
    exact imagMonom_mem_hermitianPart_polySpace k (mem_multiIdxFinset_iff.mpr (by simp))

/-- Remark `\label{rem6.3}`: `x_1 ∈ \mathbb{H}^k[q^*, q]_{\mathrm{her}}` for all `k : ℕ`. -/
theorem coordCMap_one_mem_hermitianPart_polySpace (k : ℕ) :
    coordCMap 1 ∈ hermitianPart (polySpace k) :=
  coordCMap_mem_hermitianPart_polySpace k 1

/-- Sharpness complement: `x_1^{k+1} ∈ \mathbb{H}^k[q^*, q]_{\mathrm{her}}` for all `k : ℕ`. -/
theorem coordCMap_one_pow_succ_mem_hermitianPart_polySpace (k : ℕ) :
    coordCMap 1 ^ (k + 1) ∈ hermitianPart (polySpace k) := by
  have h : coordCMap 1 ^ (k + 1) = imagMonom ![k + 1, 0, 0] := by
    ext q
    simp [imagMonom_apply]
  rw [h]
  exact imagMonom_mem_hermitianPart_polySpace k (mem_multiIdxFinset_iff.mpr (by simp))

private def liftImagMonom (α : Fin 3 → ℕ) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.X 1 ^ α 0 * MvPolynomial.X 2 ^ α 1 * MvPolynomial.X 3 ^ α 2

private lemma mvPolyToCMap_liftImagMonom (α : Fin 3 → ℕ) :
    mvPolyToCMap (liftImagMonom α) = imagMonom α := by
  simp [liftImagMonom, imagMonom_def, map_mul, map_pow, mvPolyToCMap_X]

private def symmMvPoly (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2] P

private lemma mvPolyToCMap_symmMvPoly (P : MvPolynomial (Fin 2) ℝ) :
    mvPolyToCMap (symmMvPoly P) = MvPolynomial.aeval ![coordCMap 0, imagNormSqCMap] P := by
  have h : mvPolyToCMap.comp
      (MvPolynomial.aeval ![MvPolynomial.X 0,
        MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2]) =
      MvPolynomial.aeval ![coordCMap 0, imagNormSqCMap] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [mvPolyToCMap_X]
    · simp [map_add, map_pow, mvPolyToCMap_X, imagNormSqCMap_def]
  exact AlgHom.congr_fun h P

private def evalComplexPoly : MvPolynomial (Fin 4) ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
    ![0, Polynomial.X, Polynomial.C Complex.I * Polynomial.X, 0]

private lemma evalComplexPoly_symmMvPoly (P : MvPolynomial (Fin 2) ℝ) :
    ∃ c : ℂ, evalComplexPoly (symmMvPoly P) = Polynomial.C c := by
  rw [symmMvPoly]
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨(r : ℂ), ?_⟩
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp [evalComplexPoly]
  | add p q ihp ihq =>
    rcases ihp with ⟨cp, hcp⟩
    rcases ihq with ⟨cq, hcq⟩
    refine ⟨cp + cq, ?_⟩
    rw [map_add, map_add, hcp, hcq, ← Polynomial.C_add]
  | mul_X p i _ =>
    refine ⟨0, ?_⟩
    rw [map_mul, map_mul]
    have hi : evalComplexPoly (symmMvPoly (MvPolynomial.X i)) = 0 := by
      rw [symmMvPoly, MvPolynomial.aeval_X]
      fin_cases i
      · change evalComplexPoly (MvPolynomial.X 0) = 0
        simp [evalComplexPoly]
      · change evalComplexPoly
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2) = 0
        rw [map_add, map_add, map_pow, map_pow, map_pow]
        have h1 : evalComplexPoly (MvPolynomial.X 1) = Polynomial.X := by simp [evalComplexPoly]
        have h2 : evalComplexPoly (MvPolynomial.X 2) = Polynomial.C Complex.I * Polynomial.X := by
          simp [evalComplexPoly]
        have h3 : evalComplexPoly (MvPolynomial.X 3) = 0 := by simp [evalComplexPoly]
        rw [h1, h2, h3, mul_pow, ← Polynomial.C_pow, Complex.I_sq]
        simp only [Polynomial.C_neg, map_one]
        ring
    rw [symmMvPoly] at hi
    rw [hi, mul_zero, Polynomial.C_0]

private lemma natDegree_evalComplexPoly_liftImagMonom (α : Fin 3 → ℕ) :
    (evalComplexPoly (liftImagMonom α)).natDegree ≤ α 0 + α 1 + α 2 := by
  rw [liftImagMonom, map_mul, map_mul, map_pow, map_pow, map_pow]
  have h0 : evalComplexPoly (MvPolynomial.X 1) = Polynomial.X := by simp [evalComplexPoly]
  have h1 : evalComplexPoly (MvPolynomial.X 2) = Polynomial.C Complex.I * Polynomial.X := by
    simp [evalComplexPoly]
  have h2 : evalComplexPoly (MvPolynomial.X 3) = 0 := by simp [evalComplexPoly]
  rw [h0, h1, h2]
  have d0 : ((Polynomial.X : Polynomial ℂ) ^ α 0).natDegree ≤ α 0 := by
    simp
  have d1 : ((Polynomial.C Complex.I * Polynomial.X) ^ α 1).natDegree ≤ α 1 := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hdeg : (Polynomial.C Complex.I * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    exact (Nat.mul_le_mul_left (α 1) hdeg).trans_eq (mul_one _)
  have d2 : ((0 : Polynomial ℂ) ^ α 2).natDegree ≤ α 2 :=
    (Polynomial.natDegree_pow_le).trans (by simp)
  refine (Polynomial.natDegree_mul_le).trans ?_
  exact Nat.add_le_add ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add d0 d1)) d2

/-- Powers `x_1^m` with `m ≥ k + 2` do not lie in `\mathbb{H}^k[q^*, q]_{\mathrm{her}}`. -/
theorem coordCMap_one_pow_notMem_hermitianPart_polySpace_of_le (k m : ℕ) (hm : k + 2 ≤ m) :
    coordCMap 1 ^ m ∉ hermitianPart (polySpace k) := by
  intro hmem
  rw [mem_hermitianPart_polySpace_iff] at hmem
  rcases hmem with ⟨p, hp, heq⟩
  have hex : ∀ α : multiIdxFinset k,
      ∃ P : MvPolynomial (Fin 2) ℝ,
        p α = MvPolynomial.aeval ![coordCMap 0, imagNormSqCMap] P :=
    fun α ↦ mem_symmPolySubalg_iff.mp (hp α)
  choose P hP using hex
  have hlift :
      mvPolyToCMap (MvPolynomial.X 1 ^ m) =
        mvPolyToCMap (∑ α : multiIdxFinset k, liftImagMonom α.1 * symmMvPoly (P α)) := by
    rw [map_pow, mvPolyToCMap_X, heq, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_mul, mvPolyToCMap_liftImagMonom, mvPolyToCMap_symmMvPoly, hP α]
  have hmv : MvPolynomial.X 1 ^ m =
      ∑ α : multiIdxFinset k, liftImagMonom α.1 * symmMvPoly (P α) :=
    mvPolyToCMap_injective hlift
  have heval := congrArg evalComplexPoly hmv
  rw [map_pow, map_sum] at heval
  have hlhs : evalComplexPoly (MvPolynomial.X 1) ^ m = (Polynomial.X : Polynomial ℂ) ^ m := by
    simp [evalComplexPoly]
  rw [hlhs] at heval
  have hterm : ∀ α : multiIdxFinset k,
      (evalComplexPoly (liftImagMonom α.1 * symmMvPoly (P α))).natDegree ≤ k + 1 := by
    intro α
    obtain ⟨c, hc⟩ := evalComplexPoly_symmMvPoly (P α)
    rw [map_mul, hc]
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp only [Polynomial.natDegree_C, add_zero]
    have hα : α.1 0 + α.1 1 + α.1 2 ≤ k + 1 := mem_multiIdxFinset_iff.mp α.2
    exact (natDegree_evalComplexPoly_liftImagMonom α.1).trans hα
  have hrhs : (∑ α : multiIdxFinset k,
      evalComplexPoly (liftImagMonom α.1 * symmMvPoly (P α))).natDegree ≤ k + 1 := by
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
    exact Finset.sup_le fun α _ ↦ hterm α
  have hdeg : ((Polynomial.X : Polynomial ℂ) ^ m).natDegree = m := by
    simp
  rw [← heval, hdeg] at hrhs
  omega

/-- Remark `\label{rem6.3}`: `x_1^{k+2} ∉ \mathbb{H}^k[q^*, q]_{\mathrm{her}}` for all `k : ℕ`. -/
theorem coordCMap_one_pow_notMem_hermitianPart_polySpace (k : ℕ) :
    coordCMap 1 ^ (k + 2) ∉ hermitianPart (polySpace k) :=
  coordCMap_one_pow_notMem_hermitianPart_polySpace_of_le k (k + 2) le_rfl

/-- Remark `\label{rem6.3}`: `\mathbb{H}^k[q^*, q]_{\mathrm{her}}` is not closed under
multiplication for any `k : ℕ`. -/
theorem not_mul_mem_hermitianPart_polySpace (k : ℕ) :
    ¬ (∀ f ∈ hermitianPart (polySpace k), ∀ g ∈ hermitianPart (polySpace k),
        f * g ∈ hermitianPart (polySpace k)) := by
  intro hmul
  have hprod : coordCMap 1 * coordCMap 1 ^ (k + 1) ∈ hermitianPart (polySpace k) :=
    hmul _ (coordCMap_one_mem_hermitianPart_polySpace k)
      _ (coordCMap_one_pow_succ_mem_hermitianPart_polySpace k)
  rw [← pow_succ'] at hprod
  exact coordCMap_one_pow_notMem_hermitianPart_polySpace k hprod

/-- Remark `\label{rem6.3}`: for every `k : ℕ`, the real vector space
`\mathbb{H}^k[q^*, q]_{\mathrm{her}}` is not a real subalgebra of `C(ℍ, ℝ)`. -/
theorem not_isSubalgebra_hermitianPart_polySpace (k : ℕ) :
    ¬ ∃ S : Subalgebra ℝ C(ℍ, ℝ), S.toSubmodule = hermitianPart (polySpace k) := by
  rintro ⟨S, hS⟩
  have hx1 : coordCMap 1 ∈ S := by
    rw [← Subalgebra.mem_toSubmodule, hS]
    exact coordCMap_one_mem_hermitianPart_polySpace k
  have hpow : coordCMap 1 ^ (k + 2) ∈ S := S.pow_mem hx1 (k + 2)
  rw [← Subalgebra.mem_toSubmodule, hS] at hpow
  exact coordCMap_one_pow_notMem_hermitianPart_polySpace k hpow

/-- Remark `\label{rem6.3}`: `\mathbb{H}^k[q^*, q]_{\mathrm{her}}` is closed under left
multiplication (scalar action) by the symmetric polynomial subalgebra
`\mathbb{R}[x_0, x_1^2 + x_2^2 + x_3^2]`. -/
theorem symmPolySubalg_smul_mem_hermitianPart_polySpace (k : ℕ) {p f : C(ℍ, ℝ)}
    (hp : p ∈ symmPolySubalg) (hf : f ∈ hermitianPart (polySpace k)) :
    p * f ∈ hermitianPart (polySpace k) := by
  rw [mul_comm]
  exact symmPolySubalg_mul_mem_hermitianPart_polySpace k hf hp

/-- Remark `\label{rem6.3}`: `\mathbb{H}^k[q^*, q]_{\mathrm{her}}` viewed as a submodule over
`\mathbb{R}[x_0, x_1^2 + x_2^2 + x_3^2]` (`symmPolySubalg`). -/
def hermitianPartPolySymmSubmodule (k : ℕ) : Submodule symmPolySubalg C(ℍ, ℝ) where
  carrier := (hermitianPart (polySpace k) : Set C(ℍ, ℝ))
  zero_mem' := (hermitianPart (polySpace k)).zero_mem
  add_mem' := (hermitianPart (polySpace k)).add_mem
  smul_mem' p _ hf := symmPolySubalg_smul_mem_hermitianPart_polySpace k p.2 hf

theorem coe_hermitianPartPolySymmSubmodule (k : ℕ) :
    (hermitianPartPolySymmSubmodule k : Set C(ℍ, ℝ)) =
      (hermitianPart (polySpace k) : Set C(ℍ, ℝ)) := by
  ext f
  rfl

@[simp, grind =]
theorem mem_hermitianPartPolySymmSubmodule_iff {k : ℕ} {f : C(ℍ, ℝ)} :
    f ∈ hermitianPartPolySymmSubmodule k ↔ f ∈ hermitianPart (polySpace k) := by
  rfl

end Remark63

end Papers.arxiv_2608_00188

end
