module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Quang Ham, Dung The Tran,
   "Erdős--Falconer distance conjecture from an analytic perspective", arXiv:2607.05926,
   https://arxiv.org/abs/2607.05926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
public import PaperLib.NumberTheory.Kloosterman.Defs
public import PaperLib.Analysis.Convex.SimplexEnvelope
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for the Semidefinite Delsarte Framework on Finite-Field Cross-Distances

Core definitions and basic algebraic APIs for `arXiv:2607.05926` (Le Quang Ham and Dung The Tran,
*Erdős--Falconer distance conjecture from an analytic perspective*):

- Distance sets `distanceSet` and nonzero distance sets `nonzeroDistanceSet` for `quadNormSq` on
  `Fin d → K`.
- Probability simplex predicates `IsProbOn`, `uniformWeight`, and the Kloosterman $L^1$
  anti-concentration average `kloostermanL1Avg`, together with `KloostermanL1Conjecture`.
- Quadratic frequency shells `freqSphere`, signs `epsSign`, unnormalized discrete Fourier
  transform `unnormalizedFourier`, normalized distance multiplicities (`selfDistVar`,
  `overlapRatio`, `zeroCrossDistVar`, `crossDistVar`), and $2 \times 2$ frequency-shell Gram
  matrices `freqGramMatrix`.

## Main declarations

- `Papers.arxiv_2607_05926.distanceSet`, `Papers.arxiv_2607_05926.nonzeroDistanceSet`
- `Papers.arxiv_2607_05926.IsProbOn`, `Papers.arxiv_2607_05926.uniformWeight`,
  `Papers.arxiv_2607_05926.kloostermanL1Avg`, `Papers.arxiv_2607_05926.KloostermanL1Conjecture`
- `Papers.arxiv_2607_05926.freqSphere`, `Papers.arxiv_2607_05926.epsSign`,
  `Papers.arxiv_2607_05926.unnormalizedFourier`
- `Papers.arxiv_2607_05926.selfDistVar`, `Papers.arxiv_2607_05926.overlapRatio`,
  `Papers.arxiv_2607_05926.zeroCrossDistVar`, `Papers.arxiv_2607_05926.crossDistVar`
- `Papers.arxiv_2607_05926.gramCrossEntry`, `Papers.arxiv_2607_05926.gramSelfEntry`,
  `Papers.arxiv_2607_05926.freqGramMatrix`

## Source correspondence

- `Erdos--Falconer_distance_conjecture_from_an_analytic_perspective.tex` (`arXiv:2607.05926`):
  - Section 1:
    `IsProbOn`, `kloostermanL1Avg`, `KloostermanL1Conjecture`.
  - Section 2: `freqSphere`, `epsSign`, `unnormalizedFourier`,
    `selfDistVar`, `overlapRatio`, `zeroCrossDistVar`, `crossDistVar`, `gramCrossEntry`,
    `gramSelfEntry`, `freqGramMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05926

open PaperLib.FiniteFieldDistance

/-! ### Distance sets -/

section DistanceSets

variable {K : Type*} [CommRing K] [DecidableEq K]

/-- The set of quadratic distances `Δ_Q(E, F) = {Q(x - y) : x ∈ E, y ∈ F}` in `Fin d → K`. -/
def distanceSet (d : ℕ) (E F : Finset (Fin d → K)) : Finset K :=
  (E ×ˢ F).image (fun p ↦ quadNormSq (p.1 - p.2))

theorem distanceSet_def (d : ℕ) (E F : Finset (Fin d → K)) :
    distanceSet d E F = (E ×ˢ F).image (fun p ↦ quadNormSq (p.1 - p.2)) := rfl

@[simp, grind =]
theorem mem_distanceSet_iff {d : ℕ} {E F : Finset (Fin d → K)} {r : K} :
    r ∈ distanceSet d E F ↔ ∃ x ∈ E, ∃ y ∈ F, quadNormSq (x - y) = r := by
  simp only [distanceSet_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h⟩⟩

/-- The set of nonzero quadratic distances `Δ_Q^×(E, F) = Δ_Q(E, F) \ {0}`. -/
def nonzeroDistanceSet (d : ℕ) (E F : Finset (Fin d → K)) : Finset K :=
  (distanceSet d E F).erase 0

theorem nonzeroDistanceSet_def (d : ℕ) (E F : Finset (Fin d → K)) :
    nonzeroDistanceSet d E F = (distanceSet d E F).erase 0 := rfl

@[simp, grind =]
theorem mem_nonzeroDistanceSet_iff {d : ℕ} {E F : Finset (Fin d → K)} {r : K} :
    r ∈ nonzeroDistanceSet d E F ↔ r ≠ 0 ∧ r ∈ distanceSet d E F := by
  simp only [nonzeroDistanceSet_def, Finset.mem_erase]

/-- Zero never belongs to `nonzeroDistanceSet d E F`. -/
theorem zero_notMem_nonzeroDistanceSet (d : ℕ) (E F : Finset (Fin d → K)) :
    (0 : K) ∉ nonzeroDistanceSet d E F :=
  Finset.notMem_erase 0 _

/-- `nonzeroDistanceSet` is monotone with respect to subset inclusion in both arguments. -/
theorem nonzeroDistanceSet_mono {d : ℕ} {E₁ E₂ F₁ F₂ : Finset (Fin d → K)}
    (hE : E₁ ⊆ E₂) (hF : F₁ ⊆ F₂) :
    nonzeroDistanceSet d E₁ F₁ ⊆ nonzeroDistanceSet d E₂ F₂ := by
  intro r hr
  rw [mem_nonzeroDistanceSet_iff, mem_distanceSet_iff] at hr ⊢
  rcases hr with ⟨hr0, x, hx, y, hy, hxy⟩
  exact ⟨hr0, x, hE hx, y, hF hy, hxy⟩

/-- Every nonzero distance set is contained in `Finset.univ.erase 0`. -/
theorem nonzeroDistanceSet_subset_erase_zero [Fintype K] (d : ℕ)
    (E F : Finset (Fin d → K)) :
    nonzeroDistanceSet d E F ⊆ Finset.univ.erase (0 : K) := by
  intro r hr
  rw [mem_nonzeroDistanceSet_iff] at hr
  exact Finset.mem_erase.mpr ⟨hr.1, Finset.mem_univ r⟩

end DistanceSets

/-! ### Probability simplex and Kloosterman L¹ anti-concentration -/

section ProbabilitySimplex

/-- A real-valued weight `lam : K → ℝ` belongs to the probability simplex `P(T)` if it is
nonnegative, supported on `T`, and sums to `1` over `T`. -/
def IsProbOn {K : Type*} (T : Finset K) (lam : K → ℝ) : Prop :=
  (∀ t : K, 0 ≤ lam t) ∧ (∀ t : K, t ∉ T → lam t = 0) ∧ ∑ t ∈ T, lam t = 1

theorem isProbOn_def {K : Type*} (T : Finset K) (lam : K → ℝ) :
    IsProbOn T lam =
      ((∀ t : K, 0 ≤ lam t) ∧ (∀ t : K, t ∉ T → lam t = 0) ∧ ∑ t ∈ T, lam t = 1) := rfl

@[simp, grind =]
theorem isProbOn_iff {K : Type*} {T : Finset K} {lam : K → ℝ} :
    IsProbOn T lam ↔
      (∀ t : K, 0 ≤ lam t) ∧ (∀ t : K, t ∉ T → lam t = 0) ∧ ∑ t ∈ T, lam t = 1 :=
  Iff.rfl

/-- Bridge from `IsProbOn T lam` to `PaperLib.Convex.IsSimplexWeight` on the subtype `↥T`. -/
theorem isProbOn_iff_isSimplexWeight_subtype {K : Type*} {T : Finset K} {lam : K → ℝ}
    (hsupp : ∀ t : K, t ∉ T → lam t = 0) :
    IsProbOn T lam ↔ PaperLib.Convex.IsSimplexWeight (fun t : ↥T ↦ lam t.1) := by
  rw [isProbOn_iff, PaperLib.Convex.isSimplexWeight_iff, Finset.univ_eq_attach,
    Finset.sum_attach]
  refine ⟨fun ⟨hnn, _, hsum⟩ ↦ ⟨fun t ↦ hnn t.1, hsum⟩, fun ⟨hnn, hsum⟩ ↦ ⟨?_, hsupp, hsum⟩⟩
  intro t
  by_cases ht : t ∈ T
  · exact hnn ⟨t, ht⟩
  · rw [hsupp t ht]

/-- Summing `lam` over `Finset.univ.erase 0` equals `1` whenever `IsProbOn T lam` and `0 ∉ T`. -/
theorem sum_erase_zero_of_isProbOn {K : Type*} [Zero K] [Finite K] [DecidableEq K]
    {T : Finset K} {lam : K → ℝ} (hlam : IsProbOn T lam) (h0 : (0 : K) ∉ T) :
    ∑ t ∈ let _ := Fintype.ofFinite K; Finset.univ.erase (0 : K), lam t = 1 := by
  let _ := Fintype.ofFinite K
  rw [← hlam.2.2]
  refine (Finset.sum_subset (fun t ht ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ h0 (by rw [← h]; exact ht), Finset.mem_univ t⟩) fun t _ htT ↦ hlam.2.1 t htT).symm

/-- The uniform probability weight `|T|⁻¹ · 1_T` on a nonempty finite set `T`. -/
noncomputable def uniformWeight {K : Type*} [DecidableEq K] (T : Finset K) (t : K) : ℝ :=
  if t ∈ T then (T.card : ℝ)⁻¹ else 0

theorem uniformWeight_def {K : Type*} [DecidableEq K] (T : Finset K) (t : K) :
    uniformWeight T t = if t ∈ T then (T.card : ℝ)⁻¹ else 0 := rfl

@[simp]
theorem uniformWeight_apply {K : Type*} [DecidableEq K] (T : Finset K) (t : K) :
    uniformWeight T t = if t ∈ T then (T.card : ℝ)⁻¹ else 0 := rfl

/-- The uniform weight on any nonempty finset `T` satisfies `IsProbOn T`. -/
theorem isProbOn_uniformWeight {K : Type*} [DecidableEq K] {T : Finset K} (hT : T.Nonempty) :
    IsProbOn T (uniformWeight T) := by
  refine ⟨fun t ↦ by dsimp [uniformWeight]; split_ifs <;> positivity,
    fun t ht ↦ by simp [uniformWeight, ht], ?_⟩
  have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  simp [uniformWeight, hcard]

end ProbabilitySimplex

section KloostermanAvg

/-- The $L^1$ average of a convex combination of Kloosterman columns:
`Φ_T(λ) = (q - 1)⁻¹ * ∑_{s ∈ K^×} |∑_{t ∈ T} λ_t K(s t)|`. -/
noncomputable def kloostermanL1Avg {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : AddChar K ℂ) (T : Finset K) (lam : K → ℝ) : ℝ :=
  ((Fintype.card K : ℝ) - 1)⁻¹ *
    ∑ s ∈ Finset.univ.erase (0 : K),
      ‖∑ t ∈ T, (lam t : ℂ) * AddChar.kloostermanSum e 1 (s * t)‖

theorem kloostermanL1Avg_def {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : AddChar K ℂ) (T : Finset K) (lam : K → ℝ) :
    kloostermanL1Avg e T lam =
      ((Fintype.card K : ℝ) - 1)⁻¹ *
        ∑ s ∈ Finset.univ.erase (0 : K),
          ‖∑ t ∈ T, (lam t : ℂ) * AddChar.kloostermanSum e 1 (s * t)‖ := rfl

/-- Real-part representation of `kloostermanL1Avg`, using the reality of Kloosterman sums. -/
theorem kloostermanL1Avg_eq_abs_re {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : AddChar K ℂ) (T : Finset K) (lam : K → ℝ) :
    kloostermanL1Avg e T lam =
      ((Fintype.card K : ℝ) - 1)⁻¹ *
        ∑ s ∈ Finset.univ.erase (0 : K),
          |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re| := by
  rw [kloostermanL1Avg_def]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have him : (∑ t ∈ T, (lam t : ℂ) * AddChar.kloostermanSum e 1 (s * t)).im = 0 := by
    simp [Complex.mul_im, AddChar.im_kloostermanSum_eq_zero]
  have hre : (∑ t ∈ T, (lam t : ℂ) * AddChar.kloostermanSum e 1 (s * t)).re =
      ∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re := by
    simp [Complex.mul_re]
  rw [← Complex.re_add_im (∑ t ∈ T, (lam t : ℂ) * AddChar.kloostermanSum e 1 (s * t)),
    him, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs, hre]

/-- `kloostermanL1Avg e T lam` is always nonnegative. -/
theorem kloostermanL1Avg_nonneg {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : AddChar K ℂ) (T : Finset K) (lam : K → ℝ) :
    0 ≤ kloostermanL1Avg e T lam := by
  rw [kloostermanL1Avg_def]
  have h1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr h1)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Uniform Kloosterman $L^1$ anti-concentration property at density threshold `α`: there exists
`c > 0` such that for every finite field `K` of odd characteristic, every nontrivial additive
character `e ≠ 1`, every nonempty `T ⊆ K^×` with `|T| ≤ α (|K| - 1)`, and every probability
measure `λ` supported on `T`, `Φ_T(λ) ≥ c`. -/
def KloostermanL1Conjecture (α : ℝ) : Prop :=
  ∃ c > 0, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    ringChar K ≠ 2 → ∀ (e : AddChar K ℂ), e ≠ 1 →
    ∀ (T : Finset K), T.Nonempty → (0 : K) ∉ T →
    (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1) →
    ∀ lam : K → ℝ, IsProbOn T lam →
    c ≤ kloostermanL1Avg e T lam

theorem kloostermanL1Conjecture_def (α : ℝ) :
    KloostermanL1Conjecture α =
      (∃ c > 0, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
        ringChar K ≠ 2 → ∀ (e : AddChar K ℂ), e ≠ 1 →
        ∀ (T : Finset K), T.Nonempty → (0 : K) ∉ T →
        (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1) →
        ∀ lam : K → ℝ, IsProbOn T lam →
        c ≤ kloostermanL1Avg e T lam) := rfl

end KloostermanAvg

/-! ### Frequency spheres, signs, unnormalized Fourier transform, and distance variables -/

section SignsAndSpheres

/-- The sign `ε_m = η(-1)^m ∈ {±1}` where `η` is the quadratic character of `K^×`. -/
def epsSign (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) : ℝ :=
  ((quadraticChar K (-1) : ℤ) : ℝ) ^ m

theorem epsSign_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :
    epsSign K m = ((quadraticChar K (-1) : ℤ) : ℝ) ^ m := rfl

/-- The square of `epsSign K m` is `1`. -/
theorem epsSign_sq (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :
    epsSign K m ^ 2 = 1 := by
  rw [epsSign_def, ← pow_mul, mul_comm m 2, pow_mul]
  have h1 : ((quadraticChar K (-1) : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero' K))
  rw [h1, one_pow]

/-- `epsSign K m` takes value `1` or `-1`. -/
theorem epsSign_eq_one_or_neg_one (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :
    epsSign K m = 1 ∨ epsSign K m = -1 :=
  sq_eq_one_iff.mp (epsSign_sq K m)

/-- The absolute value of `epsSign K m` is `1`. -/
theorem epsSign_abs (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :
    |epsSign K m| = 1 := by
  rcases epsSign_eq_one_or_neg_one K m with h | h <;> simp [h]

/-- The frequency sphere `Σ_s = {ξ ∈ K^{2m} : Q(ξ) = 4s}` for `s ∈ K`. -/
def freqSphere {K : Type*} [Field K] [Fintype K] [DecidableEq K] (m : ℕ) (s : K) :
    Finset (Fin (2 * m) → K) :=
  sphere (2 * m) (4 * s)

theorem freqSphere_def {K : Type*} [Field K] [Fintype K] [DecidableEq K] (m : ℕ) (s : K) :
    freqSphere m s = sphere (2 * m) (4 * s) := rfl

@[simp, grind =]
theorem mem_freqSphere_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ} {s : K} {xi : Fin (2 * m) → K} :
    xi ∈ freqSphere m s ↔ quadNormSq xi = 4 * s :=
  mem_sphere_iff

end SignsAndSpheres

section UnnormalizedFourier

variable {K : Type*} [CommRing K] [Fintype K]

/-- The unnormalized discrete Fourier transform `f̂(ξ) = ∑_x f(x) χ(-x · ξ)` on `K^d`. -/
noncomputable def unnormalizedFourier (d : ℕ) (e : AddChar K ℂ) (f : (Fin d → K) → ℂ)
    (xi : Fin d → K) : ℂ :=
  ∑ x : Fin d → K, f x * e (-(x ⬝ᵥ xi))

theorem unnormalizedFourier_def (d : ℕ) (e : AddChar K ℂ) (f : (Fin d → K) → ℂ)
    (xi : Fin d → K) :
    unnormalizedFourier d e f xi = ∑ x : Fin d → K, f x * e (-(x ⬝ᵥ xi)) := rfl

/-- Relation between `unnormalizedFourier` and the normalized `vecFourier` on `K^d`. -/
theorem unnormalizedFourier_eq_card_pow_mul_vecFourier (d : ℕ) (e : AddChar K ℂ)
    (f : (Fin d → K) → ℂ) (xi : Fin d → K) :
    unnormalizedFourier d e f xi = (Fintype.card K : ℂ) ^ d * vecFourier e f xi := by
  have hq : (Fintype.card K : ℂ) ^ d ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [unnormalizedFourier_def, vecFourier_def, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]

/-- Unnormalized Fourier transform of `finsetIndicator E` simplifies to `∑ x ∈ E, χ(-x · ξ)`. -/
theorem unnormalizedFourier_finsetIndicator [DecidableEq K] (d : ℕ) (e : AddChar K ℂ)
    (E : Finset (Fin d → K)) (xi : Fin d → K) :
    unnormalizedFourier d e (finsetIndicator E) xi = ∑ x ∈ E, e (-(x ⬝ᵥ xi)) := by
  rw [unnormalizedFourier_def, ← Finset.sum_subset (Finset.subset_univ E)]
  · exact Finset.sum_congr rfl fun x hx ↦ by simp [finsetIndicator_apply, hx]
  · intro x _ hx
    simp [finsetIndicator_apply, hx]

end UnnormalizedFourier

section OverlapRatio

variable {K : Type*} [DecidableEq K]

/-- Normalized overlap ratio `h^{E,F} = |E ∩ F| / |E|`. -/
noncomputable def overlapRatio {d : ℕ} (E F : Finset (Fin d → K)) : ℝ :=
  (E.card : ℝ)⁻¹ * ((E ∩ F).card : ℝ)

theorem overlapRatio_def {d : ℕ} (E F : Finset (Fin d → K)) :
    overlapRatio E F = (E.card : ℝ)⁻¹ * ((E ∩ F).card : ℝ) := rfl

/-- `overlapRatio E F` is always nonnegative. -/
theorem overlapRatio_nonneg {d : ℕ} (E F : Finset (Fin d → K)) : 0 ≤ overlapRatio E F := by
  rw [overlapRatio_def]; positivity

/-- `overlapRatio E F` is always at most `1`. -/
theorem overlapRatio_le_one {d : ℕ} (E F : Finset (Fin d → K)) : overlapRatio E F ≤ 1 := by
  rw [overlapRatio_def]
  by_cases hE : E.card = 0
  · simp [hE]
  · have hpos : (0 : ℝ) < E.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE)
    rw [inv_mul_le_one₀ hpos]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left

end OverlapRatio

section DistVars

variable {K : Type*} [CommRing K] [DecidableEq K]

/-- Normalized off-diagonal self-distance multiplicity
`a_u^E = L⁻¹ |{(x, x') ∈ E² : x ≠ x', Q(x - x') = u}|`. -/
noncomputable def selfDistVar (d : ℕ) (E : Finset (Fin d → K)) (u : K) : ℝ :=
  (E.card : ℝ)⁻¹ *
    (((E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = u)).card : ℝ)

theorem selfDistVar_def (d : ℕ) (E : Finset (Fin d → K)) (u : K) :
    selfDistVar d E u =
      (E.card : ℝ)⁻¹ *
        (((E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = u)).card : ℝ) := rfl

/-- `selfDistVar d E u` is always nonnegative. -/
theorem selfDistVar_nonneg (d : ℕ) (E : Finset (Fin d → K)) (u : K) :
    0 ≤ selfDistVar d E u := by
  rw [selfDistVar_def]; positivity

/-- For `u ≠ 0`, `selfDistVar d E u` equals `|E|⁻¹ * distCount u E E`. -/
theorem selfDistVar_ne_zero_eq (d : ℕ) (E : Finset (Fin d → K)) {u : K} (hu : u ≠ 0) :
    selfDistVar d E u = (E.card : ℝ)⁻¹ * (distCount u E E : ℝ) := by
  rw [selfDistVar_def, distCount_def, distPairs_def]
  congr 3
  ext p
  simp only [Finset.mem_filter, Finset.mem_product]
  refine ⟨fun ⟨hp, _, hq⟩ ↦ ⟨hp, hq⟩, fun ⟨hp, hq⟩ ↦ ⟨hp, fun heq ↦ ?_, hq⟩⟩
  rw [heq, sub_self, quadNormSq_zero] at hq
  exact hu hq.symm

/-- For `u = 0`, `selfDistVar d E 0 = |E|⁻¹ * (distCount 0 E E - |E|)`. -/
theorem selfDistVar_zero_eq (d : ℕ) (E : Finset (Fin d → K)) :
    selfDistVar d E 0 = (E.card : ℝ)⁻¹ * ((distCount (0 : K) E E : ℝ) - (E.card : ℝ)) := by
  rw [selfDistVar_def, distCount_def, distPairs_def]
  congr 1
  let diag := (E ×ˢ E).filter (fun p ↦ p.1 = p.2 ∧ quadNormSq (p.1 - p.2) = 0)
  have hpart :
      ((E ×ˢ E).filter (fun p ↦ quadNormSq (p.1 - p.2) = 0)).card =
        ((E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = 0)).card + diag.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun p ↦ p.1 ≠ p.2)]
    congr 1
    · congr 1; ext p; simp only [Finset.mem_filter]; tauto
    · congr 1; ext p; simp only [Finset.mem_filter, not_not, diag]; tauto
  have hdiag : diag.card = E.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ (Finset.mem_product.mp
      (Finset.mem_filter.mp hp).1).1) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun x hx ↦ ?_)
    · have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      exact Prod.ext h (h1.symm.trans (h.trans h2))
    · exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl, by simp⟩, rfl⟩
  rw [hpart, hdiag, Nat.cast_add, add_sub_cancel_right]

/-- Normalized off-diagonal zero cross-distance multiplicity
`b_0^{E,F} = L⁻¹ |{(x, y) ∈ E × F : x ≠ y, Q(x - y) = 0}|`. -/
noncomputable def zeroCrossDistVar {d : ℕ} (E F : Finset (Fin d → K)) : ℝ :=
  (E.card : ℝ)⁻¹ *
    (((E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = 0)).card : ℝ)

theorem zeroCrossDistVar_def {d : ℕ} (E F : Finset (Fin d → K)) :
    zeroCrossDistVar E F =
      (E.card : ℝ)⁻¹ *
        (((E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = 0)).card : ℝ) := rfl

/-- `zeroCrossDistVar E F` is always nonnegative. -/
theorem zeroCrossDistVar_nonneg {d : ℕ} (E F : Finset (Fin d → K)) :
    0 ≤ zeroCrossDistVar E F := by
  rw [zeroCrossDistVar_def]; positivity

/-- Decomposition of the total normalized zero-distance count into `overlapRatio` and
`zeroCrossDistVar`. -/
theorem overlapRatio_add_zeroCrossDistVar_eq {d : ℕ} (E F : Finset (Fin d → K)) :
    overlapRatio E F + zeroCrossDistVar E F = (E.card : ℝ)⁻¹ * (distCount (0 : K) E F : ℝ) := by
  rw [overlapRatio_def, zeroCrossDistVar_def, distCount_def, distPairs_def, ← mul_add]
  congr 1
  have hdiag :
      ((E ×ˢ F).filter (fun p ↦ p.1 = p.2 ∧ quadNormSq (p.1 - p.2) = 0)).card =
        (E ∩ F).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun x hx ↦ ?_)
    · have hp' := Finset.mem_filter.mp hp
      have hmem := Finset.mem_product.mp hp'.1
      exact Finset.mem_inter.mpr ⟨hmem.1, hp'.2.1 ▸ hmem.2⟩
    · have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      exact Prod.ext h (h1.symm.trans (h.trans h2))
    · have hx' := Finset.mem_inter.mp hx
      exact ⟨(x, x), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx'.1, hx'.2⟩, rfl, by simp⟩, rfl⟩
  have hpart :
      ((E ×ˢ F).filter (fun p ↦ quadNormSq (p.1 - p.2) = 0)).card =
        (E ∩ F).card +
          ((E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = 0)).card := by
    rw [← hdiag, add_comm, ← Finset.card_filter_add_card_filter_not (fun p ↦ p.1 ≠ p.2)]
    congr 1
    · congr 1; ext p; simp only [Finset.mem_filter]; tauto
    · congr 1; ext p; simp only [Finset.mem_filter, not_not]; tauto
  rw [hpart, Nat.cast_add]

/-- Normalized nonzero cross-distance multiplicity
`b_t^{E,F} = L⁻¹ |{(x, y) ∈ E × F : Q(x - y) = t}|`. -/
noncomputable def crossDistVar {d : ℕ} (E F : Finset (Fin d → K)) (t : K) : ℝ :=
  (E.card : ℝ)⁻¹ * (distCount t E F : ℝ)

theorem crossDistVar_def {d : ℕ} (E F : Finset (Fin d → K)) (t : K) :
    crossDistVar E F t = (E.card : ℝ)⁻¹ * (distCount t E F : ℝ) := rfl

/-- `crossDistVar E F t` is always nonnegative. -/
theorem crossDistVar_nonneg {d : ℕ} (E F : Finset (Fin d → K)) (t : K) :
    0 ≤ crossDistVar E F t := by
  rw [crossDistVar_def]; positivity

/-- When `|E| = |F| = L > 0` and `Δ_Q^×(E, F) ⊆ T ⊆ K^×`, the normalized cross-distance
multiplicities sum to `L - h^{E,F} - b_0^{E,F}`. -/
theorem sum_crossDistVar_eq [Finite K] {d : ℕ} {E F : Finset (Fin d → K)} {T : Finset K}
    (hcard : E.card = F.card) (hpos : 0 < E.card)
    (hsub : nonzeroDistanceSet d E F ⊆ T) (h0 : (0 : K) ∉ T) :
    ∑ t ∈ T, crossDistVar E F t =
      (E.card : ℝ) - overlapRatio E F - zeroCrossDistVar E F := by
  let _ := Fintype.ofFinite K
  have hL : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have htot : ∑ t : K, (distCount t E F : ℝ) = (E.card : ℝ) * (E.card : ℝ) := by
    exact_mod_cast (sum_distCount_eq_mul E F).trans (by rw [hcard])
  have hzero_off : ∀ t : K, t ≠ 0 → t ∉ T → distCount t E F = 0 := by
    intro t ht0 htT
    rw [distCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_distPairs_iff] at hp
    have hmem : t ∈ nonzeroDistanceSet d E F := by
      rw [mem_nonzeroDistanceSet_iff, mem_distanceSet_iff]
      exact ⟨ht0, p.1, hp.1, p.2, hp.2.1, hp.2.2⟩
    exact htT (hsub hmem)
  have hsum_T : ∑ t ∈ T, (distCount t E F : ℝ) =
      (E.card : ℝ) * (E.card : ℝ) - (distCount (0 : K) E F : ℝ) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset K)
      (fun t ↦ (distCount t E F : ℝ)) (Finset.mem_univ (0 : K))
    have hsub_sum : ∑ t ∈ Finset.univ.erase (0 : K), (distCount t E F : ℝ) =
        ∑ t ∈ T, (distCount t E F : ℝ) := by
      refine (Finset.sum_subset (fun t ht ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ h0 (by rw [← h]; exact ht), Finset.mem_univ t⟩) fun t ht htT ↦ ?_).symm
      rw [hzero_off t (Finset.mem_erase.mp ht).1 htT, Nat.cast_zero]
    rw [hsub_sum, htot] at hsplit
    linarith
  have hadd := overlapRatio_add_zeroCrossDistVar_eq E F
  simp_rw [crossDistVar_def, ← Finset.mul_sum, hsum_T]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]
  linarith [hadd]

/-- The sum of `selfDistVar d E u` over `u ∈ K^×` is at most `|E|`. -/
theorem sum_selfDistVar_le [Fintype K] {d : ℕ} (E : Finset (Fin d → K)) :
    ∑ u ∈ Finset.univ.erase (0 : K), selfDistVar d E u ≤ (E.card : ℝ) := by
  by_cases hE : E.card = 0
  · simp [selfDistVar_def, hE]
  · have hpos : (0 : ℝ) < E.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE)
    have hcongr : ∀ u ∈ Finset.univ.erase (0 : K),
        selfDistVar d E u = (E.card : ℝ)⁻¹ * (distCount u E E : ℝ) :=
      fun u hu ↦ selfDistVar_ne_zero_eq d E (Finset.mem_erase.mp hu).1
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    have hsub : ∑ u ∈ Finset.univ.erase (0 : K), (distCount u E E : ℝ) ≤
        (E.card : ℝ) * (E.card : ℝ) := by
      have htot : ∑ u : K, (distCount u E E : ℝ) = (E.card : ℝ) * (E.card : ℝ) := by
        exact_mod_cast sum_distCount_eq_mul E E
      rw [← htot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ ↦ Nat.cast_nonneg _
    calc (E.card : ℝ)⁻¹ * ∑ u ∈ Finset.univ.erase (0 : K), (distCount u E E : ℝ)
        ≤ (E.card : ℝ)⁻¹ * ((E.card : ℝ) * (E.card : ℝ)) := by
          gcongr
      _ = (E.card : ℝ) := by field_simp [hpos.ne']

end DistVars

section GramMatrix

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The off-diagonal cross Gram entry
`A_s^{E,F} = (L q^{m-1})⁻¹ ∑_{ξ ∈ Σ_s} 1̂_E(ξ) conj(1̂_F(ξ))`. -/
noncomputable def gramCrossEntry (m : ℕ) (e : AddChar K ℂ)
    (E F : Finset (Fin (2 * m) → K)) (s : K) : ℂ :=
  ((E.card : ℂ) * (Fintype.card K : ℂ) ^ (m - 1))⁻¹ *
    ∑ xi ∈ freqSphere m s,
      unnormalizedFourier (2 * m) e (finsetIndicator E) xi *
        star (unnormalizedFourier (2 * m) e (finsetIndicator F) xi)

theorem gramCrossEntry_def (m : ℕ) (e : AddChar K ℂ)
    (E F : Finset (Fin (2 * m) → K)) (s : K) :
    gramCrossEntry m e E F s =
      ((E.card : ℂ) * (Fintype.card K : ℂ) ^ (m - 1))⁻¹ *
        ∑ xi ∈ freqSphere m s,
          unnormalizedFourier (2 * m) e (finsetIndicator E) xi *
            star (unnormalizedFourier (2 * m) e (finsetIndicator F) xi) := rfl

/-- The diagonal Gram entry `A_s^E = A_s^{E,E}`. -/
noncomputable def gramSelfEntry (m : ℕ) (e : AddChar K ℂ)
    (E : Finset (Fin (2 * m) → K)) (s : K) : ℂ :=
  gramCrossEntry m e E E s

theorem gramSelfEntry_def (m : ℕ) (e : AddChar K ℂ)
    (E : Finset (Fin (2 * m) → K)) (s : K) :
    gramSelfEntry m e E s = gramCrossEntry m e E E s := rfl

/-- The $2 \times 2$ frequency-shell Gram matrix `G_s(E, F)`. -/
noncomputable def freqGramMatrix (m : ℕ) (e : AddChar K ℂ)
    (E F : Finset (Fin (2 * m) → K)) (s : K) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => gramSelfEntry m e E s
    | 0, 1 => gramCrossEntry m e E F s
    | 1, 0 => star (gramCrossEntry m e E F s)
    | 1, 1 => gramSelfEntry m e F s

theorem freqGramMatrix_apply (m : ℕ) (e : AddChar K ℂ)
    (E F : Finset (Fin (2 * m) → K)) (s : K) (i j : Fin 2) :
    freqGramMatrix m e E F s i j = match i, j with
      | 0, 0 => gramSelfEntry m e E s
      | 0, 1 => gramCrossEntry m e E F s
      | 1, 0 => star (gramCrossEntry m e E F s)
      | 1, 1 => gramSelfEntry m e F s := rfl

end GramMatrix

end Papers.arxiv_2607_05926
