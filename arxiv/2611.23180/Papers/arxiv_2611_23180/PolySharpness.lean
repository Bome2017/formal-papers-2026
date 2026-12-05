module

/- Source paper attribution (adapted work):
   Adapted from: Guy Blachar, Jonathan Hermon and Justin Salez, "Cutoff on abelian groups",
   arXiv:2611.23180 (v1), https://arxiv.org/abs/2611.23180.
   Copyright (c) 2026 Guy Blachar, Jonathan Hermon and Justin Salez,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2611_23180.BasicBounds
public import Papers.arxiv_2611_23180.CyclicFourier

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cayley Walk Infrastructure for Polynomial Sharpness Examples

Bridge between discrete Fourier analysis on cyclic groups (`CyclicFourier`) and continuous-time
abelian random walks (`Defs`, `BasicBounds`), Cayley walk jump distributions, the probabilistic
collision/spectral-radius existence lemma, asymptotic/Poisson/convolution-support helpers, and the
convex-combination decomposition for interval-augmented symmetric Cayley sets.

## Main declarations

- `ProbabilityTheory.cayleyWalkDist`, `ProbabilityTheory.isProbDist_cayleyWalkDist`,
  `ProbabilityTheory.abelianWalkSupport_cayleyWalkDist`,
  `ProbabilityTheory.abelianWalkMinProb_cayleyWalkDist`: jump distribution of the simple random
  walk on an abelian Cayley graph $\mathrm{Cay}(G, S)$.
- `ProbabilityTheory.one_sub_spectralRadiusZMod_le_abelianWalkSpectralGap`,
  `ProbabilityTheory.abelianWalkDist_eq_zmod_ctmcMaxTvDist`,
  `ProbabilityTheory.isIrreducibleAbelianWalk_of_spectralRadiusZMod_lt_one`: cyclic Fourier
  character bridge to spectral gap, continuous-time mixing distance, and irreducibility.
- `ProbabilityTheory.signedElem`, `ProbabilityTheory.exists_good_signedElem_tuple`: probabilistic
  union bound yielding collision-free symmetric Cayley sets with small spectral radius.
- `ProbabilityTheory.symmIntervalDist`, `ProbabilityTheory.cayleyWalkDist_signedElem_eq`,
  `ProbabilityTheory.abelianWalkStdMixTime_le_of_spectralRadiusZMod_le`: convex-combination
  decomposition and Poisson-tail mixing upper bound used in Proposition 4 and Theorem 2.

## Source correspondence

`draft.tex` (`arXiv:2611.23180v1`, Section 3.2):
- Cayley walk distributions, probabilistic existence (`lm:random` extension), and the interval
  decomposition (\ref{def:S})--(\ref{def:nu}) feeding Proposition 4 (`\label{pr:poly}`) in
  `SharpnessExamples` and Theorem 2 (`\label{th:sharp}`) in `NearLogSharpness`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped BigOperators ENNReal NNReal Matrix Topology

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

/-! ### 1. Simple random walks on abelian Cayley graphs -/

section CayleyWalkDist

variable {G : Type*} [DecidableEq G]

/-- Simple random walk jump distribution on the Cayley graph $\mathrm{Cay}(G, S)$:
uniform on $S$, defaulting to $0$ outside $S$. -/
def cayleyWalkDist (S : Finset G) (g : G) : ℝ :=
  if g ∈ S then (S.card : ℝ)⁻¹ else 0

/-- Definitional expansion of `ProbabilityTheory.cayleyWalkDist`. -/
lemma cayleyWalkDist_def (S : Finset G) :
    cayleyWalkDist S = fun g ↦ if g ∈ S then (S.card : ℝ)⁻¹ else 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.cayleyWalkDist`. -/
@[simp, grind =]
lemma cayleyWalkDist_apply (S : Finset G) (g : G) :
    cayleyWalkDist S g = if g ∈ S then (S.card : ℝ)⁻¹ else 0 := rfl

/-- Symmetry of `cayleyWalkDist S` when $S = -S$. -/
theorem cayleyWalkDist_neg_of_symm [AddCommGroup G] {S : Finset G} (hsym : ∀ s ∈ S, -s ∈ S)
    (g : G) :
    cayleyWalkDist S (-g) = cayleyWalkDist S g := by
  have hmem : (-g ∈ S) ↔ (g ∈ S) :=
    ⟨fun h ↦ by simpa using hsym (-g) h, fun h ↦ hsym g h⟩
  simp [cayleyWalkDist_apply, hmem]

section FintypeWalk

variable [Fintype G]

/-- For any nonempty finite generating set $S$, `cayleyWalkDist S` is a probability
distribution. -/
theorem isProbDist_cayleyWalkDist {S : Finset G} (hS : S.Nonempty) :
    IsProbDist (cayleyWalkDist S) := by
  rw [isProbDist_iff]
  refine ⟨fun g ↦ ?_, ?_⟩
  · simp only [cayleyWalkDist_apply]
    split_ifs <;> positivity
  · simp only [cayleyWalkDist_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    exact mul_inv_cancel₀ hcard

/-- The support of `cayleyWalkDist S` is `S`. -/
@[simp]
theorem abelianWalkSupport_cayleyWalkDist (S : Finset G) :
    abelianWalkSupport (cayleyWalkDist S) = S := by
  ext g
  rw [mem_abelianWalkSupport_iff, cayleyWalkDist_apply]
  constructor
  · intro h
    by_contra hg
    simp [hg] at h
  · intro hg
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨g, hg⟩
    simp [hg, hpos]

/-- The minimum nonzero jump probability of `cayleyWalkDist S` is `|S|⁻¹`. -/
@[simp]
theorem abelianWalkMinProb_cayleyWalkDist {S : Finset G} (hS : S.Nonempty) :
    abelianWalkMinProb (cayleyWalkDist S) (isProbDist_cayleyWalkDist hS) = (S.card : ℝ)⁻¹ := by
  rw [abelianWalkMinProb_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := hS
    exact (Finset.inf'_le _ (by simpa [abelianWalkSupport_cayleyWalkDist] using hs)).trans_eq
      (by simp [cayleyWalkDist_apply, hs])
  · rw [Finset.le_inf'_iff]
    intro s hs
    rw [abelianWalkSupport_cayleyWalkDist] at hs
    simp [cayleyWalkDist_apply, hs]

/-- Irreducibility of `cayleyWalkDist S` is equivalent to `S` generating `G`. -/
theorem isIrreducibleAbelianWalk_cayleyWalkDist_iff [AddCommGroup G] (S : Finset G) :
    IsIrreducibleAbelianWalk (cayleyWalkDist S) ↔ AddSubgroup.closure (S : Set G) = ⊤ := by
  rw [isIrreducibleAbelianWalk_iff]
  have hset : {s : G | 0 < cayleyWalkDist S s} = (S : Set G) := by
    ext s
    rw [Set.mem_ofPred_eq, ← mem_abelianWalkSupport_iff, abelianWalkSupport_cayleyWalkDist,
      Finset.mem_coe]
  rw [hset]

end FintypeWalk

end CayleyWalkDist

/-! ### 2. Cyclic Fourier bridge (`CyclicFourier` ↔ `Defs` / `BasicBounds`) -/

section CyclicBridge

variable {n : ℕ} [NeZero n]

private def zmodChar (z : ZMod n) : Multiplicative (ZMod n) →* ℂˣ where
  toFun m := Units.mk0 (ZMod.stdAddChar (m.toAdd * z) : ℂ) (by
    intro h
    have hn : ‖(ZMod.stdAddChar (m.toAdd * z) : ℂ)‖ = 1 := Circle.norm_coe _
    rw [h, norm_zero] at hn
    norm_num at hn)
  map_one' := by ext; simp
  map_mul' m₁ m₂ := by
    ext
    simp only [toAdd_mul, add_mul, AddChar.map_add_eq_mul, Units.val_mul, Units.val_mk0]

private lemma zmodChar_apply (z x : ZMod n) :
    (zmodChar z (Multiplicative.ofAdd x) : ℂ) = ZMod.stdAddChar (x * z) := rfl

private lemma zmodChar_ne_one_iff (z : ZMod n) : zmodChar z ≠ 1 ↔ z ≠ 0 := by
  constructor
  · intro h hz
    subst hz
    apply h
    ext m
    simp [zmodChar]
  · intro hz h
    apply hz
    have h1 : (zmodChar z (Multiplicative.ofAdd (1 : ZMod n)) : ℂ) = 1 := by
      rw [h]; simp
    have h0 : ZMod.stdAddChar z = ZMod.stdAddChar (0 : ZMod n) := by
      simpa [zmodChar_apply] using h1
    exact ZMod.injective_stdAddChar h0

private lemma exists_zmodChar_eq (χ : Multiplicative (ZMod n) →* ℂˣ) :
    ∃ z : ZMod n, χ = zmodChar z := by
  let w : ℂ := χ (Multiplicative.ofAdd (1 : ZMod n))
  have hw : w ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
      ZMod.natCast_self, ofAdd_zero, map_one, Units.val_one]
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) n :=
    Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  obtain ⟨k, _, hk⟩ := hprim.eq_pow_of_pow_eq_one hw
  refine ⟨(k : ZMod n), MonoidHom.ext fun m ↦ Units.ext ?_⟩
  have h1 : ZMod.stdAddChar (k : ZMod n) = w := by
    rw [← hk, ← Complex.exp_nat_mul]
    have hcast : (((k : ℕ) : ℤ) : ZMod n) = (k : ZMod n) := by push_cast; rfl
    rw [← hcast, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  have hm : m = Multiplicative.ofAdd (m.toAdd.val • (1 : ZMod n)) := by
    simp
  calc (χ m : ℂ)
      = (χ (Multiplicative.ofAdd (1 : ZMod n)) : ℂ) ^ m.toAdd.val := by
        conv_lhs => rw [hm, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
    _ = w ^ m.toAdd.val := rfl
    _ = ZMod.stdAddChar (k : ZMod n) ^ m.toAdd.val := by rw [h1]
    _ = ZMod.stdAddChar (m.toAdd * (k : ZMod n)) := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    _ = (zmodChar (k : ZMod n) m : ℂ) := rfl

private lemma abelianFourier_zmodChar (μ : ZMod n → ℝ) (z : ZMod n) :
    abelianFourier μ (zmodChar z) = fourierTransformZMod μ z := by
  rw [abelianFourier_def, fourierTransformZMod_eq_sum_stdAddChar]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [zmodChar_apply]

/-- For every character `χ : Multiplicative (ZMod n) →* ℂˣ`, there exists `z : ZMod n`
matching `χ` via `fourierTransformZMod` and preserving nontriviality. -/
theorem exists_zmod_eq_abelianFourier (μ : ZMod n → ℝ) (χ : Multiplicative (ZMod n) →* ℂˣ) :
    ∃ z : ZMod n, (χ ≠ 1 ↔ z ≠ 0) ∧ abelianFourier μ χ = fourierTransformZMod μ z := by
  obtain ⟨z, rfl⟩ := exists_zmodChar_eq χ
  exact ⟨z, zmodChar_ne_one_iff z, abelianFourier_zmodChar μ z⟩

/-- Spectral-gap lower bound in terms of `spectralRadiusZMod` for `abelianWalkSpectralGap`:
$1 - \varrho(\mu) \le \mathrm{gap}(\mu)$. -/
theorem one_sub_spectralRadiusZMod_le_abelianWalkSpectralGap {μ : ZMod n → ℝ}
    (hμ : IsProbDist μ) :
    1 - spectralRadiusZMod μ ≤ abelianWalkSpectralGap μ := by
  by_cases hn : n ≤ 1
  · have hrad := spectralRadiusZMod_of_le_one hn μ
    have hgap := abelianWalkSpectralGap_nonneg hμ
    have hsub : Subsingleton (ZMod n) := by
      have hn1 : n = 1 := by have := NeZero.pos n; omega
      subst hn1; infer_instance
    have hno : ¬ ∃ f : ZMod n → ℝ, 0 < abelianVar f := by
      rintro ⟨f, hf⟩
      have h0 : abelianVar f = 0 := by
        rw [← abelianVar_sub_const f (f 0)]
        have hzero : ∀ x : ZMod n, f x - f 0 = 0 := fun x ↦ by
          rw [hsub.elim x 0, sub_self]
        rw [abelianVar_eq_sum_sq_of_sum_eq_zero (by simp [hzero])]
        simp [hzero]
      linarith
    classical
    rw [abelianWalkSpectralGap_def, ite_eq_right hno, hrad, sub_zero]
  · have h1lt : 1 < n := Nat.lt_of_not_ge hn
    have _instNt : Nontrivial (ZMod n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by simpa [ZMod.card] using h1lt)
    obtain ⟨χ, hχ_ne, hgap_eq, _⟩ := abelianWalkSpectralGap_eq_inf_char hμ
    obtain ⟨z, hz_iff, hft⟩ := exists_zmod_eq_abelianFourier μ χ
    have hz_ne : z ≠ 0 := hz_iff.mp hχ_ne
    have hre : (abelianFourier μ χ).re ≤ spectralRadiusZMod μ := by
      rw [hft]
      exact (Complex.re_le_norm _).trans (norm_fourierTransformZMod_le_spectralRadiusZMod μ hz_ne)
    linarith

/-- On `ZMod n`, `abelianWalkDist μ t` coincides with
`(zmodWalkGenerator μ).ctmcMaxTvDist (TauCeti.uniformProb (ZMod n)) t`. -/
theorem abelianWalkDist_eq_zmod_ctmcMaxTvDist (μ : ZMod n → ℝ) (t : ℝ) :
    abelianWalkDist μ t = (zmodWalkGenerator μ).ctmcMaxTvDist (TauCeti.uniformProb (ZMod n)) t := by
  rw [abelianWalkDist_eq_ctmcMaxTvDist]
  have hgen : abelianWalkGenerator μ = zmodWalkGenerator μ := by
    ext x y
    rw [abelianWalkGenerator_apply, zmodWalkGenerator_apply]
  rw [hgen]

/-- Any probability distribution on `ZMod n` with `spectralRadiusZMod μ < 1` is irreducible. -/
theorem isIrreducibleAbelianWalk_of_spectralRadiusZMod_lt_one {μ : ZMod n → ℝ}
    (hμ : IsProbDist μ) (hρ : spectralRadiusZMod μ < 1) :
    IsIrreducibleAbelianWalk μ := by
  by_contra hnirr
  rw [isIrreducibleAbelianWalk_iff] at hnirr
  let H : AddSubgroup (ZMod n) := AddSubgroup.closure {s : ZMod n | 0 < μ s}
  have _instFH : Fintype H := Fintype.ofFinite H
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr hnirr
  obtain ⟨x₀, -, hx₀⟩ := IsConcreteLE.exists_of_lt hH_lt
  have hcard_lt : Fintype.card H < Fintype.card (ZMod n) :=
    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (by simpa using hx₀)
  rw [ZMod.card] at hcard_lt
  have hcard_pos : 0 < Fintype.card H := Fintype.card_pos
  let z : ZMod n := (Fintype.card H : ZMod n)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hval := congrArg ZMod.val hz0
    dsimp only [z] at hval
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hcard_lt, ZMod.val_zero] at hval
    omega
  have hz_mul : ∀ s ∈ H, s * z = 0 := by
    intro s hs
    have hns : Fintype.card H • (⟨s, hs⟩ : H) = 0 := card_nsmul_eq_zero
    have hns' : Fintype.card H • s = 0 := congrArg Subtype.val hns
    simpa [z, nsmul_eq_mul, mul_comm] using hns'
  have hft : fourierTransformZMod μ z = 1 := by
    rw [fourierTransformZMod_eq_sum_stdAddChar]
    have hterm : ∀ s : ZMod n, (μ s : ℂ) * ZMod.stdAddChar (s * z) = (μ s : ℂ) := by
      intro s
      by_cases hs : s ∈ abelianWalkSupport μ
      · have hsH : s ∈ H := AddSubgroup.subset_closure ((mem_abelianWalkSupport_iff _ _).mp hs)
        rw [hz_mul s hsH, AddChar.map_zero_eq_one, mul_one]
      · have h0 : μ s = 0 := by
          rw [mem_abelianWalkSupport_iff] at hs
          exact le_antisymm (not_lt.mp hs) (hμ.nonneg s)
        simp [h0]
    simp_rw [hterm, ← Complex.ofReal_sum, hμ.sum_eq_one, Complex.ofReal_one]
  have hle : 1 ≤ spectralRadiusZMod μ := by
    have hnorm : ‖fourierTransformZMod μ z‖ = 1 := by rw [hft, norm_one]
    rw [← hnorm]
    exact norm_fourierTransformZMod_le_spectralRadiusZMod μ hz_ne
  linarith

/-- Trivial upper bound `abelianWalkSpectralGap μ ≤ 2` on nontrivial groups. -/
theorem abelianWalkSpectralGap_le_two {G : Type*} [AddCommGroup G] [Fintype G] [Nontrivial G]
    {μ : G → ℝ} (hμ : IsProbDist μ) :
    abelianWalkSpectralGap μ ≤ 2 := by
  obtain ⟨χ, hχ_ne, hgap_eq, _⟩ := abelianWalkSpectralGap_eq_inf_char hμ
  rw [hgap_eq]
  have hre : -1 ≤ (abelianFourier μ χ).re := by
    have h1 := (neg_abs_le (abelianFourier μ χ).re)
    have h2 := (Complex.abs_re_le_norm (abelianFourier μ χ)).trans (norm_abelianFourier_le_one hμ χ)
    linarith
  linarith

end CyclicBridge

/-! ### 3. Probabilistic collision and spectral-radius existence lemma -/

section ProbabilisticConstruction

/-- Signed element indexed by `Bool × (Fin m ⊕ Fin d × Fin (2 * m + 1))` for a tuple
`ω : Fin (d + m) → ZMod N`, representing `± Z_j` (`inl j`) and `± (Y_i + (k - m))`
(`inr (i, k)`). -/
def signedElem {N d : ℕ} (m : ℕ) (ω : Fin (d + m) → ZMod N) :
    Bool × (Fin m ⊕ Fin d × Fin (2 * m + 1)) → ZMod N
  | (false, Sum.inl j) => ω (Fin.natAdd d j)
  | (true, Sum.inl j) => -ω (Fin.natAdd d j)
  | (false, Sum.inr (i, k)) => ω (Fin.castAdd m i) + (((k : ℕ) : ℤ) - m : ZMod N)
  | (true, Sum.inr (i, k)) => -(ω (Fin.castAdd m i) + (((k : ℕ) : ℤ) - m : ZMod N))

@[simp]
lemma signedElem_true {N d : ℕ} (m : ℕ) (ω : Fin (d + m) → ZMod N)
    (idx : Fin m ⊕ Fin d × Fin (2 * m + 1)) :
    signedElem m ω (true, idx) = -signedElem m ω (false, idx) := by
  rcases idx with j | ⟨i, k⟩ <;> rfl

lemma signedElem_not {N d : ℕ} (m : ℕ) (ω : Fin (d + m) → ZMod N) (b : Bool)
    (idx : Fin m ⊕ Fin d × Fin (2 * m + 1)) :
    signedElem m ω (!b, idx) = -signedElem m ω (b, idx) := by
  cases b <;> rcases idx with j | ⟨i, k⟩ <;> simp [signedElem]

private def signedCoord {d : ℕ} (m : ℕ) :
    Fin m ⊕ Fin d × Fin (2 * m + 1) → Fin (d + m)
  | Sum.inl j => Fin.natAdd d j
  | Sum.inr (i, _) => Fin.castAdd m i

private def signedOffset {N d : ℕ} (m : ℕ) :
    Fin m ⊕ Fin d × Fin (2 * m + 1) → ZMod N
  | Sum.inl _ => 0
  | Sum.inr (_, k) => (((k : ℕ) : ℤ) - m : ZMod N)

private lemma signedElem_eq_coord_offset {N d : ℕ} (m : ℕ) (ω : Fin (d + m) → ZMod N)
    (b : Bool) (idx : Fin m ⊕ Fin d × Fin (2 * m + 1)) :
    signedElem m ω (b, idx) =
      (if b then (-1 : ZMod N) else 1) * (ω (signedCoord m idx) + signedOffset m idx) := by
  cases b <;> rcases idx with j | ⟨i, k⟩ <;>
    simp [signedElem, signedCoord, signedOffset]

private lemma card_filter_two_mul_eq_le (N : ℕ) [NeZero N] (c : ZMod N) :
    (Finset.univ.filter fun x : ZMod N ↦ (2 : ZMod N) * x = c).card ≤ 2 := by
  let S := Finset.univ.filter fun x : ZMod N ↦ (2 : ZMod N) * x = c
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_eq : (2 : ZMod N) * x₀ = c := (Finset.mem_filter.mp hx₀).2
    have hsub : S ⊆ {x₀, x₀ + ((N / 2 : ℕ) : ZMod N)} := by
      intro x hx
      have hx_eq : (2 : ZMod N) * x = c := (Finset.mem_filter.mp hx).2
      have hdiff : (2 : ZMod N) * (x - x₀) = 0 := by rw [mul_sub, hx_eq, hx₀_eq, sub_self]
      have hval_dvd : N ∣ 2 * (x - x₀).val := by
        have hz : ((2 * (x - x₀).val : ℕ) : ZMod N) = 0 := by
          push_cast; simpa using hdiff
        exact (ZMod.natCast_eq_zero_iff (2 * (x - x₀).val) N).mp hz
      have hlt : (x - x₀).val < N := ZMod.val_lt (x - x₀)
      rcases hval_dvd with ⟨q, hq⟩
      have hq_lt : q < 2 := by nlinarith
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl
      · have hv0 : (x - x₀).val = 0 := by omega
        have hx_x₀ : x - x₀ = 0 := ZMod.val_injective N (by simpa using hv0)
        simp [sub_eq_zero.mp hx_x₀]
      · have hv_half : (x - x₀).val = N / 2 := by omega
        have hx_half : x - x₀ = ((N / 2 : ℕ) : ZMod N) := by
          apply ZMod.val_injective N
          rw [hv_half, ZMod.val_natCast,
            Nat.mod_eq_of_lt (Nat.div_lt_self (NeZero.pos N) (by decide))]
        rw [Finset.mem_insert, Finset.mem_singleton]
        right
        exact eq_add_of_sub_eq' hx_half
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · dsimp only [S] at hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 2

private lemma prob_uniformFintype_real_eq {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (A : Set α) :
    (PMF.uniformFintype α).toMeasure.real A =
      (∑ a : α, Set.indicator A (fun _ ↦ (1 : ℝ)) a) / (Fintype.card α : ℝ) := by
  classical
  rw [Measure.real_def]
  simp only [PMF.toMeasure_apply_fintype, PMF.uniformFintype_apply, Set.indicator_apply]
  have hsum : ∑ a : α, (if a ∈ A then (Fintype.card α : ℝ≥0∞)⁻¹ else 0) =
      (∑ a : α, if a ∈ A then (1 : ℝ≥0∞) else 0) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  congr 1
  rw [ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

private lemma prob_uniformFintype_pi_sum {N M k r : ℕ} [NeZero N]
    (e_idx : Fin k ⊕ Fin r ≃ Fin M) (E : Set (Fin k → ZMod N)) :
    (PMF.uniformFintype (Fin M → ZMod N)).toMeasure.real
        {ω : Fin M → ZMod N | (fun i ↦ ω (e_idx (Sum.inl i))) ∈ E} =
      (PMF.uniformFintype (Fin k → ZMod N)).toMeasure.real E := by
  classical
  let e : (Fin M → ZMod N) ≃ (Fin k → ZMod N) × (Fin r → ZMod N) :=
    (Equiv.piCongrLeft (fun _ ↦ ZMod N) e_idx).symm.trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin r) (ZMod N))
  have he_fst (ω : Fin M → ZMod N) : (e ω).1 = fun i ↦ ω (e_idx (Sum.inl i)) := rfl
  rw [prob_uniformFintype_real_eq, prob_uniformFintype_real_eq]
  have hsum_eq : ∑ ω : Fin M → ZMod N,
      Set.indicator {ω | (fun i ↦ ω (e_idx (Sum.inl i))) ∈ E} (fun _ ↦ (1 : ℝ)) ω =
      (Fintype.card (Fin r → ZMod N) : ℝ) *
        ∑ y : Fin k → ZMod N, Set.indicator E (fun _ ↦ (1 : ℝ)) y := by
    have h1 := Fintype.sum_equiv e
      (fun ω ↦ Set.indicator {ω | (fun i ↦ ω (e_idx (Sum.inl i))) ∈ E} (fun _ ↦ (1 : ℝ)) ω)
      (fun p ↦ Set.indicator E (fun _ ↦ (1 : ℝ)) p.1)
      fun ω ↦ by simp only [Set.indicator_apply, Set.mem_ofPred_eq, he_fst]
    rw [h1, Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard_eq : (Fintype.card (Fin M → ZMod N) : ℝ) =
      (Fintype.card (Fin k → ZMod N) : ℝ) * (Fintype.card (Fin r → ZMod N) : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have hr_ne : (Fintype.card (Fin r → ZMod N) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum_eq, hcard_eq]
  field_simp [hr_ne]

private lemma prob_uniformFintype_split_card_le {N M : ℕ} [NeZero N] (p : Fin M) (k : ℕ)
    (R : (Fin M → ZMod N) → Prop) [DecidablePred R]
    (hcard : ∀ ω' : {j : Fin M // j ≠ p} → ZMod N,
      (Finset.univ.filter fun x : ZMod N ↦
        R ((Equiv.piSplitAt p (fun _ : Fin M ↦ ZMod N)).symm (x, ω'))).card ≤ k) :
    (PMF.uniformFintype (Fin M → ZMod N)).toMeasure.real {ω | R ω} ≤ (k : ℝ) / (N : ℝ) := by
  let Ω := Fin M → ZMod N
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  let e := Equiv.piSplitAt p (fun _ : Fin M ↦ ZMod N)
  have hreal : P.real {ω | R ω} =
      (∑ ω : Ω, if R ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
    rw [Measure.real_def]
    simp only [P, PMF.toMeasure_apply_fintype, PMF.uniformFintype_apply, Set.indicator_apply,
      Set.mem_ofPred_eq]
    have hsum : ∑ ω : Ω, (if R ω then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0) =
        (∑ ω : Ω, if R ω then (1 : ℝ≥0∞) else 0) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      split_ifs <;> simp
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
    congr 1
    rw [ENNReal.toReal_sum (fun ω _ ↦ by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  rw [hreal]
  let Ω' := ∀ j : {j : Fin M // j ≠ p}, ZMod N
  have hsum_le : ∑ ω : Ω, (if R ω then (1 : ℝ) else 0) ≤
      (Fintype.card Ω' : ℝ) * (k : ℝ) := by
    have he : ∑ ω : Ω, (if R ω then (1 : ℝ) else 0) =
        ∑ q : ZMod N × Ω', (if R (e.symm q) then (1 : ℝ) else 0) :=
      Fintype.sum_equiv e _ _ fun ω ↦ by rw [e.symm_apply_apply]
    rw [he, Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ ω' : Ω', ∑ x : ZMod N, (if R (e.symm (x, ω')) then (1 : ℝ) else 0)
        = ∑ ω' : Ω', ((Finset.univ.filter fun x : ZMod N ↦ R (e.symm (x, ω'))).card : ℝ) := by
          refine Finset.sum_congr rfl fun ω' _ ↦ ?_
          rw [Finset.card_filter]
          push_cast
          rfl
      _ ≤ ∑ _ω' : Ω', (k : ℝ) := Finset.sum_le_sum fun ω' _ ↦ by exact_mod_cast hcard ω'
      _ = (Fintype.card Ω' : ℝ) * (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_eq : (Fintype.card Ω : ℝ) = (N : ℝ) * (Fintype.card Ω' : ℝ) := by
    have hec : Fintype.card Ω = Fintype.card (ZMod N × Ω') := Fintype.card_congr e
    rw [hec, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  have hΩ'_pos : (0 : ℝ) < Fintype.card Ω' := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  calc (∑ ω : Ω, if R ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ)
      ≤ ((Fintype.card Ω' : ℝ) * (k : ℝ)) / ((N : ℝ) * (Fintype.card Ω' : ℝ)) := by
        rw [hcard_eq]
        exact div_le_div_of_nonneg_right hsum_le (mul_nonneg hN_pos.le hΩ'_pos.le)
    _ = (k : ℝ) / (N : ℝ) := by field_simp [hΩ'_pos.ne', hN_pos.ne']

private lemma prob_signedElem_pair_eq_le {N d : ℕ} [NeZero N] (m : ℕ) (hm : 2 * m + 1 ≤ N)
    {u v : Bool × (Fin m ⊕ Fin d × Fin (2 * m + 1))} (huv : u ≠ v) :
    (PMF.uniformFintype (Fin (d + m) → ZMod N)).toMeasure.real
        {ω | signedElem m ω u = signedElem m ω v} ≤
      2 / (N : ℝ) := by
  rcases u with ⟨b₁, idx₁⟩
  rcases v with ⟨b₂, idx₂⟩
  let p := signedCoord m idx₁
  let q := signedCoord m idx₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  by_cases hpq : p = q
  · by_cases hb : b₁ = b₂
    · subst hb
      have hidx_ne : idx₁ ≠ idx₂ := fun h ↦ huv (by simp [h])
      have hsub : {ω : Fin (d + m) → ZMod N |
          signedElem m ω (b₁, idx₁) = signedElem m ω (b₁, idx₂)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro heq
        rw [signedElem_eq_coord_offset, signedElem_eq_coord_offset] at heq
        have hunit : IsUnit (if b₁ then (-1 : ZMod N) else 1) := by
          cases b₁ <;> simp
        have hcancel := hunit.mul_left_cancel heq
        have hcoord_eq : ω p = ω q := by rw [hpq]
        change ω p + signedOffset m idx₁ = ω q + signedOffset m idx₂ at hcancel
        rw [hcoord_eq] at hcancel
        have hoff : signedOffset m idx₁ = signedOffset m idx₂ := add_left_cancel hcancel
        rcases idx₁ with j₁ | ⟨i₁, k₁⟩ <;> rcases idx₂ with j₂ | ⟨i₂, k₂⟩
        · have hj : j₁ = j₂ := Fin.ext (by
            have h1 := congrArg Fin.val hpq; simp [p, q, signedCoord] at h1; omega)
          exact hidx_ne (congrArg Sum.inl hj)
        · have h1 := congrArg Fin.val hpq; simp [p, q, signedCoord] at h1; omega
        · have h1 := congrArg Fin.val hpq; simp [p, q, signedCoord] at h1; omega
        · have hi : i₁ = i₂ := Fin.ext (by
            have h1 := congrArg Fin.val hpq; simp [p, q, signedCoord] at h1; omega)
          subst hi
          have hk_ne : k₁ ≠ k₂ := fun h ↦ hidx_ne (by simp [h])
          simp only [signedOffset] at hoff
          have hsub0 : ((((k₁ : ℕ) : ℤ) - ((k₂ : ℕ) : ℤ) : ℤ) : ZMod N) = 0 := by
            rw [Int.cast_sub]; linear_combination hoff
          have hdvd : (N : ℤ) ∣ ((k₁ : ℕ) : ℤ) - ((k₂ : ℕ) : ℤ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
          have hk1 : (k₁ : ℤ) < 2 * m + 1 := by exact_mod_cast k₁.isLt
          have hk2 : (k₂ : ℤ) < 2 * m + 1 := by exact_mod_cast k₂.isLt
          have hnat_dvd : N ∣ (((k₁ : ℕ) : ℤ) - ((k₂ : ℕ) : ℤ)).natAbs :=
            Int.natCast_dvd.mp hdvd
          have hnat_lt : (((k₁ : ℕ) : ℤ) - ((k₂ : ℕ) : ℤ)).natAbs < N := by omega
          have hz : (((k₁ : ℕ) : ℤ) - ((k₂ : ℕ) : ℤ)).natAbs = 0 :=
            Nat.eq_zero_of_dvd_of_lt hnat_dvd hnat_lt
          exact hk_ne (Fin.ext (by omega))
      rw [hsub, measureReal_empty]
      positivity
    · refine (prob_uniformFintype_split_card_le p 2 _ fun ω' ↦ ?_).trans_eq (by norm_num)
      let e := Equiv.piSplitAt p (fun _ : Fin (d + m) ↦ ZMod N)
      let c : ZMod N := -(signedOffset m idx₁ + signedOffset m idx₂)
      refine (Finset.card_le_card ?_).trans (card_filter_two_mul_eq_le N c)
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ x, ?_⟩
      have heq := hx.2
      rw [signedElem_eq_coord_offset, signedElem_eq_coord_offset] at heq
      change (if b₁ then (-1 : ZMod N) else 1) * (e.symm (x, ω') p + signedOffset m idx₁) =
        (if b₂ then (-1 : ZMod N) else 1) * (e.symm (x, ω') q + signedOffset m idx₂) at heq
      have hp_val : e.symm (x, ω') p = x := by simp [e]
      have hq_val : e.symm (x, ω') q = x := by rw [← hpq]; exact hp_val
      rw [hp_val, hq_val] at heq
      cases b₁ <;> cases b₂
      · exact absurd rfl hb
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at heq
        dsimp only [c]; linear_combination heq
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at heq
        dsimp only [c]; linear_combination -heq
      · exact absurd rfl hb
  · refine (prob_uniformFintype_split_card_le p 1 _ fun ω' ↦ ?_).trans
        (div_le_div_of_nonneg_right (by norm_num) hN_pos.le)
    let e := Equiv.piSplitAt p (fun _ : Fin (d + m) ↦ ZMod N)
    let target : ZMod N :=
      (if b₁ then (-1 : ZMod N) else 1) * (if b₂ then (-1 : ZMod N) else 1) *
        (ω' ⟨q, Ne.symm hpq⟩ + signedOffset m idx₂) - signedOffset m idx₁
    refine (Finset.card_le_card (t := {target}) ?_).trans (by rw [Finset.card_singleton])
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_singleton]
    have heq := hx.2
    rw [signedElem_eq_coord_offset, signedElem_eq_coord_offset] at heq
    change (if b₁ then (-1 : ZMod N) else 1) * (e.symm (x, ω') p + signedOffset m idx₁) =
      (if b₂ then (-1 : ZMod N) else 1) * (e.symm (x, ω') q + signedOffset m idx₂) at heq
    have hp_val : e.symm (x, ω') p = x := by simp [e]
    have hq_val : e.symm (x, ω') q = ω' ⟨q, Ne.symm hpq⟩ := by
      simp [e, Equiv.piSplitAt_symm_apply, Ne.symm hpq]
    rw [hp_val, hq_val] at heq
    have hsq : (if b₁ then (-1 : ZMod N) else 1) * (if b₁ then (-1 : ZMod N) else 1) = 1 := by
      cases b₁ <;> norm_num
    have hmul := congrArg (fun z ↦ (if b₁ then (-1 : ZMod N) else 1) * z) heq
    rw [← mul_assoc, hsq, one_mul, ← mul_assoc] at hmul
    linear_combination hmul

/-- Union bound on the probability that `signedElem m ω` fails to be injective. -/
theorem prob_not_injective_signedElem_le {N d : ℕ} [NeZero N] (m : ℕ) (hm : 2 * m + 1 ≤ N) :
    (PMF.uniformFintype (Fin (d + m) → ZMod N)).toMeasure.real
        {ω | ¬ Function.Injective (signedElem m ω)} ≤
      (2 * (m + d * (2 * m + 1)) : ℝ) ^ 2 * (2 / (N : ℝ)) := by
  let Ω := Fin (d + m) → ZMod N
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  let J := Bool × (Fin m ⊕ Fin d × Fin (2 * m + 1))
  let pairs : Finset (J × J) := Finset.univ.filter fun uv ↦ uv.1 ≠ uv.2
  have hcover : {ω : Ω | ¬ Function.Injective (signedElem m ω)} ⊆
      ⋃ uv ∈ pairs, {ω : Ω | signedElem m ω uv.1 = signedElem m ω uv.2} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Function.Injective] at hω
    push Not at hω
    rcases hω with ⟨u, v, heq, huv⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩) heq
  have hbi : P.real (⋃ uv ∈ pairs, {ω : Ω | signedElem m ω uv.1 = signedElem m ω uv.2}) ≤
      ∑ uv ∈ pairs, P.real {ω : Ω | signedElem m ω uv.1 = signedElem m ω uv.2} := by
    have hm_le := measure_biUnion_finset_le (μ := P) pairs
      (fun uv ↦ {ω : Ω | signedElem m ω uv.1 = signedElem m ω uv.2})
    rw [Measure.real_def]
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      hm_le).trans_eq ?_
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    rfl
  have hcard_J : Fintype.card J = 2 * (m + d * (2 * m + 1)) := by
    simp [J, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  have hcard_pairs : (pairs.card : ℝ) ≤ (2 * (m + d * (2 * m + 1)) : ℝ) ^ 2 := by
    have h1 : pairs.card ≤ Fintype.card (J × J) := Finset.card_le_univ pairs
    have h2 : Fintype.card (J × J) = (2 * (m + d * (2 * m + 1))) ^ 2 := by
      rw [Fintype.card_prod, hcard_J, sq]
    exact_mod_cast h1.trans_eq h2
  calc P.real {ω : Ω | ¬ Function.Injective (signedElem m ω)}
      ≤ P.real (⋃ uv ∈ pairs, {ω : Ω | signedElem m ω uv.1 = signedElem m ω uv.2}) :=
        measureReal_mono hcover (measure_ne_top P _)
    _ ≤ ∑ uv ∈ pairs, P.real {ω : Ω | signedElem m ω uv.1 = signedElem m ω uv.2} := hbi
    _ ≤ ∑ _uv ∈ pairs, 2 / (N : ℝ) := Finset.sum_le_sum fun uv huv ↦
        prob_signedElem_pair_eq_le m hm (Finset.mem_filter.mp huv).2
    _ = (pairs.card : ℝ) * (2 / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (m + d * (2 * m + 1)) : ℝ) ^ 2 * (2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_pairs (by positivity)

/-- Existence of a tuple `ω : Fin (d + m) → ZMod N` with injective `signedElem m ω` and small
spectral radii for both `randomSymmMeasure Y` and `randomSymmMeasure Z`. -/
theorem exists_good_signedElem_tuple {N d : ℕ} [NeZero N] (m : ℕ) (hd : 0 < d)
    (hm : 2 * m + 1 ≤ N)
    (hprob : (2 * (m + d * (2 * m + 1)) : ℝ) ^ 2 * (2 / (N : ℝ)) +
      (if 0 < m then 2 else 1) * (N : ℝ)⁻¹ < 1) :
    ∃ ω : Fin (d + m) → ZMod N,
      Function.Injective (signedElem m ω) ∧
      spectralRadiusZMod (randomSymmMeasure fun i ↦ ω (Fin.castAdd m i)) <
        2 * Real.sqrt (Real.log N / d) ∧
      (0 < m → spectralRadiusZMod (randomSymmMeasure fun j ↦ ω (Fin.natAdd d j)) <
        2 * Real.sqrt (Real.log N / m)) := by
  let Ω := Fin (d + m) → ZMod N
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  let B₁ : Set Ω := {ω | ¬ Function.Injective (signedElem m ω)}
  let B₂ : Set Ω := {ω | 2 * Real.sqrt (Real.log N / d) ≤
    spectralRadiusZMod (randomSymmMeasure fun i ↦ ω (Fin.castAdd m i))}
  let B₃ : Set Ω := if 0 < m then
    {ω | 2 * Real.sqrt (Real.log N / m) ≤
      spectralRadiusZMod (randomSymmMeasure fun j ↦ ω (Fin.natAdd d j))}
    else ∅
  have hB₁ : P.real B₁ ≤ (2 * (m + d * (2 * m + 1)) : ℝ) ^ 2 * (2 / (N : ℝ)) :=
    prob_not_injective_signedElem_le m hm
  have hB₂ : P.real B₂ ≤ (N : ℝ)⁻¹ := by
    have heq := prob_uniformFintype_pi_sum (N := N) (@finSumFinEquiv d m)
      {Y : Fin d → ZMod N |
        2 * Real.sqrt (Real.log N / d) ≤ spectralRadiusZMod (randomSymmMeasure Y)}
    change P.real B₂ = _ at heq
    rw [heq]
    exact prob_spectralRadiusZMod_randomSymmMeasure_ge_le hd
  have hB₃ : P.real B₃ ≤ (if 0 < m then 1 else 0) * (N : ℝ)⁻¹ := by
    by_cases hm0 : 0 < m
    · simp only [B₃, hm0, ↓reduceIte]
      have heq := prob_uniformFintype_pi_sum (N := N)
        ((Equiv.sumComm (Fin m) (Fin d)).trans (@finSumFinEquiv d m))
        {Z : Fin m → ZMod N |
          2 * Real.sqrt (Real.log N / m) ≤ spectralRadiusZMod (randomSymmMeasure Z)}
      change P.real {ω | 2 * Real.sqrt (Real.log N / m) ≤
        spectralRadiusZMod (randomSymmMeasure fun j ↦ ω (Fin.natAdd d j))} = _ at heq
      rw [heq, one_mul]
      exact prob_spectralRadiusZMod_randomSymmMeasure_ge_le hm0
    · simp [B₃, hm0]
  have htot : P.real (B₁ ∪ (B₂ ∪ B₃)) < 1 := by
    have hu1 : P.real (B₁ ∪ (B₂ ∪ B₃)) ≤ P.real B₁ + P.real (B₂ ∪ B₃) :=
      measureReal_union_le _ _
    have hu2 : P.real (B₂ ∪ B₃) ≤ P.real B₂ + P.real B₃ :=
      measureReal_union_le _ _
    have hsum : (N : ℝ)⁻¹ + (if 0 < m then (1 : ℝ) else 0) * (N : ℝ)⁻¹ =
        (if 0 < m then (2 : ℝ) else 1) * (N : ℝ)⁻¹ := by
      split_ifs <;> ring
    linarith
  have hne : (B₁ ∪ (B₂ ∪ B₃))ᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    rw [h, probReal_univ] at htot
    linarith
  obtain ⟨ω, hω⟩ := hne
  rw [Set.mem_compl_iff, Set.mem_union, Set.mem_union, not_or, not_or] at hω
  refine ⟨ω, ?_, ?_, fun hm0 ↦ ?_⟩
  · by_contra hni; exact hω.1 hni
  · exact lt_of_not_ge hω.2.1
  · have hm3 := hω.2.2
    simp only [B₃, hm0, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hm3
    exact hm3

end ProbabilisticConstruction

/-! ### 4. Asymptotic, Poisson lower-tail, and convolution support helpers -/

section Helpers

lemma tendsto_natCast_add_one_atTop :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private lemma tendsto_log_nat_add_one_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_add_one_atTop

lemma tendsto_rpow_div_log_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ c / Real.log (n + 1 : ℝ)) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ c) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero
  have hgt : Tendsto (fun x : ℝ ↦ Real.log x / x ^ c) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact Set.mem_Ioi.mpr (div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) c))
  have hinv := Tendsto.inv_tendsto_nhdsGT_zero hgt
  have hcomp : Tendsto (fun x : ℝ ↦ x ^ c / Real.log x) atTop atTop := by
    refine hinv.congr' ?_
    filter_upwards with x
    simp [inv_div]
  exact hcomp.comp tendsto_natCast_add_one_atTop

lemma tendsto_pow_log_mul_rpow_atTop (k : ℕ) {c : ℝ} (hc : c < 0) :
    Tendsto (fun n : ℕ ↦ (Real.log (n + 1 : ℝ)) ^ k * (n + 1 : ℝ) ^ c) atTop (𝓝 0) := by
  by_cases hk : k = 0
  · subst hk
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hc)).comp tendsto_natCast_add_one_atTop
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hr : 0 < (-c) / (k : ℝ) := div_pos (neg_pos.mpr hc) hk_pos
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((-c) / (k : ℝ))) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
    have hpow : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ ((-c) / (k : ℝ))) ^ k) atTop (𝓝 0) := by
      simpa [zero_pow hk] using h0.pow k
    have hcomp : Tendsto (fun x : ℝ ↦ Real.log x ^ k * x ^ c) atTop (𝓝 0) := by
      refine hpow.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ ((-c) / (k : ℝ))) k,
        ← Real.rpow_mul hx.le, div_mul_cancel₀ _ hk_pos.ne', Real.rpow_neg hx.le, div_inv_eq_mul]
    exact hcomp.comp tendsto_natCast_add_one_atTop

lemma tendsto_natFloor_div_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n ↦ (Nat.floor (f n) : ℝ) / f n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n ↦ 1 - 1 / f n) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n ↦ 1 - 1 / f n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hf)
    rwa [sub_zero] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hf.eventually_gt_atTop 0] with n hn
    have hlt := Nat.lt_floor_add_one (f n)
    rw [le_div_iff₀ hn]
    linarith [one_div_mul_cancel hn.ne']
  · filter_upwards [hf.eventually_gt_atTop 0] with n hn
    exact (div_le_one hn).mpr (Nat.floor_le hn.le)

lemma poisson_lower_tail_le_half_pow {t : ℝ} (r : ℕ) (h4r : 4 * (r : ℝ) ≤ t) :
    ∑ k ∈ Finset.range (r + 1), Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) ≤
      (1 / 2 : ℝ) ^ r := by
  have ht : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hsum_exp : ∑ k ∈ Finset.range (r + 1), (t / 2) ^ k / (k.factorial : ℝ) ≤
      Real.exp (t / 2) :=
    Real.sum_le_exp_of_nonneg (by linarith) (r + 1)
  have hterm (k : ℕ) (hk : k ∈ Finset.range (r + 1)) :
      t ^ k / (k.factorial : ℝ) ≤ 2 ^ r * ((t / 2) ^ k / (k.factorial : ℝ)) := by
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_le : (2 : ℝ) ^ k ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hk_le
    have hfac : 0 ≤ (t / 2) ^ k / (k.factorial : ℝ) := by positivity
    calc t ^ k / (k.factorial : ℝ)
        = 2 ^ k * ((t / 2) ^ k / (k.factorial : ℝ)) := by
          rw [div_pow]; field_simp
      _ ≤ 2 ^ r * ((t / 2) ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le hfac
  have hmain : ∑ k ∈ Finset.range (r + 1), Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) ≤
      (2 / Real.exp 2) ^ r := by
    calc ∑ k ∈ Finset.range (r + 1), Real.exp (-t) * (t ^ k / (k.factorial : ℝ))
        = Real.exp (-t) * ∑ k ∈ Finset.range (r + 1), t ^ k / (k.factorial : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (-t) * ∑ k ∈ Finset.range (r + 1),
            2 ^ r * ((t / 2) ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Real.exp_pos _).le
      _ = Real.exp (-t) * (2 ^ r * ∑ k ∈ Finset.range (r + 1),
            (t / 2) ^ k / (k.factorial : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (-t) * (2 ^ r * Real.exp (t / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_exp (by positivity)) (Real.exp_pos _).le
      _ = 2 ^ r * Real.exp (-t / 2) := by
          rw [show Real.exp (-t) * (2 ^ r * Real.exp (t / 2)) =
            2 ^ r * (Real.exp (-t) * Real.exp (t / 2)) by ring, ← Real.exp_add]
          congr 2; ring
      _ ≤ 2 ^ r * Real.exp (-(2 * (r : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = (2 / Real.exp 2) ^ r := by
          rw [show -(2 * (r : ℝ)) = (r : ℕ) * (-2 : ℝ) by ring, Real.exp_nat_mul,
            Real.exp_neg, div_pow, div_eq_mul_inv, inv_pow]
  refine hmain.trans (pow_le_pow_left₀ (by positivity) ?_ r)
  have hexp1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  rw [div_le_iff₀ (Real.exp_pos 2)]
  linarith

lemma abelianFourier_abelianConv {G : Type*} [AddCommGroup G] [Fintype G]
    (α β : G → ℝ) (χ : Multiplicative G →* ℂˣ) :
    abelianFourier (abelianConv α β) χ = abelianFourier α χ * abelianFourier β χ := by
  rw [abelianFourier_def, abelianFourier_def, abelianFourier_def, Finset.sum_mul]
  simp_rw [abelianConv_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
  have hχ : (χ (Multiplicative.ofAdd x) : ℂ) =
      (χ (Multiplicative.ofAdd y) : ℂ) * (χ (Multiplicative.ofAdd (x - y)) : ℂ) := by
    rw [← Units.val_mul, ← map_mul, ← ofAdd_add, add_sub_cancel]
  rw [hχ]
  simp only [Equiv.subRight_apply]
  ring

lemma tvDistVec_abelianConv_le_right {G : Type*} [AddCommGroup G] [Fintype G]
    {α β : G → ℝ} (hα : IsProbDist α) :
    tvDistVec (abelianConv α β) (TauCeti.uniformProb G) ≤
      tvDistVec β (TauCeti.uniformProb G) := by
  rw [tvDistVec_apply, tvDistVec_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ x : G, |abelianConv α β x - TauCeti.uniformProb G x|
      ≤ ∑ x : G, ∑ y : G, α y * |β (x - y) - TauCeti.uniformProb G (x - y)| := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hdiff : abelianConv α β x - TauCeti.uniformProb G x =
            ∑ y : G, α y * (β (x - y) - TauCeti.uniformProb G (x - y)) := by
          rw [abelianConv_apply]
          simp_rw [mul_sub, Finset.sum_sub_distrib, TauCeti.uniformProb_apply,
            ← Finset.sum_mul, hα.sum_eq_one, one_mul]
        rw [hdiff]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hα.nonneg y)]
    _ = ∑ y : G, α y * ∑ x : G, |β x - TauCeti.uniformProb G x| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
    _ = ∑ x : G, |β x - TauCeti.uniformProb G x| := by
        rw [← Finset.sum_mul, hα.sum_eq_one, one_mul]

lemma abelianWalkLaw_convex_comb {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (α β : G → ℝ) (θ t : ℝ) :
    abelianWalkLaw (fun x ↦ (1 - θ) * α x + θ * β x) t =
      abelianConv (abelianWalkLaw α ((1 - θ) * t)) (abelianWalkLaw β (θ * t)) := by
  apply eq_of_abelianFourier_eq
  intro χ
  have hft_comb : abelianFourier (fun x ↦ (1 - θ) * α x + θ * β x) χ =
      (1 - θ) * abelianFourier α χ + θ * abelianFourier β χ := by
    simp only [abelianFourier_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hft_conv := abelianFourier_abelianConv
    (abelianWalkLaw α ((1 - θ) * t)) (abelianWalkLaw β (θ * t)) χ
  have h1 : abelianFourier (abelianWalkLaw α ((1 - θ) * t)) χ =
      Complex.exp (((1 - θ) * t : ℝ) * (abelianFourier α χ - 1)) := by
    rw [abelianFourier_def, fourier_abelianWalkLaw]
  have h2 : abelianFourier (abelianWalkLaw β (θ * t)) χ =
      Complex.exp ((θ * t : ℝ) * (abelianFourier β χ - 1)) := by
    rw [abelianFourier_def, fourier_abelianWalkLaw]
  rw [fourier_abelianWalkLaw, ← abelianFourier_def, hft_conv, h1, h2, ← Complex.exp_add, hft_comb]
  congr 1
  push_cast
  ring

lemma abelianConvPow_abelianConv {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (α β : G → ℝ) (k : ℕ) :
    abelianConvPow (abelianConv α β) k =
      abelianConv (abelianConvPow α k) (abelianConvPow β k) := by
  induction k with
  | zero =>
    ext x
    rw [abelianConvPow_zero, abelianConv_apply]
    simp only [abelianConvPow_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro y _ hy0
      simp [Pi.single_eq_of_ne hy0]
    · intro hmem
      exact absurd (Finset.mem_univ 0) hmem
  | succ k ih =>
    rw [abelianConvPow_succ, abelianConvPow_succ, abelianConvPow_succ, ih]
    rw [abelianConv_assoc, ← abelianConv_assoc β (abelianConvPow α k) _,
      abelianConv_comm β (abelianConvPow α k), abelianConv_assoc, ← abelianConv_assoc]

lemma abelianConvPow_support_card_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {μ : G → ℝ} (hμ_nn : ∀ y : G, 0 ≤ μ y) (S : Finset G) (h0 : (0 : G) ∈ S)
    (hsupp : abelianWalkSupport μ ⊆ S) (r : ℕ) :
    ∃ B : Finset G, B.card ≤ (S.card + r - 1).choose r ∧
      ∀ k ≤ r, ∀ x : G, abelianConvPow μ k x ≠ 0 → x ∈ B := by
  classical
  let B : Finset G :=
    (Finset.univ : Finset (Sym S r)).image fun m ↦ (m.val.map Subtype.val).sum
  refine ⟨B, ?_, ?_⟩
  · have h1 : B.card ≤ Fintype.card (Sym S r) := Finset.card_image_le.trans (by simp)
    have h2 : Fintype.card (Sym S r) = (S.card + r - 1).choose r := by
      rw [Sym.card_sym_eq_choose, Fintype.card_coe]
    exact h1.trans_eq h2
  have hlist : ∀ k : ℕ, ∀ x : G, abelianConvPow μ k x ≠ 0 →
      ∃ l : List S, l.length = k ∧ (l.map Subtype.val).sum = x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [abelianConvPow_zero] at hx
      have hx0 : x = 0 := by
        by_contra hne
        exact hx (Pi.single_eq_of_ne hne 1)
      exact ⟨[], rfl, by simp [hx0]⟩
    | succ k ih =>
      intro x hx
      rw [abelianConvPow_succ, abelianConv_apply] at hx
      have hex : ∃ y : G, μ y * abelianConvPow μ k (x - y) ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hx (Finset.sum_eq_zero fun y _ ↦ hno y)
      obtain ⟨y, hy⟩ := hex
      have hy_supp : y ∈ S := by
        apply hsupp
        rw [mem_abelianWalkSupport_iff]
        exact lt_of_le_of_ne (hμ_nn y) (fun h0y ↦ hy (by simp [← h0y]))
      obtain ⟨l, hl_len, hl_sum⟩ := ih (x - y) (right_ne_zero_of_mul hy)
      refine ⟨⟨y, hy_supp⟩ :: l, by simp [hl_len], ?_⟩
      rw [List.map_cons, List.sum_cons, hl_sum, add_sub_cancel]
  intro k hk x hx
  obtain ⟨l, hl_len, hl_sum⟩ := hlist k x hx
  let l' : List S := l ++ List.replicate (r - k) ⟨0, h0⟩
  have hl'_len : l'.length = r := by simp [l', hl_len, Nat.add_sub_of_le hk]
  let m : Sym S r := ⟨↑l', hl'_len⟩
  refine Finset.mem_image.mpr ⟨m, Finset.mem_univ m, ?_⟩
  change (Multiset.map Subtype.val (l' : Multiset S)).sum = x
  simp only [l', Multiset.map_coe, Multiset.sum_coe, List.map_append, List.sum_append,
    List.map_replicate, List.sum_replicate, nsmul_zero, add_zero, hl_sum]

lemma choose_add_le_exp_bound (r M : ℕ) (hr : 0 < r) (hM : 0 < M) :
    ((r + M).choose r : ℝ) ≤ Real.exp (r + r * Real.log (1 + (M : ℝ) / r)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let p : ℝ := (r : ℝ) / M
  have hp_pos : 0 < p := div_pos hr_pos hM_pos
  have hbinom : ((r + M).choose r : ℝ) * p ^ r ≤ (1 + p) ^ (r + M) := by
    have hsum : ((r + M).choose r : ℝ) * p ^ r ≤
        ∑ k ∈ Finset.range (r + M + 1), ((r + M).choose k : ℝ) * p ^ k :=
      Finset.single_le_sum (f := fun k ↦ ((r + M).choose k : ℝ) * p ^ k)
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
    refine hsum.trans_eq ?_
    rw [add_comm 1 p, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have hdiv : ((r + M).choose r : ℝ) ≤ ((1 + p) / p) ^ r * (1 + p) ^ M := by
    have hpow_pos : 0 < p ^ r := pow_pos hp_pos r
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpow_pos, ← pow_add]
    exact hbinom
  have h1 : (1 + p) / p = 1 + (M : ℝ) / r := by
    dsimp only [p]
    field_simp [hr_pos.ne', hM_pos.ne']
    ring
  have h2 : ((1 + p) / p) ^ r = Real.exp (r * Real.log (1 + (M : ℝ) / r)) := by
    rw [h1, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
  have h3 : (1 + p) ^ M ≤ Real.exp r := by
    have hle : 1 + p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
    refine (pow_le_pow_left₀ (by positivity) hle M).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [p]
    field_simp [hM_pos.ne']
  calc ((r + M).choose r : ℝ)
      ≤ ((1 + p) / p) ^ r * (1 + p) ^ M := hdiv
    _ ≤ Real.exp (r * Real.log (1 + (M : ℝ) / r)) * Real.exp r := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = Real.exp (r + r * Real.log (1 + (M : ℝ) / r)) := by
        rw [← Real.exp_add]
        ring_nf

end Helpers

/-! ### 5. Proposition 4 (`\label{pr:poly}`): polynomially sparse walks without cutoff -/

section PolySharpness

/-- Uniform probability distribution on the symmetric discrete interval `[-m, m]` in `ZMod N`. -/
def symmIntervalDist (N m : ℕ) (x : ZMod N) : ℝ :=
  if ∃ k : Fin (2 * m + 1), (((k : ℕ) : ℤ) - m : ZMod N) = x then (2 * m + 1 : ℝ)⁻¹ else 0

lemma symmIntervalDist_def (N m : ℕ) :
    symmIntervalDist N m = fun x : ZMod N ↦
      if ∃ k : Fin (2 * m + 1), (((k : ℕ) : ℤ) - m : ZMod N) = x then (2 * m + 1 : ℝ)⁻¹ else 0 :=
  rfl

@[simp, grind =]
lemma symmIntervalDist_apply (N m : ℕ) (x : ZMod N) :
    symmIntervalDist N m x =
      if ∃ k : Fin (2 * m + 1), (((k : ℕ) : ℤ) - m : ZMod N) = x then (2 * m + 1 : ℝ)⁻¹ else 0 :=
  rfl

private lemma symmIntervalMap_inj {N : ℕ} (m : ℕ) (hm : 2 * m + 1 ≤ N) :
    Function.Injective (fun k : Fin (2 * m + 1) ↦ (((k : ℕ) : ℤ) - m : ZMod N)) := by
  intro k₁ k₂ h
  have hsub0 : ((((k₁ : ℕ) : ℤ) - ((k₂ : ℕ) : ℤ) : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sub]; linear_combination h
  have hdvd : (N : ℤ) ∣ ((k₁ : ℕ) : ℤ) - ((k₂ : ℕ) : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
  have hk1 : (k₁ : ℤ) < 2 * m + 1 := by exact_mod_cast k₁.isLt
  have hk2 : (k₂ : ℤ) < 2 * m + 1 := by exact_mod_cast k₂.isLt
  have hnat_dvd : N ∣ (((k₁ : ℕ) : ℤ) - ((k₂ : ℕ) : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
  have hnat_lt : (((k₁ : ℕ) : ℤ) - ((k₂ : ℕ) : ℤ)).natAbs < N := by omega
  have hz : (((k₁ : ℕ) : ℤ) - ((k₂ : ℕ) : ℤ)).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt hnat_dvd hnat_lt
  exact Fin.ext (by omega)

lemma isProbDist_symmIntervalDist {N : ℕ} [NeZero N] (m : ℕ) (hm : 2 * m + 1 ≤ N) :
    IsProbDist (symmIntervalDist N m) := by
  classical
  let f : Fin (2 * m + 1) → ZMod N := fun k ↦ (((k : ℕ) : ℤ) - m : ZMod N)
  let I : Finset (ZMod N) := Finset.univ.image f
  have hcard : I.card = 2 * m + 1 :=
    (Finset.card_image_of_injective _ (symmIntervalMap_inj m hm)).trans (Finset.card_fin _)
  have heq : symmIntervalDist N m = cayleyWalkDist I := by
    ext x
    rw [cayleyWalkDist_apply, hcard]
    simp [symmIntervalDist_apply, I, f]
  rw [heq]
  exact isProbDist_cayleyWalkDist (Finset.image_nonempty.mpr ⟨0, Finset.mem_univ _⟩)

lemma symmIntervalDist_neg (N m : ℕ) (x : ZMod N) :
    symmIntervalDist N m (-x) = symmIntervalDist N m x := by
  classical
  have hiff : (∃ k : Fin (2 * m + 1), (((k : ℕ) : ℤ) - m : ZMod N) = -x) ↔
      (∃ k : Fin (2 * m + 1), (((k : ℕ) : ℤ) - m : ZMod N) = x) := by
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨⟨2 * m - k.1, by omega⟩, ?_⟩
    · have hnat : ((2 * m - k.1 : ℕ) : ℤ) = 2 * (m : ℤ) - (k.1 : ℤ) := by omega
      dsimp only
      rw [hnat, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      linear_combination -hk
    · have hnat : ((2 * m - k.1 : ℕ) : ℤ) = 2 * (m : ℤ) - (k.1 : ℤ) := by omega
      dsimp only
      rw [hnat, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      linear_combination -hk
  simp only [symmIntervalDist_apply, hiff]

lemma abelianConv_randomSymmMeasure {N d : ℕ} [NeZero N] (Y : Fin d → ZMod N) (f : ZMod N → ℝ)
    (x : ZMod N) :
    abelianConv (randomSymmMeasure Y) f x =
      (1 / (2 * d : ℝ)) * ∑ i : Fin d, (f (x - Y i) + f (x + Y i)) := by
  rw [abelianConv_apply]
  simp_rw [randomSymmMeasure_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (i : Fin d) :
      ∑ y : ZMod N, 1 / (d : ℝ) * ((if y = Y i then (1 / 2 : ℝ) else 0) +
        (if y = -Y i then (1 / 2 : ℝ) else 0)) * f (x - y) =
      (1 / (2 * d : ℝ)) * (f (x - Y i) + f (x + Y i)) := by
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ y : ZMod N, (1 / (d : ℝ) * (if y = Y i then (1 / 2 : ℝ) else 0)) * f (x - y) =
        (1 / (2 * d : ℝ)) * f (x - Y i) := by
      rw [Finset.sum_eq_single (Y i)]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ y : ZMod N, (1 / (d : ℝ) * (if y = -Y i then (1 / 2 : ℝ) else 0)) * f (x - y) =
        (1 / (2 * d : ℝ)) * f (x + Y i) := by
      rw [Finset.sum_eq_single (-Y i)]
      · simp [sub_neg_eq_add]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, ← mul_add]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

theorem cayleyWalkDist_signedElem_eq {N d m : ℕ} [NeZero N] (hd : 0 < d)
    {ω : Fin (d + m) → ZMod N} (hω : Function.Injective (signedElem m ω)) (x : ZMod N) :
    cayleyWalkDist (Finset.univ.image (signedElem m ω)) x =
      (1 - (2 * m : ℝ) / (2 * (m + d * (2 * m + 1)) : ℝ)) *
        abelianConv (symmIntervalDist N m)
          (randomSymmMeasure fun i ↦ ω (Fin.castAdd m i)) x +
      ((2 * m : ℝ) / (2 * (m + d * (2 * m + 1)) : ℝ)) *
        randomSymmMeasure (fun j ↦ ω (Fin.natAdd d j)) x := by
  classical
  let S := Finset.univ.image (signedElem m ω)
  let Y := fun i ↦ ω (Fin.castAdd m i)
  let Z := fun j ↦ ω (Fin.natAdd d j)
  let θ : ℝ := (2 * m : ℝ) / (2 * (m + d * (2 * m + 1)) : ℝ)
  have hS_card : S.card = 2 * (m + d * (2 * m + 1)) := by
    rw [Finset.card_image_of_injective _ hω, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin]
  have h1θ : 1 - θ = (2 * d * (2 * m + 1) : ℝ) / (2 * (m + d * (2 * m + 1)) : ℝ) := by
    dsimp only [θ]
    have hden : (2 * (m + d * (2 * m + 1)) : ℝ) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hconv : abelianConv (symmIntervalDist N m) (randomSymmMeasure Y) x =
      (1 / (2 * d : ℝ)) * ∑ i : Fin d,
        (symmIntervalDist N m (x - Y i) + symmIntervalDist N m (-(x + Y i))) := by
    rw [abelianConv_comm, abelianConv_randomSymmMeasure]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [symmIntervalDist_neg]
  have hmem_false (i : Fin d) :
      (∃ k : Fin (2 * m + 1), (((k : ℕ) : ℤ) - m : ZMod N) = x - Y i) ↔
        ∃ k : Fin (2 * m + 1), signedElem m ω (false, Sum.inr (i, k)) = x :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simp only [signedElem, Y] at hk ⊢; linear_combination hk⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, by simp only [signedElem, Y] at hk ⊢; linear_combination hk⟩⟩
  have hmem_true (i : Fin d) :
      (∃ k : Fin (2 * m + 1), (((k : ℕ) : ℤ) - m : ZMod N) = -(x + Y i)) ↔
        ∃ k : Fin (2 * m + 1), signedElem m ω (true, Sum.inr (i, k)) = x :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simp only [signedElem, Y] at hk ⊢; linear_combination -hk⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, by simp only [signedElem, Y] at hk ⊢; linear_combination -hk⟩⟩
  have hconv_zero (hno : ∀ b i k, signedElem m ω (b, Sum.inr (i, k)) ≠ x) :
      ∑ i' : Fin d, (symmIntervalDist N m (x - Y i') + symmIntervalDist N m (-(x + Y i'))) = 0 :=
    Finset.sum_eq_zero fun i' _ ↦ by
      simp only [symmIntervalDist_apply, (hmem_false i').not.mpr fun ⟨k, hk⟩ ↦ hno false i' k hk,
        (hmem_true i').not.mpr fun ⟨k, hk⟩ ↦ hno true i' k hk, ↓reduceIte, add_zero]
  have hσ_zero (hno : ∀ b j, signedElem m ω (b, Sum.inl j) ≠ x) : randomSymmMeasure Z x = 0 := by
    rw [randomSymmMeasure_apply, mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have h1 : x ≠ Z j' := fun h ↦ hno false j' (by simpa [signedElem, Z] using h.symm)
    have h2 : x ≠ -Z j' := fun h ↦ hno true j' (by simpa [signedElem, Z] using h.symm)
    simp [h1, h2]
  by_cases hx : x ∈ S
  · obtain ⟨⟨b, idx⟩, -, hbx⟩ := Finset.mem_image.mp hx
    have huniq : ∀ p, signedElem m ω p = x ↔ p = (b, idx) := fun p ↦
      ⟨fun hp ↦ hω (hp.trans hbx.symm), fun hp ↦ hp ▸ hbx⟩
    rw [cayleyWalkDist_apply]
    change (if x ∈ S then (S.card : ℝ)⁻¹ else 0) =
      (1 - θ) * abelianConv (symmIntervalDist N m) (randomSymmMeasure Y) x +
        θ * randomSymmMeasure Z x
    simp only [hx, ↓reduceIte, hS_card, hconv, h1θ]
    rcases idx with j | ⟨i, k⟩
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos j)
      have hc0 := hconv_zero fun b' i' k' hk' ↦ by simp [huniq] at hk'
      have hσ : randomSymmMeasure Z x = (2 * (m : ℝ))⁻¹ := by
        rw [randomSymmMeasure_apply, Finset.sum_eq_single j]
        · have hne : Z j ≠ -Z j := fun h ↦ by
            have := hω (show signedElem m ω (false, Sum.inl j) =
              signedElem m ω (true, Sum.inl j) from h); simp at this
          cases b <;>
            [simp only [show x = Z j by simpa [signedElem, Z] using hbx.symm, hne, ↓reduceIte,
               add_zero];
             simp only [show x = -Z j by simpa [signedElem, Z] using hbx.symm, hne.symm, ↓reduceIte,
               zero_add]] <;>
            field_simp [hm_pos.ne']
        · intro j' _ hj'
          have h1 : x ≠ Z j' := fun h ↦ by
            have := (huniq (false, Sum.inl j')).mp (by simpa [signedElem, Z] using h.symm)
            exact hj' (by simp_all)
          have h2 : x ≠ -Z j' := fun h ↦ by
            have := (huniq (true, Sum.inl j')).mp (by simpa [signedElem, Z] using h.symm)
            exact hj' (by simp_all)
          simp [h1, h2]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hc0, mul_zero, mul_zero, zero_add, hσ]
      dsimp only [θ]; push_cast; field_simp [hm_pos.ne']
    · have hσ0 := hσ_zero fun b' j' hj' ↦ by simp [huniq] at hj'
      have hconv_val : ∑ i' : Fin d,
          (symmIntervalDist N m (x - Y i') + symmIntervalDist N m (-(x + Y i'))) =
          (2 * m + 1 : ℝ)⁻¹ := by
        rw [Finset.sum_eq_single i]
        · cases b
          · have hf : ∃ k', signedElem m ω (false, Sum.inr (i, k')) = x := ⟨k, hbx⟩
            have ht : ¬ ∃ k', signedElem m ω (true, Sum.inr (i, k')) = x :=
              fun ⟨k', hk'⟩ ↦ by have h := (huniq (true, Sum.inr (i, k'))).mp hk'; simp at h
            simp only [symmIntervalDist_apply, (hmem_false i).mpr hf, (hmem_true i).not.mpr ht,
              ↓reduceIte, add_zero]
          · have hf : ¬ ∃ k', signedElem m ω (false, Sum.inr (i, k')) = x :=
              fun ⟨k', hk'⟩ ↦ by have h := (huniq (false, Sum.inr (i, k'))).mp hk'; simp at h
            have ht : ∃ k', signedElem m ω (true, Sum.inr (i, k')) = x := ⟨k, hbx⟩
            simp only [symmIntervalDist_apply, (hmem_false i).not.mpr hf, (hmem_true i).mpr ht,
              ↓reduceIte, zero_add]
        · intro i' _ hi'
          have hf : ¬ ∃ k', signedElem m ω (false, Sum.inr (i', k')) = x :=
            fun ⟨k', hk'⟩ ↦ hi' (by have h := (huniq (false, Sum.inr (i', k'))).mp hk'; simp_all)
          have ht : ¬ ∃ k', signedElem m ω (true, Sum.inr (i', k')) = x :=
            fun ⟨k', hk'⟩ ↦ hi' (by have h := (huniq (true, Sum.inr (i', k'))).mp hk'; simp_all)
          simp only [symmIntervalDist_apply, (hmem_false i').not.mpr hf,
            (hmem_true i').not.mpr ht, ↓reduceIte, add_zero]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hσ0, mul_zero, add_zero, hconv_val]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hm_ne : (2 * m + 1 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hd_ne, hm_ne]
  · have hno : ∀ p, signedElem m ω p ≠ x := fun p hp ↦
      hx (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
    rw [cayleyWalkDist_apply]
    change (if x ∈ S then (S.card : ℝ)⁻¹ else 0) =
      (1 - θ) * abelianConv (symmIntervalDist N m) (randomSymmMeasure Y) x +
        θ * randomSymmMeasure Z x
    simp only [hx, ↓reduceIte, hconv, hconv_zero (fun _ _ _ ↦ hno _), hσ_zero (fun _ _ ↦ hno _)]
    ring

lemma abelianWalkStdMixTime_le_of_spectralRadiusZMod_le {N : ℕ} [NeZero N] {μ : ZMod N → ℝ}
    (hμ : IsProbDist μ) {ρ : ℝ} (hρ : spectralRadiusZMod μ ≤ ρ) (r : ℕ)
    (hbound : Real.sqrt N * ρ ^ (r + 1) + (1 / 2 : ℝ) ^ r ≤ 1 / (2 * Real.exp 1)) :
    abelianWalkStdMixTime μ ≤ 4 * (r : ℝ) := by
  rw [abelianWalkStdMixTime_def]
  refine abelianWalkMixTime_le_of_le (by positivity) ?_
  rw [abelianWalkDist_eq_zmod_ctmcMaxTvDist]
  have h1 := zmod_tvDist_le_poisson_tail hμ (t := 4 * (r : ℝ)) (by positivity) r
  have h2 := poisson_lower_tail_le_half_pow (t := 4 * (r : ℝ)) r le_rfl
  have h3 : Real.sqrt N * spectralRadiusZMod μ ^ (r + 1) ≤ Real.sqrt N * ρ ^ (r + 1) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (spectralRadiusZMod_nonneg μ) hρ _) (Real.sqrt_nonneg _)
  have hsum : ∑ k ∈ Finset.range (r + 1), Real.exp (-(4 * (r : ℝ))) * (4 * (r : ℝ)) ^ k /
      (k.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ r := by
    refine h2.trans_eq' (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [mul_div_assoc']
  linarith

end PolySharpness

end Papers.arxiv_2611_23180


