module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Monotonicity Property of Non-Archimedean Heat Equation", arXiv:2606.20567,
   https://arxiv.org/abs/2606.20567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_2606_20567.VladimirovTaibleson

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Kozyrev's $p$-Adic Wavelets on Ultrametric Balls

This module formalizes Kozyrev's $p$-adic wavelets $\psi_{k, b, a}$ on a one-dimensional
ultrametric ball $\Omega = B_K(-N) = \{x \in K \mid \lvert x \rvert_K \le q^N\}$
($N \in \mathbb{Z}$) over a non-Archimedean local field $K$, together with their
$L^2(\Omega, \mu_K)$-orthonormality and their exact eigenvalues $\rho_{k, \alpha}$ under the
regional Vladimirov--Taibleson operator $\Delta_\Omega^\alpha$ from Section 3 (Equation (7)) of
Antoniouk--Kochubei (`arXiv:2606.20567v3`).

## Main declarations

* `Papers.«arxiv-2606.20567».residueAddChar`,
  `Papers.«arxiv-2606.20567».residueAddChar_ne_one`,
  `Papers.«arxiv-2606.20567».sum_residueAddChar_eq_zero`,
  `Papers.«arxiv-2606.20567».star_residueAddChar`,
  `Papers.«arxiv-2606.20567».sum_residueAddChar_mul_star`: non-trivial additive characters on
  the residue field $\kappa_K$ indexed by nonzero elements $a \in \kappa_K^\times$ via the
  field trace to $\mathbb{F}_p$.
* `Papers.«arxiv-2606.20567».uniformizer`,
  `Papers.«arxiv-2606.20567».ballCosetReps`,
  `Papers.«arxiv-2606.20567».card_ballCosetReps`,
  `Papers.«arxiv-2606.20567».pairwiseDisjoint_ballCosetReps`,
  `Papers.«arxiv-2606.20567».biUnion_ballCosetReps_eq`: canonical uniformizer $\varpi \in K^\times$
  and $q^k$ disjoint coset representatives of $B_K(-N + k)$ partitioning $\Omega = B_K(-N)$.
* `Papers.«arxiv-2606.20567».KozyrevIndex`,
  `Papers.«arxiv-2606.20567».kozyrevWavelet`,
  `Papers.«arxiv-2606.20567».isLocallyConstant_kozyrevWavelet`,
  `Papers.«arxiv-2606.20567».setIntegral_kozyrevWavelet_eq_zero`,
  `Papers.«arxiv-2606.20567».setIntegral_kozyrevWavelet_mul_star`,
  `Papers.«arxiv-2606.20567».sum_normSq_kozyrevWavelet_level`: Kozyrev wavelets $\psi_{k, b, a}$,
  local constancy, zero-mean property, $L^2(\Omega, \mu_K)$-orthonormality, and levelwise
  square-norm summation.
* `Papers.«arxiv-2606.20567».kozyrevEigenvalue`,
  `Papers.«arxiv-2606.20567».kozyrevEigenvalue_eq`,
  `Papers.«arxiv-2606.20567».kozyrevEigenvalue_pos`,
  `Papers.«arxiv-2606.20567».localVladimirovTaibleson_kozyrevWavelet`: exact eigenvalues
  $\rho_{k, \alpha} > 0$, closed-form geometric evaluation, and the eigenfunction equation
  $(\Delta_\Omega^\alpha \psi_{k, b, a})(x) = \rho_{k, \alpha} \psi_{k, b, a}(x)$ on $\Omega$.

## Source correspondence

* Section 3 (`monotone-4.tex`, Equation (7)):
  `residueAddChar`, `ballCosetReps`, `KozyrevIndex`, `kozyrevWavelet`,
  `setIntegral_kozyrevWavelet_mul_star`, `kozyrevEigenvalue`, `kozyrevEigenvalue_eq`,
  `localVladimirovTaibleson_kozyrevWavelet`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise WithZero

namespace Papers.arxiv_2606_20567

/-! ### Non-Trivial Additive Characters on the Residue Field $\kappa_K$ -/

section ResidueCharacters

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma residueCharPrime : Fact (Nat.Prime (ringChar 𝓀[K])) := by
  have : CharP 𝓀[K] (ringChar 𝓀[K]) := ringChar.charP 𝓀[K]
  have : NeZero (ringChar 𝓀[K]) := ⟨CharP.ringChar_ne_zero_of_finite 𝓀[K]⟩
  exact CharP.char_is_prime_of_pos (R := 𝓀[K]) (ringChar 𝓀[K])

private noncomputable def residueTrace (x : 𝓀[K]) : ZMod (ringChar 𝓀[K]) :=
  @Algebra.trace (ZMod (ringChar 𝓀[K])) 𝓀[K] _ _
    (@ZMod.algebra 𝓀[K] _ (ringChar 𝓀[K]) (ringChar.charP 𝓀[K])) x

private lemma residueTrace_add (x y : 𝓀[K]) :
    residueTrace K (x + y) = residueTrace K x + residueTrace K y := by
  unfold residueTrace
  exact map_add _ x y

private lemma residueTrace_surjective : Function.Surjective (residueTrace K) := by
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  have _ : Fact (Nat.Prime (ringChar 𝓀[K])) := residueCharPrime K
  let _ : CharP 𝓀[K] (ringChar 𝓀[K]) := ringChar.charP 𝓀[K]
  let _ : Algebra (ZMod (ringChar 𝓀[K])) 𝓀[K] := ZMod.algebra (R := 𝓀[K]) (ringChar 𝓀[K])
  exact @Algebra.trace_surjective (ZMod (ringChar 𝓀[K])) 𝓀[K] _ _
    (@ZMod.algebra 𝓀[K] _ (ringChar 𝓀[K]) (ringChar.charP 𝓀[K])) _ _

/-- Non-trivial additive character on the residue field $\kappa_K$ indexed by a nonzero residue
element $a \in \kappa_K^\times$, defined by
$\chi_a(r) = \exp\bigl(2\pi i\,\mathrm{Tr}_{\kappa_K / \mathbb{F}_p}(a r) / p\bigr)$. -/
noncomputable def residueAddChar (a : {a : 𝓀[K] // a ≠ 0}) : AddChar 𝓀[K] ℂ where
  toFun r :=
    have := residueCharPrime K
    ZMod.stdAddChar (residueTrace K (a.1 * r))
  map_zero_eq_one' := by
    have := residueCharPrime K
    simp [residueTrace]
  map_add_eq_mul' r₁ r₂ := by
    have := residueCharPrime K
    rw [mul_add, residueTrace_add, AddChar.map_add_eq_mul]

private lemma residueAddChar_eval (a : {a : 𝓀[K] // a ≠ 0}) (r : 𝓀[K]) :
    residueAddChar K a r =
      let _ := residueCharPrime K
      ZMod.stdAddChar (residueTrace K (a.1 * r)) := rfl

/-- For every nonzero $a \in \kappa_K^\times$, the additive character `residueAddChar K a` is
nontrivial. -/
theorem residueAddChar_ne_one (a : {a : 𝓀[K] // a ≠ 0}) : residueAddChar K a ≠ 1 := by
  have := residueCharPrime K
  obtain ⟨u, hu⟩ := residueTrace_surjective K 1
  intro h1
  have hval : residueAddChar K a (a.1⁻¹ * u) = 1 := by
    rw [h1]
    rfl
  rw [residueAddChar_eval, ← mul_assoc, mul_inv_cancel₀ a.2, one_mul, hu,
    ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := ringChar 𝓀[K]))] at hval
  exact one_ne_zero (ZMod.injective_stdAddChar hval)

/-- The sum of `residueAddChar K a` over all elements of $\kappa_K$ vanishes. -/
theorem sum_residueAddChar_eq_zero [Fintype 𝓀[K]] (a : {a : 𝓀[K] // a ≠ 0}) :
    ∑ r : 𝓀[K], residueAddChar K a r = 0 :=
  AddChar.sum_eq_zero_of_ne_one (residueAddChar_ne_one K a)

/-- Complex conjugation negates the argument of `residueAddChar K a`. -/
theorem star_residueAddChar (a : {a : 𝓀[K] // a ≠ 0}) (r : 𝓀[K]) :
    star (residueAddChar K a r) = residueAddChar K a (-r) := by
  have := residueCharPrime K
  have hmul : residueAddChar K a r * residueAddChar K a (-r) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hnorm : ‖residueAddChar K a r‖ = 1 := by
    rw [residueAddChar_eval, ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hstar : star (residueAddChar K a r) * residueAddChar K a r = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', hnorm]
    simp
  exact mul_right_cancel₀ (by intro h0; rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm)
    (hstar.trans (mul_comm (residueAddChar K a r) (residueAddChar K a (-r)) ▸ hmul.symm))

/-- Pointwise unit modulus of `residueAddChar`. -/
theorem norm_residueAddChar (a : {a : 𝓀[K] // a ≠ 0}) (r : 𝓀[K]) :
    ‖residueAddChar K a r‖ = 1 := by
  have := residueCharPrime K
  rw [residueAddChar_eval, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Discrete orthogonality of the nontrivial characters `residueAddChar K a` on $\kappa_K$. -/
theorem sum_residueAddChar_mul_star [Fintype 𝓀[K]] [DecidableEq 𝓀[K]]
    (a b : {a : 𝓀[K] // a ≠ 0}) :
    ∑ r : 𝓀[K], residueAddChar K a r * star (residueAddChar K b r) =
      if a = b then (residueCard K : ℂ) else 0 := by
  have := residueCharPrime K
  split_ifs with hab
  · subst hab
    have hterm (r : 𝓀[K]) : residueAddChar K a r * star (residueAddChar K a r) = 1 := by
      rw [star_residueAddChar, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    simp_rw [hterm]
    simp [residueCard_def, Nat.card_eq_fintype_card]
  · have hne : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab)
    let c : {x : 𝓀[K] // x ≠ 0} := ⟨a.1 - b.1, hne⟩
    have hterm (r : 𝓀[K]) :
        residueAddChar K a r * star (residueAddChar K b r) = residueAddChar K c r := by
      rw [star_residueAddChar, residueAddChar_eval, residueAddChar_eval, residueAddChar_eval,
        ← AddChar.map_add_eq_mul, ← residueTrace_add]
      congr 2
      change a.1 * r + b.1 * (-r) = (a.1 - b.1) * r
      ring
    simp_rw [hterm]
    exact sum_residueAddChar_eq_zero K c

end ResidueCharacters

/-! ### Uniformizer and Subball Coset Representatives in $\Omega = B_K(-N)$ -/

section SubballCosets

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Canonical uniformizer $\varpi \in K^\times$ with normalized valuation $v_K(\varpi) = 1$. -/
noncomputable def uniformizer : Kˣ :=
  (TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)).choose

/-- Defining formula for `uniformizer`. -/
theorem uniformizer_def :
    uniformizer K = (TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)).choose := by
  unfold uniformizer
  rfl

/-- The canonical uniformizer satisfies $v_K(\varpi) = 1$. -/
theorem normalizedValuation_uniformizer :
    TauCeti.normalizedValuation K (uniformizer K) = .ofAdd 1 :=
  (TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)).choose_spec

private lemma valuationBall_eq_smul_uniformizer (m : ℤ) :
    TauCeti.valuationBall K m = ((uniformizer K ^ m : Kˣ) : K) • (𝒪[K] : Set K) :=
  TauCeti.valuationBall_eq_smul_integer (normalizedValuation_uniformizer K) m

private lemma valuationBall_antitone_local : Antitone (TauCeti.valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

private lemma isOpen_valuationBall_local (m : ℤ) : IsOpen (TauCeti.valuationBall K m) := by
  rw [valuationBall_eq_smul_uniformizer]
  exact Valuation.isOpen_integer.smul₀ ((uniformizer K ^ m : Kˣ).ne_zero)

private lemma isCompact_valuationBall_local (m : ℤ) : IsCompact (TauCeti.valuationBall K m) := by
  rw [valuationBall_eq_smul_uniformizer]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

private lemma measurableSet_valuationBall_local [MeasurableSpace K] [OpensMeasurableSpace K]
    (m : ℤ) : MeasurableSet (TauCeti.valuationBall K m) :=
  (isOpen_valuationBall_local K m).measurableSet

private lemma mem_vadd_valuationBall_iff {b x : K} {m : ℤ} :
    x ∈ b +ᵥ TauCeti.valuationBall K m ↔ x - b ∈ TauCeti.valuationBall K m :=
  ⟨fun ⟨y, hy, hyx⟩ ↦ by
    dsimp only at hyx
    have heq : x - b = y := by
      rw [← hyx, vadd_eq_add, add_sub_cancel_left]
    rwa [heq],
   fun h ↦ ⟨x - b, h, by
    dsimp only
    rw [vadd_eq_add, add_sub_cancel]⟩⟩

/-- Membership in a coset $b + B_K(m)$ is equivalent to $\varpi^{-m}(x - b) \in \mathcal{O}_K$. -/
theorem mem_vadd_valuationBall_iff_mul_mem_integer {b x : K} {m : ℤ} :
    x ∈ b +ᵥ TauCeti.valuationBall K m ↔
      ((uniformizer K ^ (-m) : Kˣ) : K) * (x - b) ∈ 𝒪[K] := by
  rw [mem_vadd_valuationBall_iff, valuationBall_eq_smul_uniformizer, mem_smul_set]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun h ↦ ⟨_, h, ?_⟩⟩
  · rw [← hyx, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_mul]
    exact hy
  · rw [smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, one_mul]

private lemma residue_mul_uniformizer_eq_of_sub_mem {m : ℤ} {b x y : K}
    (hx : ((uniformizer K ^ (-m) : Kˣ) : K) * (x - b) ∈ 𝒪[K])
    (hy : ((uniformizer K ^ (-m) : Kˣ) : K) * (y - b) ∈ 𝒪[K])
    (hxy : y - x ∈ TauCeti.valuationBall K (m + 1)) :
    IsLocalRing.residue 𝒪[K] ⟨_, hy⟩ = IsLocalRing.residue 𝒪[K] ⟨_, hx⟩ := by
  have hdiff : ((uniformizer K ^ (-m) : Kˣ) : K) * (y - b) -
      ((uniformizer K ^ (-m) : Kˣ) : K) * (x - b) ∈ TauCeti.valuationBall K ((1 : ℕ) : ℤ) := by
    rw [← mul_sub, show (y - b) - (x - b) = y - x by ring]
    rw [valuationBall_eq_smul_uniformizer] at hxy ⊢
    rcases hxy with ⟨u, hu, hu_eq⟩
    refine ⟨u, hu, ?_⟩
    dsimp only at hu_eq ⊢
    rw [← hu_eq, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 2
    simp only [Nat.cast_one, neg_add_cancel_left]
  rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall 1, pow_one] at hdiff
  rcases hdiff with ⟨u, hu, hu_val⟩
  have hker : u ∈ RingHom.ker (IsLocalRing.residue 𝒪[K]) := by
    rw [IsLocalRing.ker_residue]
    exact hu
  rw [RingHom.mem_ker] at hker
  have hsub_u : (⟨((uniformizer K ^ (-m) : Kˣ) : K) * (y - b), hy⟩ : 𝒪[K]) -
      ⟨((uniformizer K ^ (-m) : Kˣ) : K) * (x - b), hx⟩ = u :=
    Subtype.ext hu_val.symm
  rw [← sub_eq_zero, ← map_sub, hsub_u, hker]

private lemma normalizedAbsoluteValue_neg_local (z : K) :
    TauCeti.normalizedAbsoluteValue K (-z) = TauCeti.normalizedAbsoluteValue K z := by
  have hm1 : TauCeti.normalizedAbsoluteValue K (-1) = 1 := by
    have hsq : TauCeti.normalizedAbsoluteValue K (-1) ^ 2 = 1 ^ 2 := by
      rw [← map_pow, neg_one_sq, map_one, one_pow]
    exact (pow_left_inj₀ zero_le zero_le_one (by norm_num)).mp hsq
  rw [← neg_one_mul, map_mul, hm1, one_mul]

private lemma continuous_normalizedAbsoluteValue_sub (x : K) :
    Continuous (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K (y - x) : ℝ)) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (one_lt_residueCard_real K))
  let W : Set K := {y : K | y - y₀ ∈ TauCeti.valuationBall K (j : ℤ)}
  have hW_nhds : W ∈ 𝓝 y₀ :=
    ((isOpen_valuationBall_local K (j : ℤ)).preimage
      (continuous_id.sub continuous_const)).mem_nhds (by
        change y₀ - y₀ ∈ TauCeti.valuationBall K (j : ℤ)
        rw [sub_self]
        exact TauCeti.zero_mem_valuationBall _)
  refine Filter.eventually_iff_exists_mem.mpr ⟨W, hW_nhds, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have htri1 : (TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) ≤
      max (TauCeti.normalizedAbsoluteValue K (y₀ - x) : ℝ)
        (TauCeti.normalizedAbsoluteValue K (y - y₀) : ℝ) := by
    have h1 := TauCeti.isNonarchimedean_normalizedAbsoluteValue (y₀ - x) (y - y₀)
    rw [show (y₀ - x) + (y - y₀) = y - x by ring] at h1
    exact_mod_cast h1
  have htri2 : (TauCeti.normalizedAbsoluteValue K (y₀ - x) : ℝ) ≤
      max (TauCeti.normalizedAbsoluteValue K (y - x) : ℝ)
        (TauCeti.normalizedAbsoluteValue K (y - y₀) : ℝ) := by
    have h1 := TauCeti.isNonarchimedean_normalizedAbsoluteValue (y - x) (-(y - y₀))
    rw [← sub_eq_add_neg, show (y - x) - (y - y₀) = y₀ - x by ring,
      normalizedAbsoluteValue_neg_local] at h1
    exact_mod_cast h1
  have hy_bound : (TauCeti.normalizedAbsoluteValue K (y - y₀) : ℝ) ≤
      ((residueCard K : ℝ)⁻¹) ^ j := by
    change y - y₀ ∈ TauCeti.valuationBall K (j : ℤ) at hy
    rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at hy
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hy
    rw [NNRat.cast_zpow, zpow_neg, zpow_natCast, ← residueCard_def] at hcast
    push_cast at hcast
    rwa [← inv_pow] at hcast
  have h0_yx : (0 : ℝ) ≤ (TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) := NNRat.cast_nonneg _
  have h0_y₀x : (0 : ℝ) ≤ (TauCeti.normalizedAbsoluteValue K (y₀ - x) : ℝ) := NNRat.cast_nonneg _
  rw [abs_lt]
  constructor
  · rcases le_max_iff.mp htri2 with h | h <;> linarith
  · rcases le_max_iff.mp htri1 with h | h <;> linarith

private noncomputable def rawBallCosetReps (N : ℤ) (k : ℕ) : Finset (Fin 1 → K) :=
  (TauCeti.exists_coset_representatives_localLatticeBox
    (TauCeti.isCompact_localLatticeBox (F := K) 1 (-N)) (-N + (k : ℤ))).choose

private lemma rawBallCosetReps_spec (N : ℤ) (k : ℕ) :
    (∀ a ∈ rawBallCosetReps K N k,
      ∃ x ∈ (TauCeti.localLatticeBox K 1 (-N) : Set (Fin 1 → K)),
        x - a ∈ TauCeti.localLatticeBox K 1 (-N + (k : ℤ))) ∧
    (∀ a ∈ rawBallCosetReps K N k, ∀ b ∈ rawBallCosetReps K N k, a ≠ b →
      Disjoint (a +ᵥ (TauCeti.localLatticeBox K 1 (-N + (k : ℤ)) : Set (Fin 1 → K)))
        (b +ᵥ (TauCeti.localLatticeBox K 1 (-N + (k : ℤ)) : Set (Fin 1 → K)))) ∧
    ∀ x ∈ (TauCeti.localLatticeBox K 1 (-N) : Set (Fin 1 → K)),
      ∃ a ∈ rawBallCosetReps K N k,
        x ∈ a +ᵥ (TauCeti.localLatticeBox K 1 (-N + (k : ℤ)) : Set (Fin 1 → K)) :=
  (TauCeti.exists_coset_representatives_localLatticeBox
    (TauCeti.isCompact_localLatticeBox (F := K) 1 (-N)) (-N + (k : ℤ))).choose_spec

/-- Canonical finite set of $q^k$ coset representatives of $B_K(-N + k)$ inside
$\Omega = B_K(-N)$. -/
noncomputable def ballCosetReps (N : ℤ) (k : ℕ) : Finset K :=
  by
    classical
    exact (rawBallCosetReps K N k).image (fun v : Fin 1 → K ↦ v 0)

private lemma mem_ballCosetReps_iff {N : ℤ} {k : ℕ} {b : K} :
    b ∈ ballCosetReps K N k ↔ ∃ v ∈ rawBallCosetReps K N k, v 0 = b := by
  classical
  unfold ballCosetReps
  exact Finset.mem_image

/-- Every coset representative in `ballCosetReps K N k` belongs to $\Omega = B_K(-N)$. -/
theorem mem_valuationBall_of_mem_ballCosetReps {N : ℤ} {k : ℕ} {b : K}
    (hb : b ∈ ballCosetReps K N k) : b ∈ TauCeti.valuationBall K (-N) := by
  rcases (mem_ballCosetReps_iff K).mp hb with ⟨v, hv, rfl⟩
  obtain ⟨x, hx, hxa⟩ := (rawBallCosetReps_spec K N k).1 v hv
  have hx0 : x 0 ∈ TauCeti.valuationBall K (-N) := TauCeti.mem_localLatticeBox_iff.mp hx 0
  have hxa0 : x 0 - v 0 ∈ TauCeti.valuationBall K (-N) :=
    valuationBall_antitone_local K (by omega : -N ≤ -N + (k : ℤ))
      (TauCeti.mem_localLatticeBox_iff.mp hxa 0)
  simpa using (TauCeti.valuationBallAddSubgroup K (-N)).sub_mem hx0 hxa0

/-- The subballs $b + B_K(-N + k)$ indexed by `ballCosetReps K N k` are pairwise disjoint. -/
theorem pairwiseDisjoint_ballCosetReps (N : ℤ) (k : ℕ) :
    Set.PairwiseDisjoint (ballCosetReps K N k : Set K)
      (fun b ↦ b +ᵥ TauCeti.valuationBall K (-N + (k : ℤ))) := by
  intro b₁ hb₁ b₂ hb₂ hne
  rcases (mem_ballCosetReps_iff K).mp hb₁ with ⟨v₁, hv₁, rfl⟩
  rcases (mem_ballCosetReps_iff K).mp hb₂ with ⟨v₂, hv₂, rfl⟩
  have hv_ne : v₁ ≠ v₂ := fun h ↦ hne (congrArg (fun w : Fin 1 → K ↦ w 0) h)
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  have h_not_mem := Set.disjoint_left.mp ((rawBallCosetReps_spec K N k).2.1 v₁ hv₁ v₂ hv₂ hv_ne)
  refine h_not_mem (a := fun _ : Fin 1 ↦ y) ?_ ?_
  · rcases hy₁ with ⟨u, hu, rfl⟩
    refine ⟨fun _ ↦ u, TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hu, funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]
    rfl
  · rcases hy₂ with ⟨u, hu, hy⟩
    refine ⟨fun _ ↦ u, TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hu, funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]
    exact hy

/-- The subballs $b + B_K(-N + k)$ indexed by `ballCosetReps K N k` partition $\Omega = B_K(-N)$. -/
theorem biUnion_ballCosetReps_eq (N : ℤ) (k : ℕ) :
    (⋃ b ∈ ballCosetReps K N k, b +ᵥ TauCeti.valuationBall K (-N + (k : ℤ))) =
      TauCeti.valuationBall K (-N) := by
  ext x
  simp only [mem_iUnion, exists_prop]
  refine ⟨fun ⟨b, hb, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hb_mem := mem_valuationBall_of_mem_ballCosetReps K hb
    have hxb : x - b ∈ TauCeti.valuationBall K (-N) :=
      valuationBall_antitone_local K (by omega : -N ≤ -N + (k : ℤ))
        ((mem_vadd_valuationBall_iff K).mp hx)
    simpa using (TauCeti.valuationBallAddSubgroup K (-N)).add_mem hb_mem hxb
  · obtain ⟨v, hv, hxv⟩ := (rawBallCosetReps_spec K N k).2.2 (fun _ : Fin 1 ↦ x)
      (TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hx)
    refine ⟨v 0, (mem_ballCosetReps_iff K).mpr ⟨v, hv, rfl⟩, ?_⟩
    rcases hxv with ⟨u, hu, hvu⟩
    exact ⟨u 0, TauCeti.mem_localLatticeBox_iff.mp hu 0, congrFun hvu 0⟩

/-- Unique coset representative containing any point $x \in \Omega = B_K(-N)$. -/
theorem existsUnique_ballCosetReps_mem (N : ℤ) (k : ℕ) {x : K}
    (hx : x ∈ TauCeti.valuationBall K (-N)) :
    ∃! b : ballCosetReps K N k, x ∈ (b.1 : K) +ᵥ TauCeti.valuationBall K (-N + (k : ℤ)) := by
  rw [← biUnion_ballCosetReps_eq K N k, mem_iUnion] at hx
  rcases hx with ⟨b, hx⟩
  rw [mem_iUnion] at hx
  rcases hx with ⟨hb, hxb⟩
  refine ⟨⟨b, hb⟩, hxb, fun b' hxb' ↦ Subtype.ext ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwiseDisjoint_ballCosetReps K N k b'.2 hb hne) hxb' hxb

/-- There are exactly $q^k$ coset representatives in `ballCosetReps K N k`. -/
@[simp, grind =]
theorem card_ballCosetReps (N : ℤ) (k : ℕ) :
    (ballCosetReps K N k).card = residueCard K ^ k := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hmeas_sum : TauCeti.localAddHaar K (TauCeti.valuationBall K (-N)) =
      ∑ b ∈ ballCosetReps K N k,
        TauCeti.localAddHaar K (b +ᵥ TauCeti.valuationBall K (-N + (k : ℤ))) := by
    rw [← biUnion_ballCosetReps_eq K N k]
    exact measure_biUnion_finset (pairwiseDisjoint_ballCosetReps K N k)
      (fun b _ ↦ ((isOpen_valuationBall_local K (-N + (k : ℤ))).vadd b).measurableSet)
  simp only [measure_vadd, TauCeti.localAddHaar_valuationBall, Finset.sum_const,
    nsmul_eq_mul, neg_neg] at hmeas_sum
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq_top : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hunit : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(-N + (k : ℤ))) *
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-N + (k : ℤ)) = 1 := by
    rw [← ENNReal.zpow_add hq0 hq_top, neg_add_cancel, zpow_zero]
  have hcard_enn : ((ballCosetReps K N k).card : ℝ≥0∞) =
      ((residueCard K ^ k : ℕ) : ℝ≥0∞) := by
    calc ((ballCosetReps K N k).card : ℝ≥0∞)
      _ = ((ballCosetReps K N k).card : ℝ≥0∞) *
            ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(-N + (k : ℤ))) *
              (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-N + (k : ℤ))) := by
          rw [hunit, mul_one]
      _ = (((ballCosetReps K N k).card : ℝ≥0∞) *
            (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(-N + (k : ℤ)))) *
            (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-N + (k : ℤ)) := by
          rw [mul_assoc]
      _ = (Nat.card 𝓀[K] : ℝ≥0∞) ^ N * (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-N + (k : ℤ)) := by
          rw [← hmeas_sum]
      _ = (Nat.card 𝓀[K] : ℝ≥0∞) ^ (N + (-N + (k : ℤ))) := by
          rw [← ENNReal.zpow_add hq0 hq_top]
      _ = ((residueCard K ^ k : ℕ) : ℝ≥0∞) := by
          rw [add_neg_cancel_left, zpow_natCast, residueCard_def, Nat.cast_pow]
  exact Nat.cast_injective hcard_enn

end SubballCosets

/-! ### Residue-Class Integration and Kozyrev Wavelets $\psi_{k, b, a}$ -/

section KozyrevWavelets

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private noncomputable def residueSec : 𝓀[K] → 𝒪[K] :=
  Function.surjInv IsLocalRing.residue_surjective

private lemma residueSec_spec (r : 𝓀[K]) :
    IsLocalRing.residue 𝒪[K] (residueSec K r) = r :=
  Function.surjInv_eq IsLocalRing.residue_surjective r

private noncomputable def residueCoset (c : K) (m : ℤ) (r : 𝓀[K]) : Set K :=
  (c + ((uniformizer K ^ m : Kˣ) : K) * (residueSec K r : K)) +ᵥ TauCeti.valuationBall K (m + 1)

private lemma mem_residueCoset_iff {c x : K} {m : ℤ} {r : 𝓀[K]} :
    x ∈ residueCoset K c m r ↔
      ∃ hx : ((uniformizer K ^ (-m) : Kˣ) : K) * (x - c) ∈ 𝒪[K],
        IsLocalRing.residue 𝒪[K] ⟨_, hx⟩ = r := by
  let ϖ := uniformizer K
  have hunit_mul' (z : K) : ((ϖ ^ m : Kˣ) : K) * (((ϖ ^ (-m) : Kˣ) : K) * z) = z := by
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  rw [residueCoset, mem_vadd_valuationBall_iff,
    show x - (c + ((ϖ ^ m : Kˣ) : K) * (residueSec K r : K)) =
      ((ϖ ^ m : Kˣ) : K) * (((ϖ ^ (-m) : Kˣ) : K) * (x - c) - (residueSec K r : K)) by
        rw [mul_sub, hunit_mul']; ring,
    valuationBall_eq_smul_uniformizer, mem_smul_set]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, hy_eq⟩
    change ((ϖ ^ (m + 1) : Kˣ) : K) • y =
      ((ϖ ^ m : Kˣ) : K) * (((ϖ ^ (-m) : Kˣ) : K) * (x - c) - (residueSec K r : K)) at hy_eq
    have hmul_eq : ((ϖ ^ (-m) : Kˣ) : K) * (x - c) - (residueSec K r : K) =
        ((ϖ ^ (1 : ℤ) : Kˣ) : K) * y := by
      have h1 := congrArg (fun t ↦ ((ϖ ^ (-m) : Kˣ) : K) * t) hy_eq
      rw [smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel_left,
        ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_mul] at h1
      exact h1.symm
    have hy1 : ((ϖ ^ (1 : ℤ) : Kˣ) : K) * y ∈ TauCeti.valuationBall K ((1 : ℕ) : ℤ) := by
      rw [valuationBall_eq_smul_uniformizer]
      exact ⟨y, hy, rfl⟩
    have hy0 : ((ϖ ^ (1 : ℤ) : Kˣ) : K) * y ∈ 𝒪[K] := by
      change ((ϖ ^ (1 : ℤ) : Kˣ) : K) * y ∈ (𝒪[K] : Set K)
      rw [← TauCeti.valuationBall_zero]
      exact valuationBall_antitone_local K zero_le_one hy1
    have hx_int : ((ϖ ^ (-m) : Kˣ) : K) * (x - c) ∈ 𝒪[K] := by
      have hsum := (𝒪[K]).add_mem hy0 (residueSec K r).2
      rwa [← hmul_eq, sub_add_cancel] at hsum
    refine ⟨hx_int, ?_⟩
    rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall 1, pow_one] at hy1
    rcases hy1 with ⟨u, hu, hu_val⟩
    have hsub_eq : (⟨((ϖ ^ (-m) : Kˣ) : K) * (x - c), hx_int⟩ : 𝒪[K]) - residueSec K r = u :=
      Subtype.ext (hmul_eq.trans hu_val.symm)
    have hker : u ∈ RingHom.ker (IsLocalRing.residue 𝒪[K]) := by
      rw [IsLocalRing.ker_residue]
      exact hu
    rw [RingHom.mem_ker, ← hsub_eq, map_sub, sub_eq_zero] at hker
    exact hker.trans (residueSec_spec K r)
  · rintro ⟨hx_int, hres⟩
    have hsub_ker : (⟨((ϖ ^ (-m) : Kˣ) : K) * (x - c), hx_int⟩ : 𝒪[K]) - residueSec K r ∈
        RingHom.ker (IsLocalRing.residue 𝒪[K]) := by
      rw [RingHom.mem_ker, map_sub, hres, residueSec_spec, sub_self]
    rw [IsLocalRing.ker_residue] at hsub_ker
    have hmem1 : ((ϖ ^ (-m) : Kˣ) : K) * (x - c) - (residueSec K r : K) ∈
        TauCeti.valuationBall K ((1 : ℕ) : ℤ) := by
      rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall 1, pow_one]
      exact ⟨_, hsub_ker, rfl⟩
    rw [valuationBall_eq_smul_uniformizer, mem_smul_set] at hmem1
    rcases hmem1 with ⟨y, hy, hy_eq⟩
    refine ⟨y, hy, ?_⟩
    change ((ϖ ^ (1 : ℤ) : Kˣ) : K) • y =
      ((ϖ ^ (-m) : Kˣ) : K) * (x - c) - (residueSec K r : K) at hy_eq
    change ((ϖ ^ (m + 1) : Kˣ) : K) • y =
      ((ϖ ^ m : Kˣ) : K) * (((ϖ ^ (-m) : Kˣ) : K) * (x - c) - (residueSec K r : K))
    have h1 := congrArg (fun t ↦ ((ϖ ^ m : Kˣ) : K) * t) hy_eq
    rw [smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add] at h1
    rw [smul_eq_mul]
    exact h1

private lemma pairwiseDisjoint_residueCoset (c : K) (m : ℤ) :
    Pairwise (Function.onFun Disjoint (residueCoset K c m)) := by
  intro r₁ r₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  obtain ⟨_, hr1⟩ := (mem_residueCoset_iff K).mp hx₁
  obtain ⟨_, hr2⟩ := (mem_residueCoset_iff K).mp hx₂
  exact hr1.symm.trans hr2

private lemma iUnion_residueCoset_eq (c : K) (m : ℤ) :
    (⋃ r : 𝓀[K], residueCoset K c m r) = c +ᵥ TauCeti.valuationBall K m := by
  ext x
  rw [mem_iUnion, mem_vadd_valuationBall_iff_mul_mem_integer]
  refine ⟨fun ⟨r, hr⟩ ↦ ((mem_residueCoset_iff K).mp hr).1, fun hx ↦ ?_⟩
  exact ⟨IsLocalRing.residue 𝒪[K] ⟨_, hx⟩, (mem_residueCoset_iff K).mpr ⟨hx, rfl⟩⟩

private lemma setIntegral_vadd_valuationBall_residue [MeasurableSpace K] [BorelSpace K]
    [Fintype 𝓀[K]] (c : K) (m : ℤ) (g : 𝓀[K] → ℂ) (φ : K → ℂ)
    (hφ : ∀ {x : K} (hx : ((uniformizer K ^ (-m) : Kˣ) : K) * (x - c) ∈ 𝒪[K]),
      φ x = g (IsLocalRing.residue 𝒪[K] ⟨_, hx⟩)) :
    (∫ x in c +ᵥ TauCeti.valuationBall K m, φ x ∂(TauCeti.localAddHaar K)) =
      (((residueCard K : ℝ) ^ (-m - 1) : ℝ) : ℂ) * ∑ r : 𝓀[K], g r := by
  have hint_r (r : 𝓀[K]) : IntegrableOn φ (residueCoset K c m r) (TauCeti.localAddHaar K) := by
    have heq : EqOn φ (fun _ : K ↦ g r) (residueCoset K c m r) := by
      intro x hx
      obtain ⟨hx_int, hres⟩ := (mem_residueCoset_iff K).mp hx
      rw [hφ hx_int, hres]
    have hfin : TauCeti.localAddHaar K (residueCoset K c m r) ≠ ⊤ := by
      rw [residueCoset, measure_vadd, TauCeti.localAddHaar_valuationBall]
      exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _
    exact (integrableOn_const hfin).congr_fun heq.symm
      ((isOpen_valuationBall_local K (m + 1)).vadd _).measurableSet
  have huniv : (⋃ r ∈ (Finset.univ : Finset 𝓀[K]), residueCoset K c m r) =
      ⋃ r : 𝓀[K], residueCoset K c m r := by
    ext x; simp
  have hint_all : IntegrableOn φ (⋃ r : 𝓀[K], residueCoset K c m r) (TauCeti.localAddHaar K) := by
    rw [← huniv]
    exact integrableOn_finset_iUnion.mpr fun r _ ↦ hint_r r
  have h_iUnion := integral_iUnion (s := residueCoset K c m)
    (fun r ↦ ((isOpen_valuationBall_local K (m + 1)).vadd _).measurableSet)
    (pairwiseDisjoint_residueCoset K c m) hint_all
  rw [← iUnion_residueCoset_eq K c m, h_iUnion, tsum_fintype]
  have hterm (r : 𝓀[K]) :
      (∫ x in residueCoset K c m r, φ x ∂(TauCeti.localAddHaar K)) =
        (((residueCard K : ℝ) ^ (-m - 1) : ℝ) : ℂ) * g r := by
    have heq : EqOn φ (fun _ : K ↦ g r) (residueCoset K c m r) := by
      intro x hx
      obtain ⟨hx_int, hres⟩ := (mem_residueCoset_iff K).mp hx
      rw [hφ hx_int, hres]
    have hcongr := setIntegral_congr_fun (μ := TauCeti.localAddHaar K)
      ((isOpen_valuationBall_local K (m + 1)).vadd _).measurableSet heq
    change (∫ x in residueCoset K c m r, φ x ∂(TauCeti.localAddHaar K)) =
      ∫ x in residueCoset K c m r, g r ∂(TauCeti.localAddHaar K) at hcongr
    rw [hcongr, setIntegral_const, Complex.real_smul]
    congr 1
    rw [Measure.real, residueCoset, measure_vadd, TauCeti.localAddHaar_valuationBall]
    have hq_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq_nn, ENNReal.coe_toReal,
      NNReal.coe_zpow, NNReal.coe_natCast, ← residueCard_def]
    congr 1; congr 1; ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Index set of Kozyrev's $p$-adic wavelets on $\Omega = B_K(-N)$: triples $(k, b, a)$ where
$k \in \mathbb{N}$ is the scale, $b \in \text{ballCosetReps } K\ N\ k$ is a subball center, and
$a \in \kappa_K^\times$ is a nonzero residue frequency. -/
abbrev KozyrevIndex (N : ℤ) :=
  (k : ℕ) × (_ : ballCosetReps K N k) × {a : 𝓀[K] // a ≠ 0}

/-- Kozyrev's $p$-adic wavelet $\psi_{k, b, a} : K \to \mathbb{C}$ on $\Omega = B_K(-N)$:
supported on $b + B_K(-N + k)$, where for $m = -N + k$,
$$\psi_{k, b, a}(x) = q^{m/2}\,\chi_a\!\bigl(\overline{\varpi^{-m}(x - b)}\bigr).$$ -/
noncomputable def kozyrevWavelet (N : ℤ) (idx : KozyrevIndex K N) (x : K) : ℂ :=
  let m : ℤ := -N + (idx.1 : ℤ)
  @dite _ (x ∈ (idx.2.1.1 : K) +ᵥ TauCeti.valuationBall K m) (Classical.propDecidable _)
    (fun hx ↦
      let z : 𝒪[K] := ⟨((uniformizer K ^ (-m) : Kˣ) : K) * (x - idx.2.1.1),
        (mem_vadd_valuationBall_iff_mul_mem_integer K).mp hx⟩
      (((residueCard K : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        residueAddChar K idx.2.2 (IsLocalRing.residue 𝒪[K] z))
    (fun _ ↦ 0)

/-- Defining formula for `kozyrevWavelet`. -/
theorem kozyrevWavelet_def (N : ℤ) (idx : KozyrevIndex K N) (x : K) :
    kozyrevWavelet K N idx x =
      let m : ℤ := -N + (idx.1 : ℤ)
      @dite _ (x ∈ (idx.2.1.1 : K) +ᵥ TauCeti.valuationBall K m) (Classical.propDecidable _)
        (fun hx ↦
          let z : 𝒪[K] := ⟨((uniformizer K ^ (-m) : Kˣ) : K) * (x - idx.2.1.1),
            (mem_vadd_valuationBall_iff_mul_mem_integer K).mp hx⟩
          (((residueCard K : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
            residueAddChar K idx.2.2 (IsLocalRing.residue 𝒪[K] z))
        (fun _ ↦ 0) := by
  unfold kozyrevWavelet
  rfl

/-- Evaluation of `kozyrevWavelet` inside its support subball $b + B_K(-N + k)$. -/
theorem kozyrevWavelet_apply_of_mem {N : ℤ} {idx : KozyrevIndex K N} {x : K}
    (hx : x ∈ (idx.2.1.1 : K) +ᵥ TauCeti.valuationBall K (-N + (idx.1 : ℤ))) :
    kozyrevWavelet K N idx x =
      (((residueCard K : ℝ) ^ (((-N + (idx.1 : ℤ) : ℤ) : ℝ) / 2) : ℝ) : ℂ) *
        residueAddChar K idx.2.2
          (IsLocalRing.residue 𝒪[K]
            ⟨((uniformizer K ^ (-(-N + (idx.1 : ℤ))) : Kˣ) : K) * (x - idx.2.1.1),
              (mem_vadd_valuationBall_iff_mul_mem_integer K).mp hx⟩) := by
  rw [kozyrevWavelet_def]
  dsimp only
  split_ifs
  rfl

/-- `kozyrevWavelet` vanishes outside its support subball $b + B_K(-N + k)$. -/
theorem kozyrevWavelet_apply_of_notMem {N : ℤ} {idx : KozyrevIndex K N} {x : K}
    (hx : x ∉ (idx.2.1.1 : K) +ᵥ TauCeti.valuationBall K (-N + (idx.1 : ℤ))) :
    kozyrevWavelet K N idx x = 0 := by
  rw [kozyrevWavelet_def]
  dsimp only
  split_ifs
  rfl

/-- Every Kozyrev wavelet `kozyrevWavelet K N idx` vanishes outside $\Omega = B_K(-N)$. -/
theorem kozyrevWavelet_eq_zero_of_notMem {N : ℤ} (idx : KozyrevIndex K N) {x : K}
    (hx : x ∉ TauCeti.valuationBall K (-N)) : kozyrevWavelet K N idx x = 0 := by
  refine kozyrevWavelet_apply_of_notMem K fun hsub ↦ hx ?_
  rw [← biUnion_ballCosetReps_eq K N idx.1, mem_iUnion]
  exact ⟨idx.2.1.1, mem_iUnion.mpr ⟨idx.2.1.2, hsub⟩⟩

/-- Every Kozyrev wavelet `kozyrevWavelet K N idx` is locally constant on $K$. -/
theorem isLocallyConstant_kozyrevWavelet (N : ℤ) (idx : KozyrevIndex K N) :
    IsLocallyConstant (kozyrevWavelet K N idx) := by
  rw [IsLocallyConstant]
  intro s
  rw [isOpen_iff_mem_nhds]
  intro x hx
  set m : ℤ := -N + (idx.1 : ℤ)
  set B_sub : Set K := (idx.2.1.1 : K) +ᵥ TauCeti.valuationBall K m
  by_cases hxB : x ∈ B_sub
  · let U : Set K := x +ᵥ TauCeti.valuationBall K (m + 1)
    have hU_open : IsOpen U := (isOpen_valuationBall_local K (m + 1)).vadd x
    have hxU : x ∈ U := ⟨0, TauCeti.zero_mem_valuationBall (m + 1), by simp⟩
    refine Filter.mem_of_superset (hU_open.mem_nhds hxU) fun y hy ↦ ?_
    have hyx1 : y - x ∈ TauCeti.valuationBall K (m + 1) := (mem_vadd_valuationBall_iff K).mp hy
    have hyx0 : y - x ∈ TauCeti.valuationBall K m :=
      valuationBall_antitone_local K (by omega : m ≤ m + 1) hyx1
    have hyB : y ∈ B_sub := by
      rw [mem_vadd_valuationBall_iff] at hxB ⊢
      have hsum := (TauCeti.valuationBallAddSubgroup K m).add_mem hyx0 hxB
      rwa [sub_add_sub_cancel] at hsum
    have hval : kozyrevWavelet K N idx y = kozyrevWavelet K N idx x := by
      rw [kozyrevWavelet_apply_of_mem K hyB, kozyrevWavelet_apply_of_mem K hxB]
      congr 2
      exact residue_mul_uniformizer_eq_of_sub_mem K
        ((mem_vadd_valuationBall_iff_mul_mem_integer K).mp hxB)
        ((mem_vadd_valuationBall_iff_mul_mem_integer K).mp hyB) hyx1
    rw [mem_preimage, hval]
    exact hx
  · have hB_closed : IsClosed B_sub :=
      ((isCompact_valuationBall_local K m).image (continuous_const.add continuous_id)).isClosed
    refine Filter.mem_of_superset (hB_closed.isOpen_compl.mem_nhds hxB) fun y hy ↦ ?_
    rw [mem_preimage, kozyrevWavelet_apply_of_notMem K hy,
      ← kozyrevWavelet_apply_of_notMem K hxB]
    exact hx

private lemma setIntegral_kozyrevWavelet_support_eq_zero [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (idx : KozyrevIndex K N) :
    (∫ x in (idx.2.1.1 : K) +ᵥ TauCeti.valuationBall K (-N + (idx.1 : ℤ)),
      kozyrevWavelet K N idx x ∂(TauCeti.localAddHaar K)) = 0 := by
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  set m : ℤ := -N + (idx.1 : ℤ)
  rw [setIntegral_vadd_valuationBall_residue K idx.2.1.1 m
    (fun r ↦ (((residueCard K : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * residueAddChar K idx.2.2 r)
    (kozyrevWavelet K N idx)
    (fun {x} hx ↦ kozyrevWavelet_apply_of_mem K
      ((mem_vadd_valuationBall_iff_mul_mem_integer K).mpr hx)),
    ← Finset.mul_sum, sum_residueAddChar_eq_zero, mul_zero, mul_zero]

/-- Every Kozyrev wavelet has zero integral over $\Omega = B_K(-N)$. -/
theorem setIntegral_kozyrevWavelet_eq_zero [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (idx : KozyrevIndex K N) :
    (∫ x in TauCeti.valuationBall K (-N), kozyrevWavelet K N idx x ∂(TauCeti.localAddHaar K)) =
      0 := by
  set m : ℤ := -N + (idx.1 : ℤ)
  set B_sub : Set K := (idx.2.1.1 : K) +ᵥ TauCeti.valuationBall K m
  have hB_sub_le : B_sub ⊆ TauCeti.valuationBall K (-N) := by
    rw [← biUnion_ballCosetReps_eq K N idx.1]
    exact subset_iUnion₂_of_subset (i := idx.2.1.1) (j := idx.2.1.2) subset_rfl
  have hB_sub_meas : MeasurableSet B_sub := ((isOpen_valuationBall_local K m).vadd _).measurableSet
  have hB_meas : MeasurableSet (TauCeti.valuationBall K (-N)) :=
    measurableSet_valuationBall_local K (-N)
  have hzero_diff : EqOn (kozyrevWavelet K N idx) 0 (TauCeti.valuationBall K (-N) \ B_sub) :=
    fun _ hx ↦ kozyrevWavelet_apply_of_notMem K hx.2
  rw [← union_sdiff_cancel hB_sub_le,
    setIntegral_union disjoint_sdiff_self_right (hB_meas.diff hB_sub_meas)
      ((isLocallyConstant_kozyrevWavelet K N idx).continuous.continuousOn.integrableOn_compact
        ((isCompact_valuationBall_local K m).image (continuous_const.add continuous_id)))
      (integrableOn_zero.congr_fun hzero_diff.symm (hB_meas.diff hB_sub_meas)),
    setIntegral_congr_fun (hB_meas.diff hB_sub_meas) hzero_diff,
    setIntegral_kozyrevWavelet_support_eq_zero, zero_add]
  simp

/-- **$L^2(\Omega, \mu_K)$-orthonormality of Kozyrev wavelets**:
$$\int_\Omega \psi_{k_1, b_1, a_1}(x)\,\overline{\psi_{k_2, b_2, a_2}(x)}\,d\mu_K(x)
  = \delta_{(k_1, b_1, a_1), (k_2, b_2, a_2)}.$$ -/
theorem setIntegral_kozyrevWavelet_mul_star [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) [DecidableEq (KozyrevIndex K N)] (idx₁ idx₂ : KozyrevIndex K N) :
    (∫ x in TauCeti.valuationBall K (-N),
      kozyrevWavelet K N idx₁ x * star (kozyrevWavelet K N idx₂ x) ∂(TauCeti.localAddHaar K)) =
      if idx₁ = idx₂ then 1 else 0 := by
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  let _ : DecidableEq 𝓀[K] := Classical.decEq 𝓀[K]
  have hB_meas : MeasurableSet (TauCeti.valuationBall K (-N)) :=
    measurableSet_valuationBall_local K (-N)
  rcases eq_or_ne idx₁.1 idx₂.1 with hk | hk
  · rcases idx₁ with ⟨k, b₁, a₁⟩
    rcases idx₂ with ⟨k₂, b₂, a₂⟩
    dsimp only at hk
    subst hk
    set m : ℤ := -N + (k : ℤ)
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      set B_sub : Set K := (b₁.1 : K) +ᵥ TauCeti.valuationBall K m
      have hB_sub_le : B_sub ⊆ TauCeti.valuationBall K (-N) := by
        rw [← biUnion_ballCosetReps_eq K N k]
        exact subset_iUnion₂_of_subset (i := b₁.1) (j := b₁.2) subset_rfl
      have hB_sub_meas : MeasurableSet B_sub :=
        ((isOpen_valuationBall_local K m).vadd _).measurableSet
      have hzero_diff : EqOn
          (fun x ↦ kozyrevWavelet K N ⟨k, b₁, a₁⟩ x * star (kozyrevWavelet K N ⟨k, b₁, a₂⟩ x))
          0 (TauCeti.valuationBall K (-N) \ B_sub) := fun _ hx ↦ by
        simp [kozyrevWavelet_apply_of_notMem K (idx := ⟨k, b₁, a₁⟩) hx.2]
      have hcont : Continuous
          (fun x ↦ kozyrevWavelet K N ⟨k, b₁, a₁⟩ x * star (kozyrevWavelet K N ⟨k, b₁, a₂⟩ x)) :=
        (isLocallyConstant_kozyrevWavelet K N ⟨k, b₁, a₁⟩).continuous.mul
          (continuous_star.comp (isLocallyConstant_kozyrevWavelet K N ⟨k, b₁, a₂⟩).continuous)
      rw [← union_sdiff_cancel hB_sub_le,
        setIntegral_union disjoint_sdiff_self_right (hB_meas.diff hB_sub_meas)
          (hcont.continuousOn.integrableOn_compact
            ((isCompact_valuationBall_local K m).image (continuous_const.add continuous_id)))
          (integrableOn_zero.congr_fun hzero_diff.symm (hB_meas.diff hB_sub_meas)),
        setIntegral_congr_fun (hB_meas.diff hB_sub_meas) hzero_diff]
      have hzero_tail :
          (∫ x in TauCeti.valuationBall K (-N) \ B_sub, (0 : K → ℂ) x ∂(TauCeti.localAddHaar K)) =
            0 := by simp
      rw [hzero_tail, add_zero]
      rw [setIntegral_vadd_valuationBall_residue K b₁.1 m
        (fun r ↦ (((residueCard K : ℝ) ^ (m : ℝ) : ℝ) : ℂ) *
          (residueAddChar K a₁ r * star (residueAddChar K a₂ r)))
        (fun x ↦ kozyrevWavelet K N ⟨k, b₁, a₁⟩ x * star (kozyrevWavelet K N ⟨k, b₁, a₂⟩ x))
        (fun {x} hx ↦ by
          have hmem := (mem_vadd_valuationBall_iff_mul_mem_integer K).mpr hx
          rw [kozyrevWavelet_apply_of_mem K (idx := ⟨k, b₁, a₁⟩) hmem,
            kozyrevWavelet_apply_of_mem K (idx := ⟨k, b₁, a₂⟩) hmem,
            star_mul', Complex.star_def, Complex.conj_ofReal]
          dsimp only
          have hq_pos : (0 : ℝ) < (residueCard K : ℝ) :=
            zero_lt_one.trans (one_lt_residueCard_real K)
          have hpow : (((residueCard K : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
              (((residueCard K : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) =
              (((residueCard K : ℝ) ^ (m : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.rpow_add hq_pos, add_halves]
          rw [← hpow]
          ring)]
      rw [← Finset.mul_sum, sum_residueAddChar_mul_star]
      have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans (one_lt_residueCard_real K)
      have hq_ne : (residueCard K : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := two_le_residueCard K; omega)
      have hpref : (((residueCard K : ℝ) ^ (-m - 1) : ℝ) : ℂ) *
          (((residueCard K : ℝ) ^ (m : ℝ) : ℝ) : ℂ) = (residueCard K : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← Real.rpow_intCast, ← Real.rpow_add hq_pos]
        have hexp : ((-m - 1 : ℤ) : ℝ) + (m : ℝ) = -1 := by push_cast; ring
        rw [hexp, Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [← mul_assoc, hpref]
      split_ifs with ha
      · exact inv_mul_cancel₀ hq_ne
      · simp
    · have hne_idx : (⟨k, b₁, a₁⟩ : KozyrevIndex K N) ≠ ⟨k, b₂, a₂⟩ := fun h ↦
        hb (Subtype.ext (congrArg (fun z : KozyrevIndex K N ↦ z.2.1.1) h))
      split_ifs with h
      · exact (hne_idx h).elim
      · have hdisj : Disjoint ((b₁.1 : K) +ᵥ TauCeti.valuationBall K m)
            ((b₂.1 : K) +ᵥ TauCeti.valuationBall K m) :=
          pairwiseDisjoint_ballCosetReps K N k b₁.2 b₂.2 (Subtype.coe_ne_coe.mpr hb)
        have hzero : EqOn
            (fun x ↦ kozyrevWavelet K N ⟨k, b₁, a₁⟩ x * star (kozyrevWavelet K N ⟨k, b₂, a₂⟩ x))
            0 (TauCeti.valuationBall K (-N)) := by
          intro x _
          by_cases hx₁ : x ∈ (b₁.1 : K) +ᵥ TauCeti.valuationBall K m
          · simp [kozyrevWavelet_apply_of_notMem K (idx := ⟨k, b₂, a₂⟩)
              (Set.disjoint_left.mp hdisj hx₁)]
          · simp [kozyrevWavelet_apply_of_notMem K (idx := ⟨k, b₁, a₁⟩) hx₁]
        rw [setIntegral_congr_fun hB_meas hzero]
        simp
  · have hne_idx : idx₁ ≠ idx₂ := fun h ↦ hk (congrArg Sigma.fst h)
    split_ifs with h
    · exact (hne_idx h).elim
    · have hortho_lt (j₁ j₂ : KozyrevIndex K N) (hlt : j₁.1 < j₂.1) :
          (∫ x in TauCeti.valuationBall K (-N),
            kozyrevWavelet K N j₁ x * star (kozyrevWavelet K N j₂ x) ∂(TauCeti.localAddHaar K)) =
            0 := by
        set m₁ : ℤ := -N + (j₁.1 : ℤ)
        set m₂ : ℤ := -N + (j₂.1 : ℤ)
        set B₂ : Set K := (j₂.2.1.1 : K) +ᵥ TauCeti.valuationBall K m₂
        have hB₂_le : B₂ ⊆ TauCeti.valuationBall K (-N) := by
          rw [← biUnion_ballCosetReps_eq K N j₂.1]
          exact subset_iUnion₂_of_subset (i := j₂.2.1.1) (j := j₂.2.1.2) subset_rfl
        have hB₂_meas : MeasurableSet B₂ := ((isOpen_valuationBall_local K m₂).vadd _).measurableSet
        have hzero_diff : EqOn
            (fun x ↦ kozyrevWavelet K N j₁ x * star (kozyrevWavelet K N j₂ x))
            0 (TauCeti.valuationBall K (-N) \ B₂) := fun _ hx ↦ by
          simp [kozyrevWavelet_apply_of_notMem K hx.2]
        have hcont : Continuous
            (fun x ↦ kozyrevWavelet K N j₁ x * star (kozyrevWavelet K N j₂ x)) :=
          (isLocallyConstant_kozyrevWavelet K N j₁).continuous.mul
            (continuous_star.comp (isLocallyConstant_kozyrevWavelet K N j₂).continuous)
        rw [← union_sdiff_cancel hB₂_le,
          setIntegral_union disjoint_sdiff_self_right (hB_meas.diff hB₂_meas)
            (hcont.continuousOn.integrableOn_compact
              ((isCompact_valuationBall_local K m₂).image (continuous_const.add continuous_id)))
            (integrableOn_zero.congr_fun hzero_diff.symm (hB_meas.diff hB₂_meas)),
          setIntegral_congr_fun (hB_meas.diff hB₂_meas) hzero_diff]
        have hzero_tail :
            (∫ x in TauCeti.valuationBall K (-N) \ B₂, (0 : K → ℂ) x ∂(TauCeti.localAddHaar K)) =
              0 := by simp
        rw [hzero_tail, add_zero]
        have hconst_B₂ :
            EqOn (kozyrevWavelet K N j₁) (fun _ ↦ kozyrevWavelet K N j₁ j₂.2.1.1) B₂ := by
          intro x hx
          have hxm₂ : x - j₂.2.1.1 ∈ TauCeti.valuationBall K m₂ :=
            (mem_vadd_valuationBall_iff K).mp hx
          have hxm₁ : x - j₂.2.1.1 ∈ TauCeti.valuationBall K m₁ :=
            valuationBall_antitone_local K (by omega : m₁ ≤ m₂) hxm₂
          by_cases hb₂ : j₂.2.1.1 ∈ (j₁.2.1.1 : K) +ᵥ TauCeti.valuationBall K m₁
          · have hxB₁ : x ∈ (j₁.2.1.1 : K) +ᵥ TauCeti.valuationBall K m₁ := by
              rw [mem_vadd_valuationBall_iff] at hb₂ ⊢
              have hsum := (TauCeti.valuationBallAddSubgroup K m₁).add_mem hxm₁ hb₂
              rwa [sub_add_sub_cancel] at hsum
            rw [kozyrevWavelet_apply_of_mem K hxB₁, kozyrevWavelet_apply_of_mem K hb₂]
            congr 2
            exact residue_mul_uniformizer_eq_of_sub_mem K
              ((mem_vadd_valuationBall_iff_mul_mem_integer K).mp hb₂)
              ((mem_vadd_valuationBall_iff_mul_mem_integer K).mp hxB₁)
              (valuationBall_antitone_local K (by omega : m₁ + 1 ≤ m₂) hxm₂)
          · have hxB₁ : x ∉ (j₁.2.1.1 : K) +ᵥ TauCeti.valuationBall K m₁ := fun hmem ↦ hb₂ (by
              rw [mem_vadd_valuationBall_iff] at hmem ⊢
              have hdiff := (TauCeti.valuationBallAddSubgroup K m₁).sub_mem hmem hxm₁
              rwa [sub_sub_sub_cancel_left] at hdiff)
            rw [kozyrevWavelet_apply_of_notMem K hxB₁, kozyrevWavelet_apply_of_notMem K hb₂]
        rw [setIntegral_congr_fun
              (g := fun x ↦ kozyrevWavelet K N j₁ j₂.2.1.1 * star (kozyrevWavelet K N j₂ x))
              hB₂_meas (fun x hx ↦ by dsimp only; congr 1; exact hconst_B₂ hx),
          integral_const_mul]
        simp_rw [Complex.star_def]
        rw [integral_conj, setIntegral_kozyrevWavelet_support_eq_zero, map_zero, mul_zero]
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact hortho_lt idx₁ idx₂ hlt
      · have hconj : (∫ x in TauCeti.valuationBall K (-N),
            kozyrevWavelet K N idx₁ x * star (kozyrevWavelet K N idx₂ x)
              ∂(TauCeti.localAddHaar K)) =
            star (∫ x in TauCeti.valuationBall K (-N),
              kozyrevWavelet K N idx₂ x * star (kozyrevWavelet K N idx₁ x)
                ∂(TauCeti.localAddHaar K)) := by
          rw [Complex.star_def, ← integral_conj]
          refine setIntegral_congr_fun hB_meas fun x _ ↦ ?_
          rw [← Complex.star_def, star_mul', star_star, mul_comm]
        rw [hconj, hortho_lt idx₂ idx₁ hgt, star_zero]

/-- Levelwise sum of squared norms of Kozyrev wavelets at scale $k \in \mathbb{N}$:
$$\sum_{b} \sum_{a \in \kappa_K^\times} \lvert \psi_{k, b, a}(x) \rvert^2
  = (q - 1)\,q^{-N + k} \qquad (x \in \Omega = B_K(-N)).$$ -/
theorem sum_normSq_kozyrevWavelet_level [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] (N : ℤ) (k : ℕ) {x : K}
    (hx : x ∈ TauCeti.valuationBall K (-N)) :
    ∑ b : ballCosetReps K N k, ∑ a : {a : 𝓀[K] // a ≠ 0},
      Complex.normSq (kozyrevWavelet K N ⟨k, b, a⟩ x) =
      ((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ)) := by
  classical
  obtain ⟨b₀, hb₀, hb₀_uniq⟩ := existsUnique_ballCosetReps_mem K N k hx
  have hsum_b : (∑ b : ballCosetReps K N k, ∑ a : {a : 𝓀[K] // a ≠ 0},
      Complex.normSq (kozyrevWavelet K N ⟨k, b, a⟩ x)) =
      ∑ a : {a : 𝓀[K] // a ≠ 0}, Complex.normSq (kozyrevWavelet K N ⟨k, b₀, a⟩ x) := by
    refine Finset.sum_eq_single b₀ (fun b _ hne ↦ ?_) (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
    have hnot_mem : x ∉ (b.1 : K) +ᵥ TauCeti.valuationBall K (-N + (k : ℤ)) :=
      fun hmem ↦ hne (hb₀_uniq b hmem)
    simp [kozyrevWavelet_apply_of_notMem K (idx := ⟨k, b, _⟩) hnot_mem]
  rw [hsum_b]
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans (one_lt_residueCard_real K)
  have hterm (a : {a : 𝓀[K] // a ≠ 0}) :
      Complex.normSq (kozyrevWavelet K N ⟨k, b₀, a⟩ x) =
        (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ)) := by
    rw [kozyrevWavelet_apply_of_mem K (idx := ⟨k, b₀, a⟩) hb₀, Complex.normSq_mul,
      Complex.normSq_ofReal, ← Complex.sq_norm, norm_residueAddChar, one_pow, mul_one, ← sq,
      ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    congr 1; push_cast; ring
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_nz : Fintype.card {a : 𝓀[K] // a ≠ 0} = residueCard K - 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight
          (p := fun a : 𝓀[K] ↦ a ≠ 0)
          (q := fun a : 𝓀[K] ↦ a ∈ Finset.univ.erase (0 : 𝓀[K]))
          (fun a ↦ by simp)),
      Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      residueCard_def, Nat.card_eq_fintype_card]
  have htwo : 1 ≤ residueCard K := le_trans (by norm_num) (two_le_residueCard K)
  rw [Finset.card_univ, hcard_nz, Nat.cast_sub htwo, Nat.cast_one]

end KozyrevWavelets

/-! ### Eigenvalues $\rho_{k, \alpha}$ and the Eigenfunction Equation (Equation (7)) -/

section EigenvaluesAndEigenfunctions

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The eigenvalue $\rho_{k, \alpha}$ of Kozyrev's scale-$k$ wavelets under the regional
Vladimirov--Taibleson operator $\Delta_\Omega^\alpha$ (Section 3, Equation (7)):
$$\rho_{k, \alpha} = c_{1, \alpha}\left(\int_{\Omega \setminus B_K(-N + k)}
  \lvert y \rvert_K^{-\alpha - 1}\,d\mu_K(y) + \mu_K(B_K(-N + k))^{-\alpha}\right).$$ -/
noncomputable def kozyrevEigenvalue [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α : ℝ) (k : ℕ) : ℝ :=
  vtConst K 1 α *
    ((∫ y in TauCeti.valuationBall K (-N) \ TauCeti.valuationBall K (-N + (k : ℤ)),
        (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1) ∂(TauCeti.localAddHaar K)) +
      ((TauCeti.localAddHaar K).real (TauCeti.valuationBall K (-N + (k : ℤ)))) ^ (-α))

/-- Defining formula for `kozyrevEigenvalue`. -/
theorem kozyrevEigenvalue_def [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α : ℝ) (k : ℕ) :
    kozyrevEigenvalue K N α k =
      vtConst K 1 α *
        ((∫ y in TauCeti.valuationBall K (-N) \ TauCeti.valuationBall K (-N + (k : ℤ)),
            (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1) ∂(TauCeti.localAddHaar K)) +
          ((TauCeti.localAddHaar K).real (TauCeti.valuationBall K (-N + (k : ℤ)))) ^ (-α)) := by
  unfold kozyrevEigenvalue
  rfl

private lemma sdiff_valuationBall_eq_biUnion_sphere (N : ℤ) (k : ℕ) :
    TauCeti.valuationBall K (-N) \ TauCeti.valuationBall K (-N + (k : ℤ)) =
      ⋃ j ∈ Finset.range k, TauCeti.valuationSphere K (-N + (j : ℤ)) := by
  ext y
  simp only [Set.mem_sdiff, Finset.mem_range, mem_iUnion, exists_prop]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · simp only [TauCeti.mem_valuationBall_iff, hy, false_or, TauCeti.mem_valuationSphere_iff]
    have hval : TauCeti.normalizedValuationWithZero K y =
        WithZero.exp (TauCeti.normalizedValuation K (Units.mk0 y hy)).toAdd := by
      have h := TauCeti.normalizedValuationWithZero_coe (Units.mk0 y hy)
      rw [Units.val_mk0] at h
      rw [h, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
    rw [hval]
    simp only [WithZero.exp_le_exp, WithZero.exp_inj]
    set v : ℤ := (TauCeti.normalizedValuation K (Units.mk0 y hy)).toAdd
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨j, hj, hv⟩ ↦ by omega⟩
    refine ⟨(v + N).toNat, ?_, ?_⟩
    · have hnonneg : 0 ≤ v + N := by omega
      have hcast : ((v + N).toNat : ℤ) = v + N := Int.toNat_of_nonneg hnonneg
      omega
    · have hnonneg : 0 ≤ v + N := by omega
      have hcast : ((v + N).toNat : ℤ) = v + N := Int.toNat_of_nonneg hnonneg
      omega

private lemma measurableSet_valuationSphere_local' [MeasurableSpace K] [BorelSpace K] (n : ℤ) :
    MeasurableSet (TauCeti.valuationSphere K n) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (measurableSet_valuationBall_local K n).diff (measurableSet_valuationBall_local K (n + 1))

private lemma pairwiseDisjoint_valuationSphere_local :
    Pairwise (Function.onFun Disjoint (TauCeti.valuationSphere K)) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (WithZero.exp_injective (hm.symm.trans hn))

private lemma setIntegral_valuationSphere_rpow' [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α : ℝ) (j : ℕ) :
    (∫ y in TauCeti.valuationSphere K (-N + (j : ℤ)),
      ((TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1)) ∂(TauCeti.localAddHaar K)) =
      ((1 - (residueCard K : ℝ)⁻¹) * (residueCard K : ℝ) ^ (-α * (N : ℝ))) *
        ((residueCard K : ℝ) ^ α) ^ j := by
  set S : Set K := TauCeti.valuationSphere K (-N + (j : ℤ))
  have hS_meas : MeasurableSet S := measurableSet_valuationSphere_local' K _
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans (one_lt_residueCard_real K)
  have hconst_on : EqOn (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1))
      (fun _ : K ↦ ((residueCard K : ℝ) ^ (N - (j : ℤ))) ^ (-α - 1)) S := by
    intro y hy
    rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq] at hy
    have hcast : (TauCeti.normalizedAbsoluteValue K y : ℝ) =
        (residueCard K : ℝ) ^ (N - (j : ℤ)) := by
      rw [hy, show -(-N + (j : ℤ)) = N - (j : ℤ) by ring,
        NNRat.cast_zpow, NNRat.cast_natCast, ← residueCard_def]
    dsimp only
    rw [hcast]
  rw [setIntegral_congr_fun hS_meas hconst_on, setIntegral_const, smul_eq_mul]
  have hmeas_S : (TauCeti.localAddHaar K).real S =
      (1 - (residueCard K : ℝ)⁻¹) * (residueCard K : ℝ) ^ (N - (j : ℤ)) := by
    rw [Measure.real, TauCeti.localAddHaar_valuationSphere,
      show -(-N + (j : ℤ)) = N - (j : ℤ) by ring]
    have hle : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).le)
    have hq_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← ENNReal.coe_natCast,
      ← ENNReal.coe_zpow hq_nn, ENNReal.coe_toReal, NNReal.coe_zpow, NNReal.coe_natCast,
      ← residueCard_def]
  rw [hmeas_S]
  have hrpow1 : ((residueCard K : ℝ) ^ (N - (j : ℤ))) ^ (-α - 1) =
      (residueCard K : ℝ) ^ (((N - (j : ℤ) : ℤ) : ℝ) * (-α - 1)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hq_pos.le]
  have hrpow2 : (residueCard K : ℝ) ^ (N - (j : ℤ)) =
      (residueCard K : ℝ) ^ ((N - (j : ℤ) : ℤ) : ℝ) :=
    (Real.rpow_intCast _ _).symm
  rw [hrpow1, hrpow2, mul_assoc, ← Real.rpow_add hq_pos]
  have hexp_eq : ((N - (j : ℤ) : ℤ) : ℝ) + ((N - (j : ℤ) : ℤ) : ℝ) * (-α - 1) =
      -α * (N : ℝ) + α * (j : ℕ) := by
    push_cast; ring
  rw [hexp_eq, Real.rpow_add hq_pos, Real.rpow_mul hq_pos.le, Real.rpow_mul hq_pos.le,
    Real.rpow_natCast]
  ring

/-- Closed-form geometric evaluation of `kozyrevEigenvalue K N α k` for $\alpha > 0$. -/
theorem kozyrevEigenvalue_eq [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α : ℝ} (hα : 0 < α) (k : ℕ) :
    kozyrevEigenvalue K N α k =
      vtConst K 1 α *
        (((1 - (residueCard K : ℝ)⁻¹) / ((residueCard K : ℝ) ^ α - 1)) *
          ((residueCard K : ℝ) ^ (α * ((-N : ℝ) + (k : ℝ))) -
            (residueCard K : ℝ) ^ (-α * (N : ℝ))) +
          (residueCard K : ℝ) ^ (α * ((-N : ℝ) + (k : ℝ)))) := by
  have hq : (1 : ℝ) < (residueCard K : ℝ) := one_lt_residueCard_real K
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans hq
  have hr_ne : (residueCard K : ℝ) ^ α ≠ 1 := (Real.one_lt_rpow hq hα).ne'
  rw [kozyrevEigenvalue_def]
  congr 1
  have hint_sdiff :
      (∫ y in TauCeti.valuationBall K (-N) \ TauCeti.valuationBall K (-N + (k : ℤ)),
        (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1) ∂(TauCeti.localAddHaar K)) =
      ((1 - (residueCard K : ℝ)⁻¹) / ((residueCard K : ℝ) ^ α - 1)) *
        ((residueCard K : ℝ) ^ (α * ((-N : ℝ) + (k : ℝ))) -
          (residueCard K : ℝ) ^ (-α * (N : ℝ))) := by
    have hint_j (j : ℕ) : IntegrableOn
        (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1))
        (TauCeti.valuationSphere K (-N + (j : ℤ))) (TauCeti.localAddHaar K) := by
      have hfin : TauCeti.localAddHaar K (TauCeti.valuationSphere K (-N + (j : ℤ))) ≠ ⊤ := by
        rw [TauCeti.localAddHaar_valuationSphere]
        exact ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
          (ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _)
      have hconst_on : EqOn (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1))
          (fun _ : K ↦ ((residueCard K : ℝ) ^ (N - (j : ℤ))) ^ (-α - 1))
          (TauCeti.valuationSphere K (-N + (j : ℤ))) := by
        intro y hy
        rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq] at hy
        have hcast : (TauCeti.normalizedAbsoluteValue K y : ℝ) =
            (residueCard K : ℝ) ^ (N - (j : ℤ)) := by
          rw [hy, show -(-N + (j : ℤ)) = N - (j : ℤ) by ring,
            NNRat.cast_zpow, NNRat.cast_natCast, ← residueCard_def]
        dsimp only
        rw [hcast]
      exact (integrableOn_const hfin).congr_fun hconst_on.symm
        (measurableSet_valuationSphere_local' K _)
    have huniv_sp : (⋃ j ∈ Finset.range k, TauCeti.valuationSphere K (-N + (j : ℤ))) =
        ⋃ j : Finset.range k, TauCeti.valuationSphere K (-N + (j.1 : ℤ)) := by
      ext z; simp
    have hint_all : IntegrableOn
        (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1))
        (⋃ j : Finset.range k, TauCeti.valuationSphere K (-N + (j.1 : ℤ)))
        (TauCeti.localAddHaar K) := by
      rw [← huniv_sp]
      exact integrableOn_finset_iUnion.mpr fun j _ ↦ hint_j j
    have h_iUnion := integral_iUnion
      (s := fun j : Finset.range k ↦ TauCeti.valuationSphere K (-N + (j.1 : ℤ)))
      (fun j ↦ measurableSet_valuationSphere_local' K (-N + (j.1 : ℤ)))
      (fun i j hij ↦ pairwiseDisjoint_valuationSphere_local K
        fun heq ↦ hij (Subtype.ext (by omega)))
      hint_all
    rw [sdiff_valuationBall_eq_biUnion_sphere, huniv_sp, h_iUnion, tsum_fintype,
      Finset.sum_coe_sort (Finset.range k)
        (fun j ↦ ∫ y in TauCeti.valuationSphere K (-N + (j : ℤ)),
          (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1) ∂(TauCeti.localAddHaar K))]
    simp_rw [setIntegral_valuationSphere_rpow' K N α]
    rw [← Finset.mul_sum, geom_sum_eq hr_ne, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    have hpow_diff : (residueCard K : ℝ) ^ (-α * (N : ℝ)) *
        ((residueCard K : ℝ) ^ (α * (k : ℝ)) - 1) =
        (residueCard K : ℝ) ^ (α * ((-N : ℝ) + (k : ℝ))) -
          (residueCard K : ℝ) ^ (-α * (N : ℝ)) := by
      rw [mul_sub, mul_one, ← Real.rpow_add hq_pos]
      congr 2; ring
    calc ((1 - (residueCard K : ℝ)⁻¹) * (residueCard K : ℝ) ^ (-α * (N : ℝ))) *
          (((residueCard K : ℝ) ^ (α * (k : ℝ)) - 1) / ((residueCard K : ℝ) ^ α - 1))
      _ = ((1 - (residueCard K : ℝ)⁻¹) / ((residueCard K : ℝ) ^ α - 1)) *
            ((residueCard K : ℝ) ^ (-α * (N : ℝ)) *
              ((residueCard K : ℝ) ^ (α * (k : ℝ)) - 1)) := by ring
      _ = ((1 - (residueCard K : ℝ)⁻¹) / ((residueCard K : ℝ) ^ α - 1)) *
            ((residueCard K : ℝ) ^ (α * ((-N : ℝ) + (k : ℝ))) -
              (residueCard K : ℝ) ^ (-α * (N : ℝ))) := by rw [hpow_diff]
  have hmeas_ball :
      ((TauCeti.localAddHaar K).real (TauCeti.valuationBall K (-N + (k : ℤ)))) ^ (-α) =
        (residueCard K : ℝ) ^ (α * ((-N : ℝ) + (k : ℝ))) := by
    rw [Measure.real, TauCeti.localAddHaar_valuationBall]
    have hq_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq_nn, ENNReal.coe_toReal,
      NNReal.coe_zpow, NNReal.coe_natCast, ← residueCard_def, ← Real.rpow_intCast,
      ← Real.rpow_mul hq_pos.le]
    congr 1; push_cast; ring
  rw [hint_sdiff, hmeas_ball]

/-- Positivity of `kozyrevEigenvalue K N α k` for all $\alpha > 0$, $N \in \mathbb{Z}$, and
$k \in \mathbb{N}$. -/
theorem kozyrevEigenvalue_pos [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α : ℝ} (hα : 0 < α) (k : ℕ) :
    0 < kozyrevEigenvalue K N α k := by
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans (one_lt_residueCard_real K)
  rw [kozyrevEigenvalue_eq K N hα k]
  refine mul_pos (vtConst_pos K le_rfl hα)
    (add_pos_of_nonneg_of_pos ?_ (Real.rpow_pos_of_pos hq_pos _))
  have hq1 : (1 : ℝ) < (residueCard K : ℝ) := one_lt_residueCard_real K
  have hnum1 : 0 < 1 - (residueCard K : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq1)
  have hden1 : 0 < (residueCard K : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow hq1 hα)
  have hexp_le : -α * (N : ℝ) ≤ α * ((-N : ℝ) + (k : ℝ)) := by
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hpow_le : (residueCard K : ℝ) ^ (-α * (N : ℝ)) ≤
      (residueCard K : ℝ) ^ (α * ((-N : ℝ) + (k : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hq1.le hexp_le
  exact mul_nonneg (div_pos hnum1 hden1).le (sub_nonneg.mpr hpow_le)

/-- **Eigenfunction equation for Kozyrev's wavelets** (Section 3, Equation (7)):
for every $\alpha > 0$, $idx = (k, b, a)$, and $x \in \Omega = B_K(-N)$,
$$(\Delta_\Omega^\alpha \psi_{k, b, a})(x) = \rho_{k, \alpha}\,\psi_{k, b, a}(x).$$ -/
theorem localVladimirovTaibleson_kozyrevWavelet [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α : ℝ} (hα : 0 < α) (idx : KozyrevIndex K N)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    localVladimirovTaibleson K N α (kozyrevWavelet K N idx) x =
      (kozyrevEigenvalue K N α idx.1 : ℂ) * kozyrevWavelet K N idx x := by
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  set m : ℤ := -N + (idx.1 : ℤ)
  set B_sub : Set K := (idx.2.1.1 : K) +ᵥ TauCeti.valuationBall K m
  have hB_sub_le : B_sub ⊆ TauCeti.valuationBall K (-N) := by
    rw [← biUnion_ballCosetReps_eq K N idx.1]
    exact subset_iUnion₂_of_subset (i := idx.2.1.1) (j := idx.2.1.2) subset_rfl
  have hB_sub_meas : MeasurableSet B_sub := ((isOpen_valuationBall_local K m).vadd _).measurableSet
  have hB_meas : MeasurableSet (TauCeti.valuationBall K (-N)) :=
    measurableSet_valuationBall_local K (-N)
  have hq : (1 : ℝ) < (residueCard K : ℝ) := one_lt_residueCard_real K
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans hq
  by_cases hxB : x ∈ B_sub
  · have hψ_x : kozyrevWavelet K N idx x =
        (((residueCard K : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
          residueAddChar K idx.2.2
            (IsLocalRing.residue 𝒪[K]
              ⟨((uniformizer K ^ (-m) : Kˣ) : K) * (x - idx.2.1.1),
                (mem_vadd_valuationBall_iff_mul_mem_integer K).mp hxB⟩) :=
      kozyrevWavelet_apply_of_mem K hxB
    let g : 𝓀[K] → ℂ := fun r ↦
      (kozyrevWavelet K N idx x -
        (((residueCard K : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * residueAddChar K idx.2.2 r) /
        (((residueCard K : ℝ) ^ (-m) : ℝ) : ℂ) ^ ((α : ℂ) + 1)
    have hkernel_B_sub : ∀ {y : K}
        (hy : ((uniformizer K ^ (-m) : Kˣ) : K) * (y - idx.2.1.1) ∈ 𝒪[K]),
        (kozyrevWavelet K N idx x - kozyrevWavelet K N idx y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)) =
        g (IsLocalRing.residue 𝒪[K] ⟨_, hy⟩) := by
      intro y hy
      have hyB : y ∈ B_sub := (mem_vadd_valuationBall_iff_mul_mem_integer K).mpr hy
      rw [kozyrevWavelet_apply_of_mem K hyB]
      set r_y := IsLocalRing.residue 𝒪[K] ⟨_, hy⟩
      set r_x := IsLocalRing.residue 𝒪[K]
        ⟨((uniformizer K ^ (-m) : Kˣ) : K) * (x - idx.2.1.1),
          (mem_vadd_valuationBall_iff_mul_mem_integer K).mp hxB⟩
      by_cases hry : r_y = r_x
      · dsimp only [g]
        rw [hψ_x, hry, sub_self, zero_div, zero_div]
      · have hyx_mem : x - y ∈ TauCeti.valuationBall K m := by
          have hxm : x - idx.2.1.1 ∈ TauCeti.valuationBall K m :=
            (mem_vadd_valuationBall_iff K).mp hxB
          have hym : y - idx.2.1.1 ∈ TauCeti.valuationBall K m :=
            (mem_vadd_valuationBall_iff K).mp hyB
          simpa using (TauCeti.valuationBallAddSubgroup K m).sub_mem hxm hym
        have hyx_not : x - y ∉ TauCeti.valuationBall K (m + 1) := fun hmem1 ↦ hry
          (residue_mul_uniformizer_eq_of_sub_mem K
            ((mem_vadd_valuationBall_iff_mul_mem_integer K).mp hxB) hy
            (by simpa using (TauCeti.valuationBallAddSubgroup K (m + 1)).neg_mem hmem1))
        have hxy_sph : x - y ∈ TauCeti.valuationSphere K m := by
          rw [TauCeti.valuationSphere_eq_sdiff]
          exact ⟨hyx_mem, hyx_not⟩
        rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq] at hxy_sph
        have hcast : (TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) =
            (((residueCard K : ℝ) ^ (-m) : ℝ) : ℂ) := by
          rw [hxy_sph, residueCard_def]; push_cast; rfl
        dsimp only [g]
        rw [hcast]
    have hint_B_sub :
        (∫ y in B_sub, ((kozyrevWavelet K N idx x - kozyrevWavelet K N idx y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
          ∂(TauCeti.localAddHaar K)) =
        (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K m) ^ (-α) : ℝ) : ℂ) *
          kozyrevWavelet K N idx x := by
      rw [setIntegral_vadd_valuationBall_residue K idx.2.1.1 m g _ hkernel_B_sub]
      dsimp only [g]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, sum_residueAddChar_eq_zero, mul_zero, sub_zero,
        Finset.card_univ, ← Nat.card_eq_fintype_card, ← residueCard_def]
      have hden : ((((residueCard K : ℝ) ^ (-m) : ℝ) : ℂ) ^ ((α : ℂ) + 1))⁻¹ =
          (((residueCard K : ℝ) ^ ((m : ℝ) * (α + 1)) : ℝ) : ℂ) := by
        have hb_pos : (0 : ℝ) < (residueCard K : ℝ) ^ (-m) := zpow_pos hq_pos (-m)
        have h1 : (((residueCard K : ℝ) ^ (-m) : ℝ) : ℂ) ^ ((α : ℂ) + 1) =
            ((((residueCard K : ℝ) ^ (-m)) ^ (α + 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_cpow hb_pos.le]
        rw [h1, ← Complex.ofReal_inv, ← Real.rpow_neg hb_pos.le, ← Real.rpow_intCast,
          ← Real.rpow_mul hq_pos.le]
        congr 2; push_cast; ring
      have hmeas_m :
          (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K m) ^ (-α) : ℝ) : ℂ) =
            (((residueCard K : ℝ) ^ (α * (m : ℝ)) : ℝ) : ℂ) := by
        rw [Measure.real, TauCeti.localAddHaar_valuationBall]
        have hq_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq_nn, ENNReal.coe_toReal,
          NNReal.coe_zpow, NNReal.coe_natCast, ← residueCard_def, ← Real.rpow_intCast,
          ← Real.rpow_mul hq_pos.le]
        congr 2
        push_cast
        ring
      have hreal_prod :
          (residueCard K : ℝ) ^ (-m - 1) * (residueCard K : ℝ) *
            (residueCard K : ℝ) ^ ((m : ℝ) * (α + 1)) =
            (residueCard K : ℝ) ^ (α * (m : ℝ)) := by
        have h1 : (residueCard K : ℝ) ^ (-m - 1) * (residueCard K : ℝ) =
            (residueCard K : ℝ) ^ (-m) := by
          rw [zpow_sub₀ hq_pos.ne', zpow_one, div_mul_cancel₀ _ hq_pos.ne']
        rw [h1, ← Real.rpow_intCast, ← Real.rpow_add hq_pos]
        congr 1
        push_cast
        ring
      rw [hden, hmeas_m, ← Complex.ofReal_natCast]
      calc (((residueCard K : ℝ) ^ (-m - 1) : ℝ) : ℂ) *
            (((residueCard K : ℝ) : ℂ) * kozyrevWavelet K N idx x *
              (((residueCard K : ℝ) ^ ((m : ℝ) * (α + 1)) : ℝ) : ℂ))
        _ = ((((residueCard K : ℝ) ^ (-m - 1) * (residueCard K : ℝ) *
              (residueCard K : ℝ) ^ ((m : ℝ) * (α + 1)) : ℝ) : ℂ)) *
              kozyrevWavelet K N idx x := by
          push_cast
          ring
        _ = (((residueCard K : ℝ) ^ (α * (m : ℝ)) : ℝ) : ℂ) * kozyrevWavelet K N idx x := by
          rw [hreal_prod]
    have heq_on_diff : EqOn
        (fun y : K ↦ (kozyrevWavelet K N idx x - kozyrevWavelet K N idx y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        (fun y : K ↦ kozyrevWavelet K N idx x *
          (((TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) ^ (-α - 1) : ℝ) : ℂ))
        (TauCeti.valuationBall K (-N) \ B_sub) := by
      intro y hy
      dsimp only
      rw [kozyrevWavelet_apply_of_notMem K hy.2, sub_zero]
      have hyx_ne : y - x ≠ 0 := fun h0 ↦ hy.2 (sub_eq_zero.mp h0 ▸ hxB)
      have hpos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) := by
        exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos hyx_ne
      have habs_symm : (TauCeti.normalizedAbsoluteValue K (x - y) : ℝ) =
          (TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) := by
        rw [show x - y = -(y - x) by ring, normalizedAbsoluteValue_neg_local]
      have hden : ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)) =
          (((TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) ^ (α + 1) : ℝ) : ℂ) := by
        have hcast1 : (TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) =
            ((TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) : ℂ) := by
          exact_mod_cast habs_symm
        rw [hcast1, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_cpow hpos.le]
      rw [hden, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.rpow_neg hpos.le]
      congr 1; congr 1; congr 1; ring
    have hpreimage : (fun z : K ↦ x + z) ⁻¹' (TauCeti.valuationBall K (-N) \ B_sub) =
        TauCeti.valuationBall K (-N) \ TauCeti.valuationBall K m := by
      ext z
      simp only [mem_preimage, Set.mem_sdiff]
      refine and_congr ?_ (not_congr ?_)
      · exact ⟨fun h ↦ by simpa using (TauCeti.valuationBallAddSubgroup K (-N)).sub_mem h hx,
          fun h ↦ (TauCeti.valuationBallAddSubgroup K (-N)).add_mem hx h⟩
      · have hxb_mem : x - idx.2.1.1 ∈ TauCeti.valuationBall K m :=
          (mem_vadd_valuationBall_iff K).mp hxB
        rw [mem_vadd_valuationBall_iff, show x + z - idx.2.1.1 = z + (x - idx.2.1.1) by ring]
        exact ⟨fun h ↦ by simpa using (TauCeti.valuationBallAddSubgroup K m).sub_mem h hxb_mem,
          fun h ↦ (TauCeti.valuationBallAddSubgroup K m).add_mem h hxb_mem⟩
    have hint_diff :
        (∫ y in TauCeti.valuationBall K (-N) \ B_sub,
          ((kozyrevWavelet K N idx x - kozyrevWavelet K N idx y) /
            ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
          ∂(TauCeti.localAddHaar K)) =
        ((∫ z in TauCeti.valuationBall K (-N) \ TauCeti.valuationBall K m,
          (TauCeti.normalizedAbsoluteValue K z : ℝ) ^ (-α - 1) ∂(TauCeti.localAddHaar K) : ℝ) : ℂ) *
          kozyrevWavelet K N idx x := by
      rw [setIntegral_congr_fun (hB_meas.diff hB_sub_meas) heq_on_diff, integral_const_mul,
        mul_comm (kozyrevWavelet K N idx x)]
      congr 1
      have hmp : MeasurePreserving (fun z : K ↦ x + z)
          (TauCeti.localAddHaar K) (TauCeti.localAddHaar K) :=
        measurePreserving_add_left (TauCeti.localAddHaar K) x
      rw [← hpreimage,
        ← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x)
          (fun y : K ↦ (((TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) ^ (-α - 1) : ℝ) : ℂ))
          (TauCeti.valuationBall K (-N) \ B_sub)]
      simp only [add_sub_cancel_left]
      exact integral_ofReal
    have hint_B_int : IntegrableOn
        (fun y : K ↦ (kozyrevWavelet K N idx x - kozyrevWavelet K N idx y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        B_sub (TauCeti.localAddHaar K) := by
      have hint_r (r : 𝓀[K]) : IntegrableOn
          (fun y : K ↦ (kozyrevWavelet K N idx x - kozyrevWavelet K N idx y) /
            ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
          (residueCoset K idx.2.1.1 m r) (TauCeti.localAddHaar K) := by
        have heq_r : EqOn
            (fun y : K ↦ (kozyrevWavelet K N idx x - kozyrevWavelet K N idx y) /
              ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
            (fun _ : K ↦ g r) (residueCoset K idx.2.1.1 m r) := by
          intro y hy
          obtain ⟨hy_int, hres⟩ := (mem_residueCoset_iff K).mp hy
          dsimp only
          rw [hkernel_B_sub hy_int, hres]
        have hfin_r : TauCeti.localAddHaar K (residueCoset K idx.2.1.1 m r) ≠ ⊤ := by
          rw [residueCoset, measure_vadd, TauCeti.localAddHaar_valuationBall]
          exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
            (ENNReal.natCast_ne_top _) _
        exact (integrableOn_const hfin_r).congr_fun heq_r.symm
          ((isOpen_valuationBall_local K (m + 1)).vadd _).measurableSet
      have huniv : (⋃ r ∈ (Finset.univ : Finset 𝓀[K]), residueCoset K idx.2.1.1 m r) =
          ⋃ r : 𝓀[K], residueCoset K idx.2.1.1 m r := by
        ext z; simp
      rw [show B_sub = (idx.2.1.1 : K) +ᵥ TauCeti.valuationBall K m from rfl,
        ← iUnion_residueCoset_eq K idx.2.1.1 m, ← huniv]
      exact integrableOn_finset_iUnion.mpr fun r _ ↦ hint_r r
    have hint_diff_int : IntegrableOn
        (fun y : K ↦ (kozyrevWavelet K N idx x - kozyrevWavelet K N idx y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        (TauCeti.valuationBall K (-N) \ B_sub) (TauCeti.localAddHaar K) := by
      refine IntegrableOn.congr_fun ?_ heq_on_diff.symm (hB_meas.diff hB_sub_meas)
      have hfin_diff : TauCeti.localAddHaar K (TauCeti.valuationBall K (-N) \ B_sub) < ⊤ := by
        refine lt_of_le_of_lt (measure_mono Set.sdiff_subset) ?_
        rw [TauCeti.localAddHaar_valuationBall]
        exact ENNReal.zpow_lt_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
          (ENNReal.natCast_ne_top _) _
      have hbdd : ∀ y ∈ TauCeti.valuationBall K (-N) \ B_sub,
          ‖kozyrevWavelet K N idx x *
            (((TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) ^ (-α - 1) : ℝ) : ℂ)‖ ≤
          ‖kozyrevWavelet K N idx x‖ * (residueCard K : ℝ) ^ (m * (α + 1)) := by
        intro y hy
        have hy_not_m : y - x ∉ TauCeti.valuationBall K m := by
          intro hmem
          have hmem' : (fun z : K ↦ x + z) (y - x) ∈ TauCeti.valuationBall K (-N) \ B_sub := by
            simpa using hy
          rw [← Set.mem_preimage, hpreimage] at hmem'
          exact hmem'.2 hmem
        rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at hy_not_m
        push Not at hy_not_m
        have hy_gt : (residueCard K : ℝ) ^ (-m) <
            (TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) := by
          have h1 := (NNRat.cast_lt (K := ℝ)).mpr hy_not_m
          simpa only [NNRat.cast_zpow, NNRat.cast_natCast, ← residueCard_def] using h1
        have hrpow_le : (TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) ^ (-α - 1) ≤
            ((residueCard K : ℝ) ^ (-m)) ^ (-α - 1) :=
          Real.rpow_le_rpow_of_nonpos (zpow_pos hq_pos (-m)) hy_gt.le (by linarith)
        have hrpow_eq : ((residueCard K : ℝ) ^ (-m)) ^ (-α - 1) =
            (residueCard K : ℝ) ^ (m * (α + 1)) := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hq_pos.le]
          congr 1
          push_cast
          ring
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (Real.rpow_nonneg (NNRat.cast_nonneg _) _)]
        exact mul_le_mul_of_nonneg_left (hrpow_le.trans_eq hrpow_eq) (norm_nonneg _)
      have haes : AEStronglyMeasurable
          (fun y : K ↦ kozyrevWavelet K N idx x *
            (((TauCeti.normalizedAbsoluteValue K (y - x) : ℝ) ^ (-α - 1) : ℝ) : ℂ))
          ((TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K (-N) \ B_sub)) :=
        aestronglyMeasurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            ((continuous_normalizedAbsoluteValue_sub K x).measurable.pow_const
              (-α - 1))).aestronglyMeasurable
      exact IntegrableOn.of_bound hfin_diff haes
        (‖kozyrevWavelet K N idx x‖ * (residueCard K : ℝ) ^ (m * (α + 1)))
        (ae_restrict_of_forall_mem (hB_meas.diff hB_sub_meas) hbdd)
    rw [localVladimirovTaibleson_def, kozyrevEigenvalue_def]
    conv_lhs =>
      rw [← union_sdiff_cancel hB_sub_le,
        setIntegral_union disjoint_sdiff_self_right (hB_meas.diff hB_sub_meas) hint_B_int
          hint_diff_int]
    rw [hint_B_sub, hint_diff, Complex.ofReal_mul, Complex.ofReal_add]
    ring
  · have hψ_x : kozyrevWavelet K N idx x = 0 := kozyrevWavelet_apply_of_notMem K hxB
    have hcompact_B_sub : IsCompact B_sub :=
      (isCompact_valuationBall_local K m).image (continuous_const.add continuous_id)
    have hx_not_m : x - idx.2.1.1 ∉ TauCeti.valuationBall K m :=
      fun hmem ↦ hxB ((mem_vadd_valuationBall_iff K).mpr hmem)
    rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx_not_m
    push Not at hx_not_m
    have hx_gt : (residueCard K : ℝ) ^ (-m) <
        (TauCeti.normalizedAbsoluteValue K (x - idx.2.1.1) : ℝ) := by
      have h1 := (NNRat.cast_lt (K := ℝ)).mpr hx_not_m
      simpa only [NNRat.cast_zpow, NNRat.cast_natCast, ← residueCard_def] using h1
    let C : ℂ := ((TauCeti.normalizedAbsoluteValue K (x - idx.2.1.1) : ℂ) ^ ((α : ℂ) + 1))
    have heq_B_sub : EqOn
        (fun y : K ↦ (kozyrevWavelet K N idx x - kozyrevWavelet K N idx y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        (fun y : K ↦ (-C⁻¹) * kozyrevWavelet K N idx y) B_sub := by
      intro y hy
      have hy_le : (TauCeti.normalizedAbsoluteValue K (y - idx.2.1.1) : ℝ) ≤
          (residueCard K : ℝ) ^ (-m) := by
        have hym := (mem_vadd_valuationBall_iff K).mp hy
        rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at hym
        have h1 := (NNRat.cast_le (K := ℝ)).mpr hym
        simpa only [NNRat.cast_zpow, NNRat.cast_natCast, ← residueCard_def] using h1
      have hxy_abs : (TauCeti.normalizedAbsoluteValue K (x - y) : ℝ) =
          (TauCeti.normalizedAbsoluteValue K (x - idx.2.1.1) : ℝ) := by
        have h1 := supAbsNorm_sub_eq_left_of_lt
          (x := fun _ : Fin 1 ↦ x - idx.2.1.1) (y := fun _ : Fin 1 ↦ y - idx.2.1.1)
          (by simpa [supAbsNorm_one] using hy_le.trans_lt hx_gt)
        simpa [supAbsNorm_one, sub_sub_sub_cancel_right] using h1
      have hden_eq : ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)) = C := by
        dsimp only [C]
        congr 1
        exact_mod_cast hxy_abs
      dsimp only
      rw [hψ_x, zero_sub, hden_eq, div_eq_mul_inv]
      ring
    have heq_diff : EqOn
        (fun y : K ↦ (kozyrevWavelet K N idx x - kozyrevWavelet K N idx y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        0 (TauCeti.valuationBall K (-N) \ B_sub) := by
      intro y hy
      dsimp only
      rw [hψ_x, kozyrevWavelet_apply_of_notMem K hy.2, sub_self, zero_div]
      rfl
    have hint_neg : IntegrableOn (fun y : K ↦ (-C⁻¹) * kozyrevWavelet K N idx y)
        B_sub (TauCeti.localAddHaar K) :=
      ((isLocallyConstant_kozyrevWavelet K N idx).continuous.const_mul
        (-C⁻¹)).continuousOn.integrableOn_compact hcompact_B_sub
    have hzero_tail :
        (∫ y in TauCeti.valuationBall K (-N) \ B_sub, (0 : K → ℂ) y ∂(TauCeti.localAddHaar K)) =
          0 := by simp
    rw [hψ_x, mul_zero, localVladimirovTaibleson_def, ← union_sdiff_cancel hB_sub_le,
      setIntegral_union disjoint_sdiff_self_right (hB_meas.diff hB_sub_meas)
        (hint_neg.congr_fun heq_B_sub.symm hB_sub_meas)
        (integrableOn_zero.congr_fun heq_diff.symm (hB_meas.diff hB_sub_meas)),
      setIntegral_congr_fun hB_sub_meas heq_B_sub, integral_const_mul,
      setIntegral_kozyrevWavelet_support_eq_zero, mul_zero, zero_add,
      setIntegral_congr_fun (hB_meas.diff hB_sub_meas) heq_diff, hzero_tail, mul_zero]

end EigenvaluesAndEigenfunctions

end Papers.arxiv_2606_20567
