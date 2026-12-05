module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaspars Balodis, "An Optimal Separation
   Between Certificate Complexity and Approximate Degree", arXiv:2608.30351,
   https://arxiv.org/abs/2608.30351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Computability.QueryComplexity.Relations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query complexity foundations and parameter conventions

Core definitions from Section 2.1 (`sec:measures`) and parameter conventions from Section 3.1
(`sec:prior-construction`) of `arXiv:2608.30351`, built directly on the canonical carriers
`Cslib.BitString`, `Cslib.BooleanFunction`, `Cslib.QueryComplexity.PartialAssignment`,
`Cslib.QueryComplexity.certificateComplexity`, `Cslib.QueryComplexity.certificateComplexityFor`,
and `Cslib.QueryComplexity.approxDegree`.

## Main definitions

* `PartialBooleanFunction`: partial Boolean functions `{0, 1}ⁿ → {0, 1, *}`
  (`BitString n → Option Bool`).
* `sigmaCertificateComplexityAt`, `sigmaCertificateComplexity`, `oneSidedCertificateComplexity`,
  `partialCertificateComplexity`, `coCertificateComplexityAt`: `Σ`-certificate complexity `C_Σ`,
  one-sided certificate complexity `C_b`, total certificate complexity `C(f)`, and co-certificate
  complexity `C_{\bar b}(f, x)`.
* `IsUnambiguousOneCover`, `unambiguousOneCertificateComplexity`: width-`k` unambiguous DNFs and
  unambiguous `1`-certificate complexity `UC₁(g)`.
* `partialApproxDegree`: `ε`-approximate degree for partial Boolean functions.
* `paramN`, `paramM0`, `paramM`, `paramL`: power-of-two construction parameters `n = 2^ℓ`,
  `M₀ = n^{(ℓ+1)/(ℓ+2)}`, `M = ⌊M₀⌋`, and `L = ℓ n`.

## Main results

* `ceiling_certificateComplexity_le`: the universal quartic upper bound `C(g) ≤ 36 · adeg(g)⁴`
  (`eq:ceiling`), combining Nisan's bound and Nisan–Szegedy from `CslibFrontier`.
* `certificateComplexityFor_false_le_unambiguousOneCertificateComplexity_sq`: the universal
  quadratic conversion `C₀(g) ≤ UC₁(g)²` (and sharper `UC₁(g) (UC₁(g) + 1) / 2`).
* `oneSidedCertificateComplexity_ofTotal`, `partialCertificateComplexity_ofTotal`,
  `partialApproxDegree_ofTotal`: exact compatibility with `Cslib` total-function measures.
* `paramM_ge_half_paramN`, `paramM_lt_paramN`, `tendsto_paramM_div_paramN`: parameter bounds and
  asymptotic `M / n → 1/2`.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2608_30351

open Cslib Cslib.BitString Cslib.QueryComplexity Finset Filter

/-! ### Universal quartic ceiling (`eq:ceiling`) -/

/-- The classical quartic upper bound `C(g) ≤ 36 · adeg(g)⁴` (`eq:ceiling`), combining Nisan's
`C(g) ≤ bs(g)²` with the Nisan–Szegedy bound `bs(g) ≤ 6 · adeg(g)²`. -/
theorem ceiling_certificateComplexity_le {n : ℕ} (g : BooleanFunction n) :
    certificateComplexity g ≤ 36 * approxDegree (1 / 3) g ^ 4 := by
  have h1 : certificateComplexity g ≤ blockSensitivity g ^ 2 :=
    certificateComplexity_le_blockSensitivity_sq g
  have h2 : blockSensitivity g ≤ 6 * approxDegree (1 / 3) g ^ 2 :=
    blockSensitivity_le_six_mul_approxDegree_sq g
  calc certificateComplexity g
      ≤ blockSensitivity g ^ 2 := h1
    _ ≤ (6 * approxDegree (1 / 3) g ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 36 * approxDegree (1 / 3) g ^ 4 := by ring

/-! ### Partial Boolean functions and certificate complexities (`sec:measures`) -/

/-- A (possibly partial) Boolean function `f : {0, 1}ⁿ → {0, 1, *}`, where `some false` is `0`,
`some true` is `1`, and `none` is `*`. -/
abbrev PartialBooleanFunction (n : ℕ) : Type := BitString n → Option Bool

/-- Embed a total Boolean function as a partial Boolean function taking values in `{0, 1}`. -/
@[expose] def ofTotal {n : ℕ} (g : BooleanFunction n) : PartialBooleanFunction n :=
  fun x ↦ some (g x)

/-- A partial assignment `ρ` is an `O`-certificate for `f` at `x` when `ρ` agrees with `x` and
every completion `x'` of `ρ` satisfies `f x' ∈ O`. -/
def IsSigmaCertificate {n : ℕ} (f : PartialBooleanFunction n) (O : Set (Option Bool))
    (x : BitString n) (ρ : PartialAssignment n) : Prop :=
  Agrees ρ x ∧ ∀ x', Agrees ρ x' → f x' ∈ O

/-- Equivalent characterization of `IsSigmaCertificate` in terms of coordinate sets `S`. -/
def IsSigmaCertSet {n : ℕ} (f : PartialBooleanFunction n) (O : Set (Option Bool))
    (x : BitString n) (S : Finset (Fin n)) : Prop :=
  ∀ x', (∀ i ∈ S, x' i = x i) → f x' ∈ O

/-- Unfolding characterization of `IsSigmaCertSet`. -/
theorem isSigmaCertSet_iff {n : ℕ} {f : PartialBooleanFunction n} {O : Set (Option Bool)}
    {x : BitString n} {S : Finset (Fin n)} :
    IsSigmaCertSet f O x S ↔ ∀ x', (∀ i ∈ S, x' i = x i) → f x' ∈ O :=
  Iff.rfl

/-- A partial assignment consistent with `x` is an `O`-certificate iff its support is an
`O`-certificate coordinate set. -/
theorem isSigmaCertificate_iff_isSigmaCertSet {n : ℕ} {f : PartialBooleanFunction n}
    {O : Set (Option Bool)} {x : BitString n} {ρ : PartialAssignment n} (hρ : Agrees ρ x) :
    IsSigmaCertificate f O x ρ ↔ IsSigmaCertSet f O x (support ρ) := by
  constructor
  · intro h x' hx'
    apply h.2
    rw [eq_restrict_support hρ]
    exact agrees_restrict_iff.mpr hx'
  · intro h
    refine ⟨hρ, fun x' hx' ↦ h x' fun i hi ↦ ?_⟩
    rw [eq_restrict_support hρ] at hx'
    exact agrees_restrict_iff.mp hx' i hi

/-- The `O`-certificate complexity `C_O(f, x)` of `f` at `x`: the minimum size of an
`O`-certificate for `x` (when `f x ∈ O`). -/
noncomputable def sigmaCertificateComplexityAt {n : ℕ} (f : PartialBooleanFunction n)
    (O : Set (Option Bool)) (x : BitString n) : ℕ :=
  sInf {k | ∃ ρ : PartialAssignment n, IsSigmaCertificate f O x ρ ∧ size ρ = k}

/-- Upper-bound rule for `C_O(f, x)` using a partial assignment. -/
theorem sigmaCertificateComplexityAt_le {n : ℕ} {f : PartialBooleanFunction n}
    {O : Set (Option Bool)} {x : BitString n} {ρ : PartialAssignment n}
    (hρ : IsSigmaCertificate f O x ρ) :
    sigmaCertificateComplexityAt f O x ≤ size ρ :=
  Nat.sInf_le ⟨ρ, hρ, rfl⟩

/-- Upper-bound rule for `C_O(f, x)` using a coordinate set `S`. -/
theorem sigmaCertificateComplexityAt_le_of_set {n : ℕ} {f : PartialBooleanFunction n}
    {O : Set (Option Bool)} {x : BitString n} {S : Finset (Fin n)}
    (hS : IsSigmaCertSet f O x S) :
    sigmaCertificateComplexityAt f O x ≤ S.card := by
  have hcert : IsSigmaCertificate f O x (restrict x S) :=
    ⟨agrees_restrict_iff.mpr fun _ _ ↦ rfl, fun x' hx' ↦ hS x' (agrees_restrict_iff.mp hx')⟩
  have hle := sigmaCertificateComplexityAt_le hcert
  simpa [size, support_restrict] using hle

/-- Lower-bound rule for `C_O(f, x)` when `f x ∈ O`. -/
theorem le_sigmaCertificateComplexityAt {n : ℕ} {f : PartialBooleanFunction n}
    {O : Set (Option Bool)} {x : BitString n} (hx : f x ∈ O) {k : ℕ}
    (hk : ∀ ρ : PartialAssignment n, IsSigmaCertificate f O x ρ → k ≤ size ρ) :
    k ≤ sigmaCertificateComplexityAt f O x := by
  refine le_csInf ?_ ?_
  · refine ⟨n, ofBitString x, ⟨agrees_ofBitString_iff.mpr rfl, fun x' hx' ↦ ?_⟩,
      size_ofBitString x⟩
    rwa [agrees_ofBitString_iff.mp hx']
  · rintro _ ⟨ρ, hρ, rfl⟩
    exact hk ρ hρ

/-- Lower-bound rule for `C_O(f, x)` in terms of coordinate sets. -/
theorem le_sigmaCertificateComplexityAt_of_set {n : ℕ} {f : PartialBooleanFunction n}
    {O : Set (Option Bool)} {x : BitString n} (hx : f x ∈ O) {k : ℕ}
    (hk : ∀ S : Finset (Fin n), IsSigmaCertSet f O x S → k ≤ S.card) :
    k ≤ sigmaCertificateComplexityAt f O x := by
  refine le_sigmaCertificateComplexityAt hx fun ρ hρ ↦ ?_
  exact hk (support ρ) ((isSigmaCertificate_iff_isSigmaCertSet hρ.1).mp hρ)

/-- The `O`-certificate complexity `C_O(f) := max_{x ∈ f⁻¹(O)} C_O(f, x)`, with `max ∅ = 0`. -/
noncomputable def sigmaCertificateComplexity {n : ℕ} (f : PartialBooleanFunction n)
    (O : Set (Option Bool)) : ℕ := by
  classical
  exact (Finset.univ.filter fun x ↦ f x ∈ O).sup (sigmaCertificateComplexityAt f O)

/-- One-sided `b`-certificate complexity `C_b(f) := C_{b}(f)`. -/
noncomputable def oneSidedCertificateComplexity {n : ℕ} (f : PartialBooleanFunction n)
    (b : Bool) : ℕ :=
  sigmaCertificateComplexity f {some b}

/-- Total certificate complexity `C(f) := max (C_0(f)) (C_1(f))`. -/
noncomputable def partialCertificateComplexity {n : ℕ} (f : PartialBooleanFunction n) : ℕ :=
  max (oneSidedCertificateComplexity f false) (oneSidedCertificateComplexity f true)

/-- Co-certificate complexity `C_{\bar b}(f, x)`: the minimum size of a partial assignment
consistent with `x` ruling out output `b`. -/
noncomputable def coCertificateComplexityAt {n : ℕ} (f : PartialBooleanFunction n)
    (b : Bool) (x : BitString n) : ℕ :=
  sigmaCertificateComplexityAt f {v | v ≠ some b} x

/-- Upper-bound rule for `C_b(f)`. -/
theorem oneSidedCertificateComplexity_le {n : ℕ} {f : PartialBooleanFunction n} {b : Bool} {k : ℕ}
    (h : ∀ x, f x = some b → sigmaCertificateComplexityAt f {some b} x ≤ k) :
    oneSidedCertificateComplexity f b ≤ k := by
  classical
  unfold oneSidedCertificateComplexity sigmaCertificateComplexity
  refine Finset.sup_le fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hx
  exact h x hx

/-- Lower-bound rule for `C_b(f)` via a single `b`-input. -/
theorem le_oneSidedCertificateComplexity {n : ℕ} {f : PartialBooleanFunction n} {b : Bool}
    {x : BitString n} (hx : f x = some b) :
    sigmaCertificateComplexityAt f {some b} x ≤ oneSidedCertificateComplexity f b := by
  classical
  unfold oneSidedCertificateComplexity sigmaCertificateComplexity
  refine Finset.le_sup (f := sigmaCertificateComplexityAt f {some b}) ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff]
  exact hx

/-- Lower-bound rule for `C(f)` via a single `b`-input. -/
theorem le_partialCertificateComplexity {n : ℕ} {f : PartialBooleanFunction n} {b : Bool}
    {x : BitString n} (hx : f x = some b) :
    sigmaCertificateComplexityAt f {some b} x ≤ partialCertificateComplexity f := by
  cases b
  · exact (le_oneSidedCertificateComplexity hx).trans (le_max_left _ _)
  · exact (le_oneSidedCertificateComplexity hx).trans (le_max_right _ _)

/-- Upper-bound rule for `C(f)` from bounds on `C_0(f)` and `C_1(f)`. -/
theorem partialCertificateComplexity_le {n : ℕ} {f : PartialBooleanFunction n} {k : ℕ}
    (h0 : oneSidedCertificateComplexity f false ≤ k)
    (h1 : oneSidedCertificateComplexity f true ≤ k) :
    partialCertificateComplexity f ≤ k :=
  max_le h0 h1

/-- Lower-bound rule for `C_{\bar b}(f, x)` at a `*`-input `x`: every partial assignment consistent
with `x` of size `< k` has a completion with value `some b`. -/
theorem le_coCertificateComplexityAt {n : ℕ} {f : PartialBooleanFunction n} {b : Bool}
    {x : BitString n} (hx : f x = none) {k : ℕ}
    (h : ∀ ρ : PartialAssignment n, Agrees ρ x → size ρ < k →
      ∃ x', Agrees ρ x' ∧ f x' = some b) :
    k ≤ coCertificateComplexityAt f b x := by
  refine le_sigmaCertificateComplexityAt (by simp [hx]) fun ρ hρ ↦ ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨x', hx', hfx'⟩ := h ρ hρ.1 hlt
  exact hρ.2 x' hx' hfx'

/-- If `size ρ < C_{\bar b}(f, x)` and `ρ` agrees with `x`, then `ρ` has a completion with value
`some b`. -/
theorem exists_completion_of_lt_coCertificateComplexityAt {n : ℕ} {f : PartialBooleanFunction n}
    {b : Bool} {x : BitString n} {ρ : PartialAssignment n} (hρ : Agrees ρ x)
    (hsize : size ρ < coCertificateComplexityAt f b x) :
    ∃ x', Agrees ρ x' ∧ f x' = some b := by
  by_contra hno
  push Not at hno
  have hcert : IsSigmaCertificate f {v | v ≠ some b} x ρ := ⟨hρ, fun x' hx' ↦ hno x' hx'⟩
  have hle := sigmaCertificateComplexityAt_le hcert
  exact not_lt_of_ge hle hsize

/-- For a total Boolean function `g`, `C_{g x}(ofTotal g, x) = C(g, x)`. -/
theorem sigmaCertificateComplexityAt_ofTotal {n : ℕ} (g : BooleanFunction n) (x : BitString n) :
    sigmaCertificateComplexityAt (ofTotal g) {some (g x)} x = certificateComplexityAt g x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq g x
    rw [← hSc]
    exact sigmaCertificateComplexityAt_le_of_set fun x' hx' ↦ by simp [ofTotal, hS x' hx']
  · refine le_sigmaCertificateComplexityAt_of_set (by simp [ofTotal]) fun S hS ↦ ?_
    exact certificateComplexityAt_le fun x' hx' ↦ Option.some.inj (hS x' hx')

/-- For a total Boolean function `g`, `C_b(ofTotal g) = certificateComplexityFor g b`. -/
theorem oneSidedCertificateComplexity_ofTotal {n : ℕ} (g : BooleanFunction n) (b : Bool) :
    oneSidedCertificateComplexity (ofTotal g) b = certificateComplexityFor g b := by
  classical
  unfold oneSidedCertificateComplexity sigmaCertificateComplexity certificateComplexityFor
  refine Finset.sup_congr ?_ fun x hx ↦ ?_
  · ext x
    simp [ofTotal]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [← hx]
    exact sigmaCertificateComplexityAt_ofTotal g x

/-- For a total Boolean function `g`, `C(ofTotal g) = certificateComplexity g`. -/
theorem partialCertificateComplexity_ofTotal {n : ℕ} (g : BooleanFunction n) :
    partialCertificateComplexity (ofTotal g) = certificateComplexity g := by
  rw [partialCertificateComplexity, oneSidedCertificateComplexity_ofTotal,
    oneSidedCertificateComplexity_ofTotal]
  refine le_antisymm
    (max_le (certificateComplexityFor_le_certificateComplexity g false)
      (certificateComplexityFor_le_certificateComplexity g true)) ?_
  refine Finset.sup_le fun x _ ↦ ?_
  cases h : g x
  · exact (certificateComplexityAt_le_certificateComplexityFor h).trans (le_max_left _ _)
  · exact (certificateComplexityAt_le_certificateComplexityFor h).trans (le_max_right _ _)

/-! ### Unambiguous `1`-certificate complexity `UC₁` and universal `C₀ ≤ UC₁²` -/

/-- A family `U` of partial assignments is a width-`k` unambiguous DNF (unambiguous `1`-certificate
cover) for `g` when every `ρ ∈ U` has size `≤ k`, forces `g = true`, and every `1`-input agrees
with a unique `ρ ∈ U`. -/
def IsUnambiguousOneCover {n : ℕ} (g : BooleanFunction n) (k : ℕ)
    (U : Finset (PartialAssignment n)) : Prop :=
  (∀ ρ ∈ U, size ρ ≤ k ∧ Forces g ρ true) ∧
  (∀ x : BitString n, g x = true → ∃! ρ, ρ ∈ U ∧ Agrees ρ x)

/-- Characterization of `IsUnambiguousOneCover`. -/
theorem isUnambiguousOneCover_iff {n : ℕ} {g : BooleanFunction n} {k : ℕ}
    {U : Finset (PartialAssignment n)} :
    IsUnambiguousOneCover g k U ↔
      (∀ ρ ∈ U, size ρ ≤ k ∧ Forces g ρ true) ∧
      (∀ x : BitString n, g x = true → ∃! ρ, ρ ∈ U ∧ Agrees ρ x) :=
  Iff.rfl

/-- Every Boolean function admits an unambiguous width-`n` cover by full assignments. -/
theorem exists_isUnambiguousOneCover {n : ℕ} (g : BooleanFunction n) :
    ∃ U : Finset (PartialAssignment n), IsUnambiguousOneCover g n U := by
  classical
  refine ⟨(Finset.univ.filter fun x : BitString n ↦ g x = true).image ofBitString, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hρ
    have hgx : g x = true := (Finset.mem_filter.mp hx).2
    refine ⟨(size_ofBitString x).le, fun y hy ↦ ?_⟩
    rw [agrees_ofBitString_iff.mp hy, hgx]
  · intro x hx
    refine ⟨ofBitString x, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
      rfl⟩, agrees_ofBitString_iff.mpr rfl⟩, ?_⟩
    rintro ρ ⟨hρ, hAx⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hρ
    rw [agrees_ofBitString_iff.mp hAx]

/-- Unambiguous `1`-certificate complexity `UC₁(g)`: the least `k` for which `g⁻¹(1)` admits a
width-`k` unambiguous DNF. -/
noncomputable def unambiguousOneCertificateComplexity {n : ℕ} (g : BooleanFunction n) : ℕ :=
  sInf {k | ∃ U : Finset (PartialAssignment n), IsUnambiguousOneCover g k U}

/-- Upper-bound rule for `UC₁(g)`. -/
theorem unambiguousOneCertificateComplexity_le {n : ℕ} {g : BooleanFunction n} {k : ℕ}
    {U : Finset (PartialAssignment n)} (hU : IsUnambiguousOneCover g k U) :
    unambiguousOneCertificateComplexity g ≤ k :=
  Nat.sInf_le ⟨U, hU⟩

/-- Attainment of `UC₁(g)`. -/
theorem exists_isUnambiguousOneCover_eq {n : ℕ} (g : BooleanFunction n) :
    ∃ U : Finset (PartialAssignment n),
      IsUnambiguousOneCover g (unambiguousOneCertificateComplexity g) U :=
  Nat.sInf_mem (⟨n, exists_isUnambiguousOneCover g⟩ :
    {k | ∃ U : Finset (PartialAssignment n), IsUnambiguousOneCover g k U}.Nonempty)

/-- Helper: two distinct partial assignments in an unambiguous cover cannot agree on all shared
coordinates (otherwise they admit a common completion). -/
private theorem exists_conflict_of_ne_in_unambiguous {n k : ℕ} {g : BooleanFunction n}
    {U : Finset (PartialAssignment n)} (hU : IsUnambiguousOneCover g k U)
    {ρ₁ ρ₂ : PartialAssignment n} (h₁ : ρ₁ ∈ U) (h₂ : ρ₂ ∈ U) (hne : ρ₁ ≠ ρ₂) :
    ∃ i b₁ b₂, ρ₁ i = some b₁ ∧ ρ₂ i = some b₂ ∧ b₁ ≠ b₂ := by
  by_contra hno
  push Not at hno
  let x : BitString n := fun i ↦
    match ρ₁ i, ρ₂ i with
    | some b, _ => b
    | none, some b => b
    | none, none => false
  have hAx₁ : Agrees ρ₁ x := fun i b hb ↦ by simp [x, hb]
  have hAx₂ : Agrees ρ₂ x := fun i b hb ↦ by
    cases h1 : ρ₁ i with
    | none => simp [x, h1, hb]
    | some b₁ =>
      have heq : b₁ = b := hno i b₁ b h1 hb
      simp [x, h1, heq]
  have hgx : g x = true := (hU.1 ρ₁ h₁).2 x hAx₁
  obtain ⟨ρ₀, _, huniq⟩ := hU.2 x hgx
  exact hne ((huniq ρ₁ ⟨h₁, hAx₁⟩).trans (huniq ρ₂ ⟨h₂, hAx₂⟩).symm)

/-- The union of a maximal family of pairwise disjoint minimal sensitive blocks is a certificate. -/
private theorem isCertificate_biUnion_of_maximal_blocks {n : ℕ} {g : BooleanFunction n}
    {x : BitString n} {F : Finset (Block n)}
    (hF : IsSensitiveFamily g x F) (hmin : ∀ B ∈ F, IsMinimalSensitiveBlock g x B)
    (hmax : ∀ G : Finset (Block n), IsSensitiveFamily g x G →
      (∀ B ∈ G, IsMinimalSensitiveBlock g x B) → #G ≤ #F) :
    IsCertificate g x (F.biUnion id) := by
  intro y hy
  by_contra hne
  have hB : IsSensitiveBlock g x ({i | y i ≠ x i} : Finset (Fin n)) := by
    change g (flipBlock _ x) ≠ g x
    rwa [flipBlock_filter_ne]
  obtain ⟨C, hCsub, hC⟩ := hB.exists_isMinimalSensitiveBlock_subset
  have hdisj (B) (hBF : B ∈ F) : Disjoint C B := Finset.disjoint_left.2 fun i hiC hiB ↦
    (Finset.mem_filter.1 (hCsub hiC)).2 (hy i (Finset.mem_biUnion.2 ⟨B, hBF, hiB⟩))
  have hCF : C ∉ F := fun hCF ↦ by
    obtain ⟨_, hi⟩ := hC.1.nonempty
    exact Finset.disjoint_left.1 (hdisj C hCF) hi hi
  have := hmax _ (hF.insert hC.1 hdisj) fun B hB ↦
    (Finset.mem_insert.1 hB).elim (· ▸ hC) (hmin B)
  rw [Finset.card_insert_of_notMem hCF] at this
  omega

/-- Universal quadratic conversion `2 · C₀(g) ≤ UC₁(g) · (UC₁(g) + 1)` (strengthening Fact 1 of
Ben-David–Göös–Jain–Kothari, `C₀(g) ≤ UC₁(g)²`). -/
theorem two_mul_certificateComplexityFor_false_le_unambiguousOne {n : ℕ} (g : BooleanFunction n) :
    2 * certificateComplexityFor g false ≤
      unambiguousOneCertificateComplexity g * (unambiguousOneCertificateComplexity g + 1) := by
  classical
  set k := unambiguousOneCertificateComplexity g
  obtain ⟨U, hU⟩ := exists_isUnambiguousOneCover_eq g
  have hpt : ∀ x : BitString n, g x = false → 2 * certificateComplexityAt g x ≤ k * (k + 1) := by
    intro x hx
    obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image
      ((sensitiveFamilies g x).filter fun F ↦ ∀ B ∈ F, IsMinimalSensitiveBlock g x B)
      Finset.card
      ⟨∅, Finset.mem_filter.2 ⟨mem_sensitiveFamilies.2 ⟨by simp, by simp⟩, by simp⟩⟩
    obtain ⟨hFs, hFmin⟩ := Finset.mem_filter.1 hF
    rw [mem_sensitiveFamilies] at hFs
    have hcert := isCertificate_biUnion_of_maximal_blocks hFs hFmin fun G hG hGmin ↦
      hmax G (Finset.mem_filter.2 ⟨mem_sensitiveFamilies.2 hG, hGmin⟩)
    have hCle : certificateComplexityAt g x ≤ ∑ B ∈ F, #B :=
      (certificateComplexityAt_le hcert).trans Finset.card_biUnion_le
    -- Associate each minimal sensitive block `B ∈ F` with its unique accepting `1`-certificate.
    have hEx : ∀ B : Block n, B ∈ F → ∃ ρ ∈ U, Agrees ρ (flipBlock B x) := fun B hB ↦ by
      have hflip : g (flipBlock B x) = true := by
        have hne : g (flipBlock B x) ≠ g x := hFs.1 B hB
        rw [hx] at hne
        cases hval : g (flipBlock B x)
        · exact absurd hval hne
        · rfl
      obtain ⟨ρ, hρ, _⟩ := hU.2 (flipBlock B x) hflip
      exact ⟨ρ, hρ⟩
    choose T hTU hTA using fun B (hB : B ∈ F) ↦ hEx B hB
    -- Minimality of `B` forces `B ⊆ support (T B hB)`.
    have hBsub : ∀ B (hB : B ∈ F), B ⊆ support (T B hB) := by
      intro B hB u hu
      by_contra hu'
      have hnone : T B hB u = none := by
        rw [mem_support, Option.isSome_iff_ne_none, not_not] at hu'
        exact hu'
      have hAerase : Agrees (T B hB) (flipBlock (B.erase u) x) := by
        intro i b hib
        have hiu : i ≠ u := fun heq ↦ by rw [heq, hnone] at hib; cases hib
        have hval := hTA B hB i b hib
        rw [flipBlock_erase hu, Function.update_of_ne hiu]
        exact hval
      have htrue : g (flipBlock (B.erase u) x) = true := (hU.1 _ (hTU B hB)).2 _ hAerase
      have hsens : IsSensitiveBlock g x (B.erase u) := by
        change g (flipBlock (B.erase u) x) ≠ g x
        rw [htrue, hx]
        decide
      exact (hFmin B hB).not_isSensitiveBlock_erase hu hsens
    -- Distinct blocks `B₁ ≠ B₂` have distinct certificates `T B₁ ≠ T B₂`.
    have hTne : ∀ B₁ (h₁ : B₁ ∈ F) B₂ (h₂ : B₂ ∈ F), B₁ ≠ B₂ → T B₁ h₁ ≠ T B₂ h₂ := by
      intro B₁ h₁ B₂ h₂ hne heq
      obtain ⟨u, hu⟩ := (hFs.1 B₁ h₁).nonempty
      have hu_sup : u ∈ support (T B₁ h₁) := hBsub B₁ h₁ hu
      rw [mem_support, Option.isSome_iff_exists] at hu_sup
      obtain ⟨b, hb⟩ := hu_sup
      have hb1 : (!x u) = b := by
        have h1 := hTA B₁ h₁ u b hb
        rw [flipBlock_apply_of_mem hu] at h1
        exact h1
      have hu2 : u ∉ B₂ := Finset.disjoint_left.1 (hFs.2 h₁ h₂ hne) hu
      have hb2 : x u = b := by
        have h2 := hTA B₂ h₂ u b (heq ▸ hb)
        rw [flipBlock_apply_of_notMem hu2] at h2
        exact h2
      rw [← hb2] at hb1
      cases hx' : x u <;> simp [hx'] at hb1
    -- For distinct `B₁, B₂ ∈ F`, either `T B₁` reads inside `B₂` or `T B₂` reads inside `B₁`.
    have hhit : ∀ B₁ (h₁ : B₁ ∈ F) B₂ (h₂ : B₂ ∈ F), B₁ ≠ B₂ →
        ((support (T B₁ h₁) \ B₁) ∩ B₂).Nonempty ∨
        ((support (T B₂ h₂) \ B₂) ∩ B₁).Nonempty := by
      intro B₁ h₁ B₂ h₂ hne
      obtain ⟨i, b₁, b₂, hi₁, hi₂, hbne⟩ :=
        exists_conflict_of_ne_in_unambiguous hU (hTU B₁ h₁) (hTU B₂ h₂) (hTne B₁ h₁ B₂ h₂ hne)
      have hv₁ := hTA B₁ h₁ i b₁ hi₁
      have hv₂ := hTA B₂ h₂ i b₂ hi₂
      have hdisj : Disjoint B₁ B₂ := hFs.2 h₁ h₂ hne
      by_cases hiB₁ : i ∈ B₁
      · right
        have hiB₂ : i ∉ B₂ := Finset.disjoint_left.1 hdisj hiB₁
        exact ⟨i, Finset.mem_inter.2 ⟨Finset.mem_sdiff.2
          ⟨mem_support.2 (by simp [hi₂]), hiB₂⟩, hiB₁⟩⟩
      · by_cases hiB₂ : i ∈ B₂
        · left
          exact ⟨i, Finset.mem_inter.2 ⟨Finset.mem_sdiff.2
            ⟨mem_support.2 (by simp [hi₁]), hiB₁⟩, hiB₂⟩⟩
        · exfalso
          rw [flipBlock_apply_of_notMem hiB₁] at hv₁
          rw [flipBlock_apply_of_notMem hiB₂] at hv₂
          exact hbne (hv₁.symm.trans hv₂)
    -- Double-count ordered pairs `(B₁, B₂)` with `B₁ ≠ B₂`.
    let deg : Block n → ℕ := fun B ↦
      if hB : B ∈ F then
        #(F.filter fun B' ↦ B' ≠ B ∧ ((support (T B hB) \ B) ∩ B').Nonempty)
      else 0
    have hdeg_le : ∀ B (hB : B ∈ F), deg B ≤ k - #B := by
      intro B hB
      simp only [deg, hB, ↓reduceDIte]
      set R := support (T B hB) \ B
      set G := F.filter fun B' ↦ B' ≠ B ∧ (R ∩ B').Nonempty
      have hcard_le : #G ≤ #R := by
        have h1 : #G ≤ #(G.biUnion fun B' ↦ R ∩ B') := by
          refine Finset.card_le_card_biUnion ?_ ?_
          · intro P hP Q hQ hPQ
            have hPF : P ∈ F := (Finset.mem_filter.1 hP).1
            have hQF : Q ∈ F := (Finset.mem_filter.1 hQ).1
            exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
              (hFs.2 hPF hQF hPQ)
          · intro B' hB'
            exact (Finset.mem_filter.1 hB').2.2
        have h2 : #(G.biUnion fun B' ↦ R ∩ B') ≤ #R :=
          Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ ↦ Finset.inter_subset_left)
        exact h1.trans h2
      have hRcard : #R = size (T B hB) - #B := by
        simp only [R, size, Finset.card_sdiff_of_subset (hBsub B hB)]
      have hTsize : size (T B hB) ≤ k := (hU.1 _ (hTU B hB)).1
      omega
    -- Every ordered pair `(B₁, B₂)` with `B₁ ≠ B₂` contributes to `deg B₁` or `deg B₂`,
    -- hence `2 * ∑ deg B ≥ #F * (#F - 1)`.
    have hsum_deg : #F * (#F - 1) ≤ 2 * ∑ B ∈ F, deg B := by
      let P := (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2
      let P₁ := P.filter fun p ↦ ∃ h : p.1 ∈ F, ((support (T p.1 h) \ p.1) ∩ p.2).Nonempty
      let P₂ := P.filter fun p ↦ ∃ h : p.2 ∈ F, ((support (T p.2 h) \ p.2) ∩ p.1).Nonempty
      have hPcard : #P = #F * (#F - 1) := by
        have hdiag : #P + #F = #(F ×ˢ F) := by
          have hdisj : Disjoint P (F.image fun B ↦ (B, B)) := by
            rw [Finset.disjoint_left]
            intro p hp hq
            obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hq
            exact (Finset.mem_filter.1 hp).2 rfl
          have hunion : P ∪ F.image (fun B ↦ (B, B)) = F ×ˢ F := by
            ext ⟨a, b⟩
            simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
              Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro (⟨h, _⟩ | ⟨c, hc, rfl, rfl⟩)
              · exact h
              · exact ⟨hc, hc⟩
            · rintro ⟨ha, hb⟩
              by_cases hab : a = b
              · right; exact ⟨a, ha, rfl, hab⟩
              · left; exact ⟨⟨ha, hb⟩, hab⟩
          have hcard_diag : #(F.image fun B ↦ (B, B)) = #F :=
            Finset.card_image_of_injective F fun a b h ↦ (Prod.mk.inj h).1
          rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_diag]
        rw [Finset.card_product] at hdiag
        generalize #F = m at hdiag ⊢
        cases m with
        | zero => omega
        | succ m' =>
          have hsq : (m' + 1) * (m' + 1) = (m' + 1) * m' + (m' + 1) := by ring
          simp only [Nat.add_sub_cancel]
          omega
      have hcov : P ⊆ P₁ ∪ P₂ := by
        intro p hp
        obtain ⟨hpF, hne⟩ := Finset.mem_filter.1 hp
        obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hpF
        rw [Finset.mem_union]
        rcases hhit p.1 h₁ p.2 h₂ hne with hl | hr
        · left; exact Finset.mem_filter.2 ⟨hp, h₁, hl⟩
        · right; exact Finset.mem_filter.2 ⟨hp, h₂, hr⟩
      have hP₁ : #P₁ = ∑ B ∈ F, deg B := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := F) fun p hp ↦
          (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        simp only [deg, hB, ↓reduceDIte]
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp₁, hpB⟩ := Finset.mem_filter.1 hp
          obtain ⟨hpP, h1, hne⟩ := Finset.mem_filter.1 hp₁
          obtain ⟨hpF, hne'⟩ := Finset.mem_filter.1 hpP
          subst hpB
          exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 hpF).2, hne'.symm, hne⟩
        · intro p₁ hp₁ p₂ hp₂ h2
          exact Prod.ext ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm) h2
        · intro B' hB'
          obtain ⟨hB'F, hne', hne⟩ := Finset.mem_filter.1 hB'
          refine ⟨(B, B'), ?_, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hB, hB'F⟩, hne'.symm⟩, hB, hne⟩, rfl⟩
      have hP₂ : #P₂ = #P₁ := by
        refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hP, h2, hne⟩ := Finset.mem_filter.1 hp
          obtain ⟨hF', hne'⟩ := Finset.mem_filter.1 hP
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨(Finset.mem_product.1 hF').2, (Finset.mem_product.1 hF').1⟩,
              hne'.symm⟩, h2, hne⟩
        · intro p₁ _ p₂ _ h
          exact Prod.swap_injective h
        · intro p hp
          obtain ⟨hP, h1, hne⟩ := Finset.mem_filter.1 hp
          obtain ⟨hF', hne'⟩ := Finset.mem_filter.1 hP
          refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨(Finset.mem_product.1 hF').2, (Finset.mem_product.1 hF').1⟩,
              hne'.symm⟩, h1, hne⟩
      have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le P₁ P₂)
      omega
    have hsum_add : ∑ B ∈ F, deg B + ∑ B ∈ F, #B ≤ #F * k := by
      rw [← Finset.sum_add_distrib]
      calc ∑ B ∈ F, (deg B + #B)
          ≤ ∑ _B ∈ F, k := by
            refine Finset.sum_le_sum fun B hB ↦ ?_
            have h1 := hdeg_le B hB
            have h2 : #B ≤ k := (Finset.card_le_card (hBsub B hB)).trans (hU.1 _ (hTU B hB)).1
            omega
        _ = #F * k := by simp
    set m := #F
    set S := ∑ B ∈ F, #B
    have hineq : 2 * S + m * (m - 1) ≤ 2 * (m * k) := by omega
    -- Use `(m - k)(m - k - 1) ≥ 0` in `ℤ` to conclude `2 * S ≤ k * (k + 1)`.
    have hZ : (2 * S : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1) := by
      have hm_sub : (m : ℤ) * ((m : ℤ) - 1) = ((m * (m - 1) : ℕ) : ℤ) := by
        cases m with
        | zero => simp
        | succ m' => push_cast; ring
      have h1 : (2 * S : ℤ) + (m : ℤ) * ((m : ℤ) - 1) ≤ 2 * (m : ℤ) * (k : ℤ) := by
        rw [hm_sub]
        have hnat : 2 * S + m * (m - 1) ≤ 2 * m * k := by
          rw [Nat.mul_assoc]; exact hineq
        have hcast : ((2 * S + m * (m - 1) : ℕ) : ℤ) ≤ ((2 * m * k : ℕ) : ℤ) := by
          exact_mod_cast hnat
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
        have hcast2 : ((2 * m * k : ℕ) : ℤ) = 2 * (m : ℤ) * (k : ℤ) := by push_cast; ring
        linarith
      have hconsec : (0 : ℤ) ≤ ((m : ℤ) - (k : ℤ)) * ((m : ℤ) - (k : ℤ) - 1) := by
        rcases le_or_gt (m : ℤ) (k : ℤ) with hmk | hmk
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
    have hNat : 2 * S ≤ k * (k + 1) := by exact_mod_cast hZ
    omega
  unfold certificateComplexityFor
  rcases (Finset.univ.filter fun x ↦ g x = false).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup _ hne (certificateComplexityAt g)
    rw [hsup]
    exact hpt x (Finset.mem_filter.mp hx).2

/-- Universal quadratic conversion `C₀(g) ≤ UC₁(g)²` (Fact 1 of Ben-David–Göös–Jain–Kothari). -/
theorem certificateComplexityFor_false_le_unambiguousOneCertificateComplexity_sq {n : ℕ}
    (g : BooleanFunction n) :
    certificateComplexityFor g false ≤ unambiguousOneCertificateComplexity g ^ 2 := by
  have h := two_mul_certificateComplexityFor_false_le_unambiguousOne g
  generalize unambiguousOneCertificateComplexity g = k at h ⊢
  cases k with
  | zero => simp at h; omega
  | succ k' =>
    have : (k' + 1) * (k' + 1 + 1) ≤ 2 * (k' + 1) ^ 2 := by nlinarith
    omega

/-! ### Partial approximate degree (`sec:measures`) -/

/-- The `ε`-approximate degree of a partial Boolean function `f`: the least degree of a real
function on the cube approximating `f` within `ε` on all defined (`0`/`1`) inputs, with no
boundedness requirement on `*`-inputs. -/
noncomputable def partialApproxDegree {n : ℕ} (ε : ℝ≥0) (f : PartialBooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, ∀ x b, f x = some b → |p x - bitVal ℝ b| ≤ ε}

/-- For a total Boolean function `g`, `partialApproxDegree ε (ofTotal g) = approxDegree ε g`. -/
theorem partialApproxDegree_ofTotal {n : ℕ} (ε : ℝ≥0) (g : BooleanFunction n) :
    partialApproxDegree ε (ofTotal g) = approxDegree ε g := by
  unfold partialApproxDegree approxDegree ofTotal
  congr 1
  ext D
  simp

/-! ### Construction parameters (`sec:prior-construction`) -/

/-- Power-of-two matrix dimension `n = 2^ℓ`. -/
abbrev paramN (ℓ : ℕ) : ℕ := 2 ^ ℓ

/-- Real row-set size threshold `M₀ = n^{(ℓ+1)/(ℓ+2)}`. -/
@[expose] noncomputable def paramM0 (ℓ : ℕ) : ℝ :=
  (paramN ℓ : ℝ) ^ (((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2))

/-- Integer row-list length `M = ⌊M₀⌋`. -/
noncomputable def paramM (ℓ : ℕ) : ℕ := Nat.floor (paramM0 ℓ)

/-- Surviving-pairs cap `L = ℓ · n`. -/
@[expose] def paramL (ℓ : ℕ) : ℕ := ℓ * paramN ℓ

/-- Exact identity `M₀ = 2^{ℓ - 1} · 2^{2 / (ℓ + 2)}` for `ℓ ≥ 1`. -/
theorem paramM0_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    paramM0 ℓ = (2 ^ (ℓ - 1) : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / ((ℓ : ℝ) + 2)) := by
  have hpos : (0 : ℝ) < 2 := by norm_num
  have hden : ((ℓ : ℝ) + 2) ≠ 0 := by positivity
  have hexp : (ℓ : ℝ) * (((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2)) =
      ((ℓ - 1 : ℕ) : ℝ) + (2 : ℝ) / ((ℓ : ℝ) + 2) := by
    rw [Nat.cast_sub hℓ, Nat.cast_one]
    field_simp
    ring
  unfold paramM0 paramN
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_mul hpos.le,
    hexp, Real.rpow_add hpos, Real.rpow_natCast]

/-- Lower bound `paramN ℓ / 2 ≤ paramM ℓ` for `ℓ ≥ 1`. -/
theorem half_paramN_le_paramM {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : paramN ℓ / 2 ≤ paramM ℓ := by
  have h1 : (2 ^ (ℓ - 1) : ℝ) ≤ paramM0 ℓ := by
    rw [paramM0_eq hℓ]
    have hgt : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) / ((ℓ : ℝ) + 2)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith [show (0 : ℝ) ≤ (2 ^ (ℓ - 1) : ℝ) by positivity]
  have hdiv : paramN ℓ / 2 = 2 ^ (ℓ - 1) := by
    unfold paramN
    cases ℓ with
    | zero => omega
    | succ k => simp [pow_succ]
  rw [hdiv]
  exact Nat.le_floor (by exact_mod_cast h1)

/-- Positivity `1 ≤ paramM ℓ` for `ℓ ≥ 1`. -/
theorem one_le_paramM {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 ≤ paramM ℓ := by
  have h := half_paramN_le_paramM hℓ
  have hpow : 2 ≤ paramN ℓ := by
    unfold paramN
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  omega

/-- Strict upper bound `paramM0 ℓ < paramN ℓ` for `ℓ ≥ 1`. -/
theorem paramM0_lt_paramN {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : paramM0 ℓ < paramN ℓ := by
  rw [paramM0_eq hℓ]
  have hlt : (2 : ℝ) ^ ((2 : ℝ) / ((ℓ : ℝ) + 2)) < (2 : ℝ) ^ (1 : ℝ) := by
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  rw [Real.rpow_one] at hlt
  have hpow : (2 ^ (ℓ - 1) : ℝ) * 2 = (paramN ℓ : ℝ) := by
    unfold paramN
    cases ℓ with
    | zero => omega
    | succ k => push_cast [pow_succ]; ring
  nlinarith [show (0 : ℝ) < (2 ^ (ℓ - 1) : ℝ) by positivity]

/-- Strict upper bound `paramM ℓ < paramN ℓ` for `ℓ ≥ 1`. -/
theorem paramM_lt_paramN {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : paramM ℓ < paramN ℓ := by
  have h0 : 0 ≤ paramM0 ℓ := by
    unfold paramM0
    positivity
  have hle : (paramM ℓ : ℝ) ≤ paramM0 ℓ := Nat.floor_le h0
  have hlt : (paramM ℓ : ℝ) < paramN ℓ := hle.trans_lt (paramM0_lt_paramN hℓ)
  exact_mod_cast hlt

/-- Basic floor inequality `(paramM ℓ : ℝ) ≤ paramM0 ℓ`. -/
theorem paramM_le_paramM0 (ℓ : ℕ) : (paramM ℓ : ℝ) ≤ paramM0 ℓ :=
  Nat.floor_le (by unfold paramM0; positivity)

/-- Basic floor upper bound `paramM0 ℓ < (paramM ℓ : ℝ) + 1`. -/
theorem paramM0_lt_paramM_add_one (ℓ : ℕ) : paramM0 ℓ < (paramM ℓ : ℝ) + 1 :=
  Nat.lt_floor_add_one (paramM0 ℓ)

/-- Asymptotic ratio `M / n → 1/2` as `ℓ → ∞` (`M = (1/2 + o(1)) n`). -/
theorem tendsto_paramM_div_paramN :
    Tendsto (fun ℓ ↦ (paramM ℓ : ℝ) / (paramN ℓ : ℝ)) atTop (nhds (1 / 2)) := by
  have hM0 : Tendsto (fun ℓ ↦ paramM0 ℓ / (paramN ℓ : ℝ)) atTop (nhds (1 / 2)) := by
    have hfrac : Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) / ((ℓ : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow : Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) ^ ((2 : ℝ) / ((ℓ : ℝ) + 2))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).rpow hfrac (Or.inl (by norm_num))
    have hmul : Tendsto (fun ℓ : ℕ ↦ (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / ((ℓ : ℝ) + 2)))
        atTop (nhds (1 / 2)) := by
      simpa using hpow.const_mul (1 / 2 : ℝ)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    rw [paramM0_eq hℓ]
    have hpowN : (paramN ℓ : ℝ) = 2 * (2 ^ (ℓ - 1) : ℝ) := by
      unfold paramN
      cases ℓ with
      | zero => omega
      | succ k => push_cast [pow_succ]; ring
    have hpos : (2 ^ (ℓ - 1) : ℝ) ≠ 0 := by positivity
    rw [hpowN]
    field_simp
  have hinv : Tendsto (fun ℓ ↦ (1 : ℝ) / (paramN ℓ : ℝ)) atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hlin : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun ℓ ↦ ?_) hlin
    have : ℓ ≤ 2 ^ ℓ := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast this
  have hlow : Tendsto (fun ℓ ↦ paramM0 ℓ / (paramN ℓ : ℝ) - 1 / (paramN ℓ : ℝ))
      atTop (nhds (1 / 2)) := by
    simpa using hM0.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hM0 ?_ ?_
  · filter_upwards with ℓ
    have hpos : (0 : ℝ) < (paramN ℓ : ℝ) := by unfold paramN; positivity
    have hlt := paramM0_lt_paramM_add_one ℓ
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  · filter_upwards with ℓ
    have hpos : (0 : ℝ) < (paramN ℓ : ℝ) := by unfold paramN; positivity
    exact div_le_div_of_nonneg_right (paramM_le_paramM0 ℓ) hpos.le

end Papers.arxiv_2608_30351
