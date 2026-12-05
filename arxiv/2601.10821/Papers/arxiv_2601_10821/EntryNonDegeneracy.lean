module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10821.SignedMeasures
public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

import Mathlib.Algebra.CharP.LocalRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entry Non-Degeneracy, Affine Normalization, and Entry Parameters

This module formalizes entry non-degeneracy predicates (`NotIdealCosetSupported`,
`NotSubringCosetSupported`, `NotAffineSubringSupported`), affine $(0, 1)$-normalization, the
$\ell^\infty$-norm and additive convolution of PMFs, and entry parameters $\beta$ and $\alpha$
(`Main_File.tex` §1.1.1, §2.2, §3.1, lines 433–494, 1397–1517, 2099–2103).

## Main declarations

- `NotIdealCosetSupported`, `NotSubringCosetSupported`, `NotAffineSubringSupported`,
  `exists_affine_normalization_zero_one`
- `pmfLinfNorm`, `PMF.addConv` (reused from
  `PaperLib.Combinatorics.Additive.EntropicRuzsaDistance`), `pmfLinComb`
- `residueModPMF`, `maxEntryBound`, `betaParam`, `minNonzeroEntryProb`, `minNonzeroModProb`

## Source correspondence

- `\label{eqn:zeroone}` (lines 433–438, 1500–1517): `exists_affine_normalization_zero_one`.
- Entry parameters $\beta, \alpha$ (lines 468–494, 1397–1410, 2099–2103): `maxEntryBound`,
  `betaParam`, `minNonzeroModProb`.

## Formalization notes

See `Papers/arxiv_2601_10821/README.md` for affine invariance of the non-subring condition
(`NotAffineSubringSupported` vs. `NotSubringCosetSupported`, lines 1503–1505).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2601_10821

section NonDegeneracy
/-- A distribution `μ` on a commutative ring `R` is not supported on a coset of a proper ideal
if no translate `r₀ + I` of any proper ideal `I ≠ ⊤` contains `μ.support`. -/
def NotIdealCosetSupported (R : Type*) [CommRing R] (μ : PMF R) : Prop :=
  ∀ (I : Ideal R), I ≠ ⊤ → ∀ r₀ : R, ¬ (μ.support ⊆ (fun x ↦ r₀ + x) '' (I : Set R))
lemma notIdealCosetSupported_def (R : Type*) [CommRing R] (μ : PMF R) :
    NotIdealCosetSupported R μ =
      ∀ (I : Ideal R), I ≠ ⊤ → ∀ r₀ : R, ¬ (μ.support ⊆ (fun x ↦ r₀ + x) '' (I : Set R)) := rfl
@[simp, grind =] lemma notIdealCosetSupported_iff {R : Type*} [CommRing R] {μ : PMF R} :
    NotIdealCosetSupported R μ ↔
      ∀ (I : Ideal R), I ≠ ⊤ → ∀ r₀ : R, ¬ (μ.support ⊆ (fun x ↦ r₀ + x) '' (I : Set R)) := Iff.rfl
lemma notIdealCosetSupported_iff_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {μ : PMF R} : NotIdealCosetSupported R μ ↔
      ∀ r₀ : R, ¬ (μ.support ⊆ (fun x ↦ r₀ + x) '' (IsLocalRing.maximalIdeal R : Set R)) :=
  ⟨fun h r₀ ↦ h _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top r₀,
    fun h _ hI r₀ hsub ↦ h r₀ (hsub.trans (Set.image_mono (IsLocalRing.le_maximalIdeal hI)))⟩

/-- Over a local ring, `NotIdealCosetSupported` holds iff `μ.support` has two elements with unit
difference. -/
lemma notIdealCosetSupported_iff_exists_isUnit_sub {R : Type*} [CommRing R] [IsLocalRing R]
    {μ : PMF R} :
    NotIdealCosetSupported R μ ↔ ∃ r₀ ∈ μ.support, ∃ r₁ ∈ μ.support, IsUnit (r₁ - r₀) := by
  rw [notIdealCosetSupported_iff_maximalIdeal]; constructor
  · intro h; obtain ⟨r₀, hr₀⟩ := μ.support_nonempty
    obtain ⟨r₁, hr₁, hr₁not⟩ := Set.not_subset.mp (h r₀)
    exact ⟨r₀, hr₀, r₁, hr₁, IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦
      hr₁not ⟨r₁ - r₀, hmem, add_sub_cancel r₀ r₁⟩⟩
  · rintro ⟨r₀, hr₀, r₁, hr₁, hu⟩ r hsub
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := hsub hr₀; obtain ⟨x₁, hx₁, hx₁_eq⟩ := hsub hr₁
    have hdiff : r₁ - r₀ = x₁ - x₀ := by rw [← hx₁_eq, ← hx₀_eq]; ring
    exact (IsLocalRing.notMem_maximalIdeal.mpr hu)
      (hdiff ▸ (IsLocalRing.maximalIdeal R).sub_mem hx₁ hx₀)

lemma NotIdealCosetSupported.exists_mem_support_isUnit_sub {R : Type*} [CommRing R]
    [IsLocalRing R] {μ : PMF R} (h : NotIdealCosetSupported R μ) :
    ∃ r₀ ∈ μ.support, ∃ r₁ ∈ μ.support, IsUnit (r₁ - r₀) :=
  notIdealCosetSupported_iff_exists_isUnit_sub.mp h

/-- A distribution `μ` on a commutative ring `R` is not supported on a coset of a proper subring
if no translate `r₀ + B` of any proper subring `B ≠ ⊤` contains `μ.support`. -/
def NotSubringCosetSupported (R : Type*) [CommRing R] (μ : PMF R) : Prop :=
  ∀ (B : Subring R), B ≠ ⊤ → ∀ r₀ : R, ¬ (μ.support ⊆ (fun x ↦ r₀ + x) '' (B : Set R))
lemma notSubringCosetSupported_def (R : Type*) [CommRing R] (μ : PMF R) :
    NotSubringCosetSupported R μ =
      ∀ (B : Subring R), B ≠ ⊤ → ∀ r₀ : R, ¬ (μ.support ⊆ (fun x ↦ r₀ + x) '' (B : Set R)) := rfl
@[simp, grind =] lemma notSubringCosetSupported_iff {R : Type*} [CommRing R] {μ : PMF R} :
    NotSubringCosetSupported R μ ↔
      ∀ (B : Subring R), B ≠ ⊤ → ∀ r₀ : R,
        ¬ (μ.support ⊆ (fun x ↦ r₀ + x) '' (B : Set R)) := Iff.rfl
lemma NotSubringCosetSupported.closure_support_eq_top {R : Type*} [CommRing R] {μ : PMF R}
    (h : NotSubringCosetSupported R μ) : Subring.closure μ.support = ⊤ := by
  by_contra hne
  exact h (Subring.closure μ.support) hne 0 fun x hx ↦ ⟨x, Subring.subset_closure hx, zero_add x⟩
/-- A distribution `μ` on a commutative ring `R` is not supported on an affine image of a proper
subring if no `(fun b ↦ r₀ + (u : R) * b) '' B` for `B ≠ ⊤`, `r₀ : R`, `u : Rˣ` contains
`μ.support`. -/
def NotAffineSubringSupported (R : Type*) [CommRing R] (μ : PMF R) : Prop :=
  ∀ (B : Subring R), B ≠ ⊤ → ∀ (r₀ : R) (u : Rˣ),
    ¬ (μ.support ⊆ (fun b : R ↦ r₀ + (u : R) * b) '' (B : Set R))
lemma notAffineSubringSupported_def (R : Type*) [CommRing R] (μ : PMF R) :
    NotAffineSubringSupported R μ =
      ∀ (B : Subring R), B ≠ ⊤ → ∀ (r₀ : R) (u : Rˣ),
        ¬ (μ.support ⊆ (fun b : R ↦ r₀ + (u : R) * b) '' (B : Set R)) := rfl
@[simp, grind =] lemma notAffineSubringSupported_iff {R : Type*} [CommRing R] {μ : PMF R} :
    NotAffineSubringSupported R μ ↔
      ∀ (B : Subring R), B ≠ ⊤ → ∀ (r₀ : R) (u : Rˣ),
        ¬ (μ.support ⊆ (fun b : R ↦ r₀ + (u : R) * b) '' (B : Set R)) := Iff.rfl

lemma NotAffineSubringSupported.notSubringCosetSupported {R : Type*} [CommRing R] {μ : PMF R}
    (h : NotAffineSubringSupported R μ) : NotSubringCosetSupported R μ :=
  fun B hB r₀ hsub ↦ h B hB r₀ 1 (hsub.trans (by simp))

lemma notAffineSubringSupported_of_forall_subring_eq_top {R : Type*} [CommRing R]
    (hR : ∀ B : Subring R, B = ⊤) (μ : PMF R) : NotAffineSubringSupported R μ :=
  fun B hB _ _ _ ↦ hB (hR B)

lemma notSubringCosetSupported_of_forall_subring_eq_top {R : Type*} [CommRing R]
    (hR : ∀ B : Subring R, B = ⊤) (μ : PMF R) : NotSubringCosetSupported R μ :=
  (notAffineSubringSupported_of_forall_subring_eq_top hR μ).notSubringCosetSupported

private lemma subring_eq_top_zmod (n : ℕ) (B : Subring (ZMod n)) : B = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ let ⟨k, hk⟩ := ZMod.intCast_surjective x; hk ▸ intCast_mem B k

lemma notAffineSubringSupported_zmod (n : ℕ) (μ : PMF (ZMod n)) :
    NotAffineSubringSupported (ZMod n) μ :=
  notAffineSubringSupported_of_forall_subring_eq_top (subring_eq_top_zmod n) μ

lemma notSubringCosetSupported_zmod (n : ℕ) (μ : PMF (ZMod n)) :
    NotSubringCosetSupported (ZMod n) μ :=
  notSubringCosetSupported_of_forall_subring_eq_top (subring_eq_top_zmod n) μ

private lemma pmf_map_affine_inv {R : Type*} [CommRing R] (μ : PMF R) (u : Rˣ) (r₀ : R) :
    (μ.map fun r ↦ (u : R) * r + r₀).map
        (fun r ↦ ((u⁻¹ : Rˣ) : R) * r + -((u⁻¹ : Rˣ) : R) * r₀) = μ := by
  rw [PMF.map_comp]; convert μ.map_id using 2; ext r; simp [mul_add, ← mul_assoc]

private lemma notIdealCosetSupported_map_affine_mp {R : Type*} [CommRing R] {μ : PMF R}
    (h : NotIdealCosetSupported R μ) (u : Rˣ) (r₀ : R) :
    NotIdealCosetSupported R (μ.map fun r ↦ (u : R) * r + r₀) := by
  intro I hI c hsub; refine h I hI ((u⁻¹ : Rˣ) * (c - r₀)) fun r hr ↦ ?_
  have hmem : (u : R) * r + r₀ ∈ (μ.map fun r ↦ (u : R) * r + r₀).support := by
    rw [PMF.support_map]; exact ⟨r, hr, rfl⟩
  obtain ⟨x, hx, hx_eq⟩ := hsub hmem
  refine ⟨(u⁻¹ : Rˣ) * x, I.mul_mem_left _ hx, ?_⟩
  have hdiff : (u : R) * r = (c - r₀) + x := by
    have h : c + x = (u : R) * r + r₀ := hx_eq
    linear_combination -h
  dsimp only
  rw [← mul_add, ← hdiff]
  simp [← mul_assoc]

/-- Affine transformations `r ↦ u * r + r₀` preserve `NotIdealCosetSupported`. -/
lemma notIdealCosetSupported_map_affine_iff {R : Type*} [CommRing R] {μ : PMF R}
    (u : Rˣ) (r₀ : R) :
    NotIdealCosetSupported R (μ.map fun r ↦ (u : R) * r + r₀) ↔ NotIdealCosetSupported R μ :=
  ⟨fun h ↦ pmf_map_affine_inv μ u r₀ ▸ notIdealCosetSupported_map_affine_mp h u⁻¹ _,
    fun h ↦ notIdealCosetSupported_map_affine_mp h u r₀⟩

lemma NotIdealCosetSupported.map_affine {R : Type*} [CommRing R] {μ : PMF R}
    (h : NotIdealCosetSupported R μ) (u : Rˣ) (r₀ : R) :
    NotIdealCosetSupported R (μ.map fun r ↦ (u : R) * r + r₀) :=
  (notIdealCosetSupported_map_affine_iff u r₀).mpr h

private lemma notAffineSubringSupported_map_affine_mp {R : Type*} [CommRing R] {μ : PMF R}
    (h : NotAffineSubringSupported R μ) (u : Rˣ) (r₀ : R) :
    NotAffineSubringSupported R (μ.map fun r ↦ (u : R) * r + r₀) := by
  intro B hB c v hsub; refine h B hB (((u⁻¹ : Rˣ) : R) * (c - r₀)) (u⁻¹ * v) fun r hr ↦ ?_
  have hmem : (u : R) * r + r₀ ∈ (μ.map fun r ↦ (u : R) * r + r₀).support := by
    rw [PMF.support_map]; exact ⟨r, hr, rfl⟩
  obtain ⟨b, hb, hb_eq⟩ := hsub hmem; refine ⟨b, hb, ?_⟩
  have hdiff : (u : R) * r = (c - r₀) + (v : R) * b := by
    have h : c + (v : R) * b = (u : R) * r + r₀ := hb_eq
    linear_combination -h
  dsimp only; simp only [Units.val_mul]
  rw [mul_assoc ((u⁻¹ : Rˣ) : R) (v : R) b, ← mul_add, ← hdiff]
  simp [← mul_assoc]

/-- Affine transformations `r ↦ u * r + r₀` preserve `NotAffineSubringSupported`. -/
lemma notAffineSubringSupported_map_affine_iff {R : Type*} [CommRing R] {μ : PMF R}
    (u : Rˣ) (r₀ : R) :
    NotAffineSubringSupported R (μ.map fun r ↦ (u : R) * r + r₀) ↔
      NotAffineSubringSupported R μ :=
  ⟨fun h ↦ pmf_map_affine_inv μ u r₀ ▸ notAffineSubringSupported_map_affine_mp h u⁻¹ _,
    fun h ↦ notAffineSubringSupported_map_affine_mp h u r₀⟩

lemma NotAffineSubringSupported.map_affine {R : Type*} [CommRing R] {μ : PMF R}
    (h : NotAffineSubringSupported R μ) (u : Rˣ) (r₀ : R) :
    NotAffineSubringSupported R (μ.map fun r ↦ (u : R) * r + r₀) :=
  (notAffineSubringSupported_map_affine_iff u r₀).mpr h

/-- Over a local ring, any distribution satisfying `NotIdealCosetSupported` and
`NotAffineSubringSupported` admits an affine rescaling `μ'` whose support contains `0` and `1`,
retaining both non-degeneracy properties and generating `R` as a subring. -/
theorem exists_affine_normalization_zero_one {R : Type*} [CommRing R] [IsLocalRing R]
    {μ : PMF R} (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ) :
    ∃ (r₀ : R) (u : Rˣ),
      let μ' := μ.map (fun r ↦ ((u⁻¹ : Rˣ) : R) * (r - r₀))
      0 ∈ μ'.support ∧ 1 ∈ μ'.support ∧
        NotIdealCosetSupported R μ' ∧ NotAffineSubringSupported R μ' ∧
        Subring.closure μ'.support = ⊤ := by
  obtain ⟨r₀, hr₀, r₁, hr₁, hu⟩ := hI.exists_mem_support_isUnit_sub
  let u : Rˣ := hu.unit
  refine ⟨r₀, u, ?_⟩
  have hfun : (fun r : R ↦ ((u⁻¹ : Rˣ) : R) * (r - r₀)) =
      (fun r : R ↦ ((u⁻¹ : Rˣ) : R) * r + -(((u⁻¹ : Rˣ) : R) * r₀)) := funext fun r ↦ by ring
  let μ' := μ.map (fun r ↦ ((u⁻¹ : Rˣ) : R) * (r - r₀))
  have hI' : NotIdealCosetSupported R μ' := by
    dsimp [μ']; rw [hfun]; exact hI.map_affine u⁻¹ (-(((u⁻¹ : Rˣ) : R) * r₀))
  have hB' : NotAffineSubringSupported R μ' := by
    dsimp [μ']; rw [hfun]; exact hB.map_affine u⁻¹ (-(((u⁻¹ : Rˣ) : R) * r₀))
  refine ⟨?_, ?_, hI', hB', hB'.notSubringCosetSupported.closure_support_eq_top⟩
  · exact PMF.support_map _ _ ▸ ⟨r₀, hr₀, by simp⟩
  · exact PMF.support_map _ _ ▸ ⟨r₁, hr₁, by change ((u⁻¹ : Rˣ) : R) * (u : R) = 1; simp⟩

end NonDegeneracy

section LinfAndParams

/-- The $\ell^\infty$-norm $\sup_{x \in X} p(x)$ of a probability mass function `p : PMF X`. -/
noncomputable def pmfLinfNorm {X : Type*} (p : PMF X) : ℝ := sSup (Set.range p.toProbDist)

lemma pmfLinfNorm_def {X : Type*} (p : PMF X) :
    pmfLinfNorm p = sSup (Set.range p.toProbDist) := rfl

lemma bddAbove_range_toProbDist {X : Type*} (p : PMF X) :
    BddAbove (Set.range p.toProbDist) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; rw [PMF.toProbDist_apply, ← ENNReal.toReal_one]
         exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)⟩

lemma le_pmfLinfNorm {X : Type*} (p : PMF X) (x : X) : p.toProbDist x ≤ pmfLinfNorm p :=
  le_csSup (bddAbove_range_toProbDist p) ⟨x, rfl⟩

/-- `pmfLinfNorm p` is strictly positive for every `p : PMF X`. -/
lemma pmfLinfNorm_pos {X : Type*} (p : PMF X) : 0 < pmfLinfNorm p := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  exact (ENNReal.toReal_pos ((p.mem_support_iff x).mp hx) (p.apply_ne_top x)).trans_le
    (le_pmfLinfNorm p x)

lemma pmfLinfNorm_nonneg {X : Type*} (p : PMF X) : 0 ≤ pmfLinfNorm p := (pmfLinfNorm_pos p).le

/-- `pmfLinfNorm p ≤ 1` for every `p : PMF X`. -/
lemma pmfLinfNorm_le_one {X : Type*} (p : PMF X) : pmfLinfNorm p ≤ 1 := by
  obtain ⟨x, _⟩ := p.support_nonempty
  refine csSup_le ⟨p.toProbDist x, ⟨x, rfl⟩⟩ ?_
  rintro _ ⟨y, rfl⟩
  rw [PMF.toProbDist_apply, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one y)

/-- On a finite type, `pmfLinfNorm p` is attained at some point `x : X`. -/
lemma exists_toProbDist_eq_pmfLinfNorm {X : Type*} [Finite X] (p : PMF X) :
    ∃ x : X, p.toProbDist x = pmfLinfNorm p := by
  obtain ⟨x₀, _⟩ := p.support_nonempty
  have hne : (Set.range p.toProbDist).Nonempty := ⟨p.toProbDist x₀, x₀, rfl⟩
  exact hne.csSup_mem (Set.finite_range p.toProbDist)

/-- On a finite type, `pmfLinfNorm p < 1` if and only if no single point carries mass `1`. -/
lemma pmfLinfNorm_lt_one_iff {X : Type*} [Finite X] (p : PMF X) :
    pmfLinfNorm p < 1 ↔ ∀ x : X, p x ≠ 1 := by
  refine ⟨fun hlt x hx ↦ by
    have hle := le_pmfLinfNorm p x
    rw [PMF.toProbDist_apply, hx, ENNReal.toReal_one] at hle; linarith, fun hne ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_toProbDist_eq_pmfLinfNorm p
  rw [← hx, PMF.toProbDist_apply]
  refine lt_of_le_of_ne ((ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)).trans_eq
    ENNReal.toReal_one) fun heq ↦ hne x ?_
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), heq, ENNReal.ofReal_one]

lemma pmf_map_of_injective_apply {X Y : Type*} (p : PMF X) {f : X → Y}
    (hf : Function.Injective f) (x : X) : (p.map f) (f x) = p x := by
  classical
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro a ha; exact ite_eq_right_iff.mpr fun heq ↦ (ha (hf heq.symm)).elim

/-- Pushing forward a PMF along a bijection preserves `pmfLinfNorm`. -/
lemma pmfLinfNorm_map_of_bijective {X Y : Type*} (p : PMF X) {f : X → Y}
    (hf : Function.Bijective f) : pmfLinfNorm (p.map f) = pmfLinfNorm p := by
  have hrange : Set.range (p.map f).toProbDist = Set.range p.toProbDist := by
    ext r; constructor
    · rintro ⟨y, rfl⟩; obtain ⟨x, rfl⟩ := hf.2 y
      exact ⟨x, by simp only [PMF.toProbDist_apply, pmf_map_of_injective_apply p hf.1]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨f x, by simp only [PMF.toProbDist_apply, pmf_map_of_injective_apply p hf.1]⟩
  simp only [pmfLinfNorm_def, hrange]

/-- Additive convolution does not increase the $\ell^\infty$-norm (right factor). -/
lemma pmfLinfNorm_pmfAddConv_le_right {G : Type*} [AddCommGroup G] (p q : PMF G) :
    pmfLinfNorm (PMF.addConv p q) ≤ pmfLinfNorm q := by
  obtain ⟨g₀, _⟩ := (PMF.addConv p q).support_nonempty
  refine csSup_le ⟨(PMF.addConv p q).toProbDist g₀, ⟨g₀, rfl⟩⟩ ?_
  rintro _ ⟨g, rfl⟩; rw [PMF.toProbDist_apply]
  have hle : PMF.addConv p q g ≤ ENNReal.ofReal (pmfLinfNorm q) := by
    rw [PMF.addConv_apply]
    calc ∑' x : G, p x * q (g - x)
        ≤ ∑' x : G, p x * ENNReal.ofReal (pmfLinfNorm q) := tsum_le_tsum fun x ↦
          mul_le_mul_right (by rw [← ENNReal.ofReal_toReal (q.apply_ne_top (g - x))]
                               exact ENNReal.ofReal_le_ofReal (le_pmfLinfNorm q (g - x))) _
      _ = (∑' x : G, p x) * ENNReal.ofReal (pmfLinfNorm q) := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (pmfLinfNorm q) := by simp
  calc (PMF.addConv p q g).toReal ≤ (ENNReal.ofReal (pmfLinfNorm q)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = pmfLinfNorm q := ENNReal.toReal_ofReal (pmfLinfNorm_nonneg q)

/-- Additive convolution does not increase the $\ell^\infty$-norm (left factor). -/
lemma pmfLinfNorm_pmfAddConv_le_left {G : Type*} [AddCommGroup G] (p q : PMF G) :
    pmfLinfNorm (PMF.addConv p q) ≤ pmfLinfNorm p := by
  rw [PMF.addConv_comm]; exact pmfLinfNorm_pmfAddConv_le_right q p

/-- Distribution of the random linear combination `∑ i, v i • m i` for `v` sampled i.i.d.
from `μ`. -/
noncomputable def pmfLinComb {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) : PMF M :=
  (iidVecPMF n μ).map fun v ↦ ∑ i, v i • m i

lemma pmfLinComb_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) :
    pmfLinComb m μ = (iidVecPMF n μ).map (fun v ↦ ∑ i, v i • m i) := rfl

@[simp]
lemma pmfLinComb_zero {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (m : Fin 0 → M) (μ : PMF R) : pmfLinComb m μ = PMF.pure 0 := by
  simp [pmfLinComb_def, iidVecPMF_zero, PMF.pure_map]

/-- Inductive convolution decomposition for `pmfLinComb`. -/
lemma pmfLinComb_succ {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (m : Fin (n + 1) → M) (μ : PMF R) :
    pmfLinComb m μ = PMF.addConv (μ.map (· • m 0)) (pmfLinComb (Fin.tail m) μ) := by
  have hconv : ∀ p q : PMF M, PMF.addConv p q = p.bind fun x ↦ q.map (x + ·) := fun p q ↦ by
    classical
    ext z
    rw [PMF.addConv_def, PMF.map_apply, _root_.tsum_prod', PMF.bind_apply]
    refine tsum_congr fun x ↦ ?_
    rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun y ↦ by rw [PMF.prod_apply]; split_ifs <;> simp
  rw [pmfLinComb_def, iidVecPMF_succ, PMF.map_bind, hconv, PMF.bind_map]
  refine congr_arg _ (funext fun r ↦ ?_); dsimp only [Function.comp_def]
  rw [PMF.map_comp, pmfLinComb_def, PMF.map_comp]
  congr 1; ext v; simp [Fin.sum_univ_succ, Fin.tail]

/-- If `0 ∈ μ.support`, then `0 ∈ (pmfLinComb m μ).support`. -/
lemma zero_mem_support_pmfLinComb {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (m : Fin n → M) {μ : PMF R} (h0 : (0 : R) ∈ μ.support) :
    (0 : M) ∈ (pmfLinComb m μ).support :=
  pmfLinComb_def m μ ▸ PMF.support_map _ _ ▸
    ⟨fun _ ↦ 0, (mem_support_iidVecPMF n μ _).mpr fun _ ↦ h0, by simp⟩

/-- If `0 ∈ μ.support` and `s ∈ μ.support`, then `s • m j ∈ (pmfLinComb m μ).support`. -/
lemma mem_support_pmfLinComb_of_mem_support {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {n : ℕ} (m : Fin n → M) {μ : PMF R} (h0 : (0 : R) ∈ μ.support)
    (j : Fin n) {s : R} (hs : s ∈ μ.support) : s • m j ∈ (pmfLinComb m μ).support := by
  classical
  rw [pmfLinComb_def, PMF.support_map]
  refine ⟨Pi.single j s, (mem_support_iidVecPMF n μ _).mpr fun i ↦ ?_, ?_⟩
  · rcases eq_or_ne i j with rfl | hne <;> simp_all
  · simp [Pi.single_apply, ite_smul]

/-- When `0 ∈ μ.support`, `pmfLinComb m μ` is supported in `π` iff every `s • m j`
(`s ∈ μ.support`) lies in `π`. -/
lemma support_pmfLinComb_subset_addSubgroup_iff {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {n : ℕ} (m : Fin n → M) {μ : PMF R} (h0 : (0 : R) ∈ μ.support)
    (π : AddSubgroup M) :
    (pmfLinComb m μ).support ⊆ (π : Set M) ↔ ∀ j : Fin n, ∀ s ∈ μ.support, s • m j ∈ π := by
  refine ⟨fun h j s hs ↦ h (mem_support_pmfLinComb_of_mem_support m h0 j hs), fun h x hx ↦ ?_⟩
  rw [pmfLinComb_def, PMF.support_map] at hx; obtain ⟨v, hv, rfl⟩ := hx
  exact π.sum_mem fun j _ ↦ h j (v j) ((mem_support_iidVecPMF n μ _).mp hv j)

/-- Invariance of `pmfLinfNorm (pmfLinComb m μ)` under affine rescalings `r ↦ u * r + r₀` of
`μ`. -/
lemma pmfLinfNorm_pmfLinComb_map_affine {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (m : Fin n → M) (μ : PMF R) (u : Rˣ) (r₀ : R) :
    pmfLinfNorm (pmfLinComb m (μ.map fun r ↦ (u : R) * r + r₀)) =
      pmfLinfNorm (pmfLinComb m μ) := by
  have hiid : ∀ k : ℕ, iidVecPMF k (μ.map fun r ↦ (u : R) * r + r₀) =
      (iidVecPMF k μ).map (fun v i ↦ (u : R) * v i + r₀) := by
    intro k; induction k with
    | zero => simp [iidVecPMF_zero, PMF.pure_map, Subsingleton.elim (fun _ : Fin 0 ↦ _) Fin.elim0]
    | succ k ih =>
        rw [iidVecPMF_succ, PMF.bind_map, ih, iidVecPMF_succ, PMF.map_bind]
        refine congr_arg _ (funext fun r ↦ ?_); dsimp only [Function.comp_def]
        rw [PMF.map_comp, PMF.map_comp]; congr 1; ext v i; exact Fin.cases rfl (fun _ ↦ rfl) i
  have hlin : pmfLinComb m (μ.map fun r ↦ (u : R) * r + r₀) =
      (pmfLinComb m μ).map (fun x ↦ (u : R) • x + ∑ i : Fin n, r₀ • m i) := by
    rw [pmfLinComb_def, hiid n, PMF.map_comp, pmfLinComb_def, PMF.map_comp]
    congr 1; ext v
    simp only [Function.comp_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (smul_smul (u : R) (v i) (m i)).symm
  rw [hlin]
  exact pmfLinfNorm_map_of_bijective (pmfLinComb m μ)
    (Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ ((u⁻¹ : Rˣ) : R) • (x - ∑ i, r₀ • m i),
      fun x ↦ by simp [smul_smul],
      fun x ↦ by simp only [smul_sub, smul_smul, Units.mul_inv, one_smul, sub_add_cancel]⟩)

/-- The pushforward of `μ : PMF R` to the residue field `IsLocalRing.ResidueField R`. -/
noncomputable def residueModPMF (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) :
    PMF (IsLocalRing.ResidueField R) := μ.map (IsLocalRing.residue R)
lemma residueModPMF_def (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) :
    residueModPMF R μ = μ.map (IsLocalRing.residue R) := rfl
/-- The entry non-degeneracy parameter `1 - β = max ‖ξ mod m‖_∞ (char(R/m))⁻¹`. -/
noncomputable def maxEntryBound (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) : ℝ :=
  max (pmfLinfNorm (residueModPMF R μ)) ((ringChar (IsLocalRing.ResidueField R) : ℝ)⁻¹)
lemma maxEntryBound_def (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) :
    maxEntryBound R μ =
      max (pmfLinfNorm (residueModPMF R μ)) ((ringChar (IsLocalRing.ResidueField R) : ℝ)⁻¹) := rfl
/-- The entry non-degeneracy gap `β = 1 - maxEntryBound R μ`. -/
noncomputable def betaParam (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) : ℝ :=
  1 - maxEntryBound R μ
lemma betaParam_def (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) :
    betaParam R μ = 1 - maxEntryBound R μ := rfl
lemma maxEntryBound_pos (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) :
    0 < maxEntryBound R μ := lt_max_of_lt_left (pmfLinfNorm_pos _)
/-- When `R` is a finite local ring and `μ` satisfies `NotIdealCosetSupported`,
`maxEntryBound R μ < 1`. -/
lemma maxEntryBound_lt_one {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) : maxEntryBound R μ < 1 := by
  have hres_fin : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  have hp : (ringChar (IsLocalRing.ResidueField R)).Prime :=
    CharP.prime_ringChar (IsLocalRing.ResidueField R)
  have hchar_lt : (ringChar (IsLocalRing.ResidueField R) : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hnorm_lt : pmfLinfNorm (residueModPMF R μ) < 1 := by
    rw [pmfLinfNorm_lt_one_iff]; intro x hx
    obtain ⟨r₀, hr₀, r₁, hr₁, hu⟩ := hI.exists_mem_support_isUnit_sub
    have hsupp : (residueModPMF R μ).support = {x} := (PMF.apply_eq_one_iff _ x).mp hx
    have hmem : ∀ r ∈ μ.support, IsLocalRing.residue R r = x := fun r hr ↦ by
      have : IsLocalRing.residue R r ∈ (residueModPMF R μ).support :=
        residueModPMF_def R μ ▸ PMF.support_map _ _ ▸ ⟨r, hr, rfl⟩
      simpa [hsupp] using this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit (r₁ - r₀)).mpr hu
      (by rw [map_sub, hmem r₁ hr₁, hmem r₀ hr₀, sub_self])
  exact max_lt hnorm_lt hchar_lt
lemma betaParam_pos {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) : 0 < betaParam R μ := sub_pos.mpr (maxEntryBound_lt_one hI)
lemma maxEntryBound_map_affine {R : Type*} [CommRing R] [IsLocalRing R] (μ : PMF R)
    (u : Rˣ) (r₀ : R) :
    maxEntryBound R (μ.map fun r ↦ (u : R) * r + r₀) = maxEntryBound R μ := by
  rw [maxEntryBound_def, maxEntryBound_def, residueModPMF_def, residueModPMF_def, PMF.map_comp]
  have hcomp : (IsLocalRing.residue R ∘ fun r : R ↦ (u : R) * r + r₀) =
      (fun x ↦ IsLocalRing.residue R (u : R) * x + IsLocalRing.residue R r₀) ∘
        IsLocalRing.residue R := funext fun r ↦ by simp
  rw [hcomp, ← PMF.map_comp]
  have hu : IsLocalRing.residue R (u : R) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (u : R)).mpr u.isUnit
  rw [pmfLinfNorm_map_of_bijective _ (Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ (IsLocalRing.residue R (u : R))⁻¹ * (x - IsLocalRing.residue R r₀),
      fun x ↦ by simp [hu], fun x ↦ by simp [mul_sub, hu]⟩)]
lemma betaParam_map_affine {R : Type*} [CommRing R] [IsLocalRing R] (μ : PMF R)
    (u : Rˣ) (r₀ : R) :
    betaParam R (μ.map fun r ↦ (u : R) * r + r₀) = betaParam R μ := by
  rw [betaParam_def, betaParam_def, maxEntryBound_map_affine]
/-- The minimal nonzero point probability of a distribution `μ` on a finite type `R`. -/
noncomputable def minNonzeroEntryProb {R : Type*} (μ : PMF R) : ℝ :=
  sInf (μ.toProbDist '' μ.support)
lemma minNonzeroEntryProb_def {R : Type*} (μ : PMF R) :
    minNonzeroEntryProb μ = sInf (μ.toProbDist '' μ.support) := rfl
lemma minNonzeroEntryProb_le {R : Type*} [Finite R] (μ : PMF R) {r : R} (hr : r ∈ μ.support) :
    minNonzeroEntryProb μ ≤ μ.toProbDist r := csInf_le ((Set.toFinite _).bddBelow) ⟨r, hr, rfl⟩
lemma minNonzeroEntryProb_pos {R : Type*} [Finite R] (μ : PMF R) :
    0 < minNonzeroEntryProb μ := by
  obtain ⟨r₀, hr₀⟩ := μ.support_nonempty
  have hne : (μ.toProbDist '' μ.support).Nonempty := ⟨μ.toProbDist r₀, r₀, hr₀, rfl⟩
  obtain ⟨r, hr, hr_eq⟩ := hne.csInf_mem (Set.toFinite _)
  exact (ENNReal.toReal_pos ((μ.mem_support_iff r).mp hr) (μ.apply_ne_top r)).trans_eq hr_eq
lemma minNonzeroEntryProb_le_one {R : Type*} [Finite R] (μ : PMF R) :
    minNonzeroEntryProb μ ≤ 1 := by
  obtain ⟨r₀, hr₀⟩ := μ.support_nonempty
  exact (minNonzeroEntryProb_le μ hr₀).trans (by
    rw [PMF.toProbDist_apply, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one r₀))
lemma minNonzeroEntryProb_map_of_bijective {R S : Type*} (μ : PMF R)
    {f : R → S} (hf : Function.Bijective f) :
    minNonzeroEntryProb (μ.map f) = minNonzeroEntryProb μ := by
  have himg : (μ.map f).toProbDist '' (μ.map f).support = μ.toProbDist '' μ.support := by
    ext p; constructor
    · rintro ⟨y, hy, rfl⟩; obtain ⟨x, rfl⟩ := hf.2 y
      rw [PMF.support_map] at hy; obtain ⟨x', hx', hx'eq⟩ := hy; obtain rfl := hf.1 hx'eq
      exact ⟨x', hx', by simp only [PMF.toProbDist_apply, pmf_map_of_injective_apply μ hf.1]⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨f x, ?_, by simp only [PMF.toProbDist_apply, pmf_map_of_injective_apply μ hf.1]⟩
      rw [PMF.support_map]; exact ⟨x, hx, rfl⟩
  simp only [minNonzeroEntryProb_def, himg]
lemma minNonzeroEntryProb_map_affine {R : Type*} [CommRing R] (μ : PMF R)
    (u : Rˣ) (r₀ : R) :
    minNonzeroEntryProb (μ.map fun r ↦ (u : R) * r + r₀) = minNonzeroEntryProb μ :=
  minNonzeroEntryProb_map_of_bijective μ (Function.bijective_iff_has_inverse.mpr
    ⟨fun r ↦ ((u⁻¹ : Rˣ) : R) * (r - r₀), fun r ↦ by simp [← mul_assoc], fun r ↦ by simp⟩)

/-- The minimal nonzero coset probability `α` of `μ` modulo `Module.annihilator R M`. -/
noncomputable def minNonzeroModProb (R M : Type*) [CommRing R] [Finite R] [AddCommGroup M]
    [Module R M] (μ : PMF R) : ℝ :=
  have : Finite (R ⧸ Module.annihilator R M) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  minNonzeroEntryProb (μ.map (Ideal.Quotient.mk (Module.annihilator R M)))

lemma minNonzeroModProb_def (R M : Type*) [CommRing R] [Finite R] [AddCommGroup M] [Module R M]
    (μ : PMF R) :
    let _ : Finite (R ⧸ Module.annihilator R M) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    minNonzeroModProb R M μ =
      minNonzeroEntryProb (μ.map (Ideal.Quotient.mk (Module.annihilator R M))) := rfl

lemma minNonzeroModProb_pos (R M : Type*) [CommRing R] [Finite R] [AddCommGroup M] [Module R M]
    (μ : PMF R) : 0 < minNonzeroModProb R M μ := by
  have : Finite (R ⧸ Module.annihilator R M) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  exact minNonzeroEntryProb_pos _

lemma minNonzeroModProb_le_one (R M : Type*) [CommRing R] [Finite R] [AddCommGroup M]
    [Module R M] (μ : PMF R) : minNonzeroModProb R M μ ≤ 1 := by
  have : Finite (R ⧸ Module.annihilator R M) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  exact minNonzeroEntryProb_le_one _

lemma minNonzeroModProb_le (R M : Type*) [CommRing R] [Finite R] [AddCommGroup M] [Module R M]
    (μ : PMF R) {q : R ⧸ Module.annihilator R M}
    (hq : q ∈ (μ.map (Ideal.Quotient.mk (Module.annihilator R M))).support) :
    minNonzeroModProb R M μ ≤
      (μ.map (Ideal.Quotient.mk (Module.annihilator R M))).toProbDist q := by
  have : Finite (R ⧸ Module.annihilator R M) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  exact minNonzeroEntryProb_le _ hq

lemma minNonzeroModProb_map_affine {R M : Type*} [CommRing R] [Finite R] [AddCommGroup M]
    [Module R M] (μ : PMF R) (u : Rˣ) (r₀ : R) :
    minNonzeroModProb R M (μ.map fun r ↦ (u : R) * r + r₀) = minNonzeroModProb R M μ := by
  have : Finite (R ⧸ Module.annihilator R M) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  rw [minNonzeroModProb_def, minNonzeroModProb_def, PMF.map_comp]
  let π := Ideal.Quotient.mk (Module.annihilator R M); let uq := Units.map π.toMonoidHom u
  have hcomp : (π ∘ fun r : R ↦ (u : R) * r + r₀) = (fun q ↦ (uq : _) * q + π r₀) ∘ π :=
    funext fun r ↦ by simp [π, uq]
  rw [hcomp, ← PMF.map_comp]
  exact minNonzeroEntryProb_map_of_bijective _ (Function.bijective_iff_has_inverse.mpr
    ⟨fun q ↦ ((uq⁻¹ : _) : _) * (q - π r₀), fun q ↦ by simp [← mul_assoc],
      fun q ↦ by simp [mul_sub, ← mul_assoc]⟩)

end LinfAndParams

end Papers.arxiv_2601_10821
