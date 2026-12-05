module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayaki Kudo, Yuto Nogata, "Cyclotomic
   Numbers of Order $q-1$ over $\mathbb{F}_{q^r}$", arXiv:2604.25461,
   https://arxiv.org/abs/2604.25461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.MulChar.DavenportHasse
public import Mathlib.NumberTheory.AddCharacter.Trace
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2604_25461.Defs

import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.RingTheory.Trace.Defs

/-!
# Character Sums, Gauss Sums, Jacobi Sums, and Exact Cyclotomic Formula

Additive and multiplicative character preliminaries, Gauss and Jacobi sum identities, the
Davenport–Hasse comparison for shifted Jacobi sums over finite-field extensions $L / K$, and the
exact character-sum formula for cyclotomic numbers of order $|K| - 1$ over $L$.

## Main declarations

* `canonicalAddChar`, `canonicalAddChar_def`, `canonicalAddChar_apply`,
  `isPrimitive_canonicalAddChar`, `canonicalAddChar_ne_one`, `traceLift_canonicalAddChar`: the
  canonical complex additive character
  $\mathbf{e}_F(x) = \exp(2\pi i\,\mathrm{Tr}_{F/\mathbb{F}_p}(x)/p)$ and its trace-lift
  compatibility across field towers.
* `shiftedJacobiSum`, `shiftedJacobiSum_def`, `shiftedJacobiSum_eq_mul_jacobiSum`: the shifted
  Jacobi sum $J_F(\chi, \psi) = \sum_{x \in F} \chi(x)\psi(x + 1)$ and the sign identity
  $J_F(\chi, \psi) = \chi(-1) J'_F(\chi, \psi)$.
* `finite_mulChar_complex`, `mulCharFinset`, `card_mulChar_complex`, `sum_mulChar_eq_ite`,
  `inv_card_sub_one_mul_sum_mulChar_eq_ite`, `sum_mulChar_mul_inv_unit_eq_ite`,
  `sum_mulChar_eq_zero_of_ne_one`: dual-group finiteness, canonical character `Finset`,
  cardinality, column orthogonality, and vanishing of nontrivial multiplicative character sums.
* `jacobiSum_eq_gaussSum_div`, `jacobiSum_eq_gaussSum_div_canonicalAddChar`,
  `norm_gaussSum_eq_sqrt_card`, `norm_gaussSum_canonicalAddChar`,
  `gaussSum_normLift_canonicalAddChar`: Gauss–Jacobi factorization, Gauss-sum modulus, and the
  Davenport–Hasse Gauss-sum relation.
* `norm_jacobiSum_eq_sqrt_card`, `norm_shiftedJacobiSum_eq_sqrt_card`,
  `jacobiSum_one_one_eq`, `shiftedJacobiSum_one_one`, `jacobiSum_one_of_ne_one`,
  `shiftedJacobiSum_one_of_ne_one`, `jacobiSum_of_ne_one_one`, `shiftedJacobiSum_of_ne_one_one`,
  `jacobiSum_of_mul_eq_one`, `shiftedJacobiSum_of_mul_eq_one`: Jacobi-sum modulus and degenerate
  special values.
* `shiftedJacobiSum_normLift_one_one`, `shiftedJacobiSum_one_one_pow`,
  `shiftedJacobiSum_normLift_of_ne_one_one`, `sum_weighted_shiftedJacobiSum_normLift`:
  Davenport–Hasse comparison for shifted Jacobi sums and weighted character sums.
* `mul_cyclotomicNumber_eq_character_sum`, `cyclotomicNumber_eq_character_sum`: exact
  character-sum formula for $(a, b)_{q-1}$ over $L / K$.

## Source correspondence

* `arXiv:2604.25461` (`main.tex`):
  * Section 2, `\label{fac:standard-facts}`: `inv_card_sub_one_mul_sum_mulChar_eq_ite`,
    `sum_mulChar_eq_ite`, `sum_mulChar_mul_inv_unit_eq_ite`
  * Section 2, `\label{lem:nontrivial-multiplicative-character-sum-zero}`:
    `sum_mulChar_eq_zero_of_ne_one`
  * Section 2, lines 174–208: `canonicalAddChar`,
    `canonicalAddChar_apply`, `traceLift_canonicalAddChar`, `shiftedJacobiSum`,
    `shiftedJacobiSum_eq_mul_jacobiSum`
  * Section 2, `\label{fac:gauss-jacobi}`: `jacobiSum_eq_gaussSum_div`,
    `jacobiSum_eq_gaussSum_div_canonicalAddChar`, `norm_gaussSum_eq_sqrt_card`,
    `norm_gaussSum_canonicalAddChar`, `gaussSum_normLift_canonicalAddChar`
  * Section 2, `\label{lem:jacobi-absolute-value}`: `norm_jacobiSum_eq_sqrt_card`,
    `norm_shiftedJacobiSum_eq_sqrt_card`
  * Section 2, `\label{lem:jacobi-special-values}`: `jacobiSum_one_one_eq`,
    `shiftedJacobiSum_one_one`, `jacobiSum_one_of_ne_one`, `shiftedJacobiSum_one_of_ne_one`,
    `jacobiSum_of_ne_one_one`, `shiftedJacobiSum_of_ne_one_one`, `jacobiSum_of_mul_eq_one`,
    `shiftedJacobiSum_of_mul_eq_one`
  * Section 2, `\label{lem:jacobi-norm-comparison}`: `shiftedJacobiSum_normLift_one_one`,
    `shiftedJacobiSum_one_one_pow`, `shiftedJacobiSum_normLift_of_ne_one_one`
  * Section 2, `\label{lem:weighted-jacobi-norm-comparison}`:
    `sum_weighted_shiftedJacobiSum_normLift`
  * Section 3, `\label{prop:exact-character-formula-general}`:
    `mul_cyclotomicNumber_eq_character_sum`, `cyclotomicNumber_eq_character_sum`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_25461

/-! ### 1. Canonical Complex Additive Character -/

section CanonicalAddChar

/-- The canonical complex additive character
$\mathbf{e}_F(x) = \exp\!\left(\frac{2\pi i}{p}\mathrm{Tr}_{F/\mathbb{F}_p}(x)\right)$ on a
field $F$ of characteristic $p$. -/
noncomputable def canonicalAddChar (F : Type*) [Field F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] : AddChar F ℂ :=
  AddChar.traceChar F (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero)

/-- Definitional unfolding of `canonicalAddChar`. -/
theorem canonicalAddChar_def (F : Type*) [Field F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] :
    canonicalAddChar F (p := p) =
      AddChar.traceChar F (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero) := by
  rfl

/-- Explicit exponential evaluation of `canonicalAddChar`. -/
@[simp]
theorem canonicalAddChar_apply (F : Type*) [Field F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] (x : F) :
    canonicalAddChar F (p := p) x =
      Complex.exp
        (2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) F x).val : ℂ) / p) := by
  rw [canonicalAddChar_def, AddChar.traceChar_apply, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The canonical complex additive character on a finite field is primitive. -/
theorem isPrimitive_canonicalAddChar (F : Type*) [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] :
    (canonicalAddChar F (p := p)).IsPrimitive :=
  AddChar.isPrimitive_traceChar _

/-- The canonical complex additive character on a finite field is nontrivial. -/
theorem canonicalAddChar_ne_one (F : Type*) [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] :
    canonicalAddChar F (p := p) ≠ 1 :=
  AddChar.traceChar_ne_one _

/-- Trace-lifting `canonicalAddChar K` along a finite-field extension $L / K$ yields
`canonicalAddChar L`. -/
theorem traceLift_canonicalAddChar (K L : Type*) [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [IsScalarTower (ZMod p) K L] :
    (canonicalAddChar K (p := p)).traceLift L = canonicalAddChar L (p := p) := by
  let _ : Module.Finite (ZMod p) K := Module.Finite.of_finite
  let _ : Module.Finite K L := Module.Finite.of_finite
  ext x
  rw [AddChar.traceLift_apply, canonicalAddChar_def, canonicalAddChar_def,
    AddChar.traceChar_apply, AddChar.traceChar_apply, Algebra.trace_trace]

end CanonicalAddChar

/-! ### 2. Shifted Jacobi Sums -/

section ShiftedJacobiSum

variable {F R : Type*} [CommRing F] [Fintype F] [CommRing R]

/-- The shifted Jacobi sum $J_F(\chi, \psi) := \sum_{x \in F} \chi(x)\psi(x + 1)$. -/
def shiftedJacobiSum (χ ψ : MulChar F R) : R :=
  ∑ x : F, χ x * ψ (x + 1)

/-- Definitional unfolding of `shiftedJacobiSum`. -/
theorem shiftedJacobiSum_def (χ ψ : MulChar F R) :
    shiftedJacobiSum χ ψ = ∑ x : F, χ x * ψ (x + 1) := by
  rfl

/-- Sign relation $J_F(\chi, \psi) = \chi(-1) J'_F(\chi, \psi)$ relating the shifted Jacobi sum to
Mathlib's `jacobiSum`. -/
theorem shiftedJacobiSum_eq_mul_jacobiSum (χ ψ : MulChar F R) :
    shiftedJacobiSum χ ψ = χ (-1) * jacobiSum χ ψ := by
  rw [shiftedJacobiSum_def, jacobiSum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.neg F) _ _ fun x ↦ ?_
  simp only [Equiv.neg_apply, ← mul_assoc, ← map_mul, neg_one_mul, neg_neg, sub_neg_eq_add,
    add_comm]

end ShiftedJacobiSum

/-! ### 3. Orthogonality and Character-Sum Vanishing -/

section CharacterOrthogonality

private lemma card_units_cast_eq_card_sub_one (F : Type*) [Field F] [Fintype F] :
    (Nat.card Fˣ : ℂ) = (Fintype.card F : ℂ) - 1 := by
  have h1 : 1 ≤ Fintype.card F := Fintype.one_lt_card.le
  rw [Nat.card_units, Nat.card_eq_fintype_card, Nat.cast_sub h1, Nat.cast_one]

private lemma card_sub_one_ne_zero (F : Type*) [Field F] [Fintype F] :
    (Fintype.card F : ℂ) - 1 ≠ 0 := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  exact sub_ne_zero.mpr (by exact_mod_cast h1.ne')

/-- The dual group `MulChar F ℂ` of a finite field $F$ is finite. -/
theorem finite_mulChar_complex (F : Type*) [Field F] [Finite F] :
    Finite (MulChar F ℂ) := by
  let _ : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  exact Finite.of_equiv Fˣ (MulChar.nonempty_mulEquiv_units (M := F) (R := ℂ)).some.symm.toEquiv

/-- The canonical `Finset` of all complex multiplicative characters $\widehat{F^\times}$ on a
finite field $F$. -/
noncomputable def mulCharFinset (F : Type*) [Field F] [Finite F] : Finset (MulChar F ℂ) :=
  let _ : Finite (MulChar F ℂ) := finite_mulChar_complex F
  (Set.finite_univ : (Set.univ : Set (MulChar F ℂ)).Finite).toFinset

/-- Definitional unfolding of `mulCharFinset`. -/
theorem mulCharFinset_def (F : Type*) [Field F] [Finite F] :
    mulCharFinset F =
      let _ : Finite (MulChar F ℂ) := finite_mulChar_complex F
      (Set.finite_univ : (Set.univ : Set (MulChar F ℂ)).Finite).toFinset := by rfl

@[simp]
theorem mem_mulCharFinset {F : Type*} [Field F] [Finite F] (χ : MulChar F ℂ) :
    χ ∈ mulCharFinset F := by
  rw [mulCharFinset_def]
  simp

private lemma mulCharFinset_eq_univ (F : Type*) [Field F] [Finite F] [Fintype (MulChar F ℂ)] :
    mulCharFinset F = Finset.univ := by
  ext χ
  simp

private lemma hasEnoughRoots_complex_exp (F : Type*) [Field F] [Finite F] :
    ∃ _ : NeZero (Monoid.exponent Fˣ), HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) :=
  let h : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  ⟨h, MulChar.hasEnoughRootsOfUnity_complex _⟩

/-- The dual group `MulChar F ℂ` of a finite field $F$ has cardinality $|F| - 1$. -/
theorem card_mulChar_complex (F : Type*) [Field F] [Fintype F] :
    (mulCharFinset F).card = Fintype.card F - 1 := by
  have _ : Finite (MulChar F ℂ) := finite_mulChar_complex F
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  obtain ⟨_, _⟩ := hasEnoughRoots_complex_exp F
  rw [mulCharFinset_eq_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
    MulChar.natCard_eq_natCard_units, Nat.card_units, Nat.card_eq_fintype_card]

/-- Cleared-denominator column orthogonality on a finite field:
$\sum_{\chi \in \widehat{F^\times}} \chi(u)$ equals $|F| - 1$ if $u = 1$ and $0$ otherwise. -/
theorem sum_mulChar_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : F) :
    ∑ χ ∈ mulCharFinset F, χ u = if u = 1 then (Fintype.card F : ℂ) - 1 else 0 := by
  have _ : Finite (MulChar F ℂ) := finite_mulChar_complex F
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  obtain ⟨_, _⟩ := hasEnoughRoots_complex_exp F
  rw [mulCharFinset_eq_univ, MulChar.sum_apply_eq_ite, card_units_cast_eq_card_sub_one]

/-- Normalized column orthogonality on a finite field:
$(|F| - 1)^{-1} \sum_{\chi \in \widehat{F^\times}} \chi(u) = \mathbf{1}_{u = 1}$. -/
theorem inv_card_sub_one_mul_sum_mulChar_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u : F) :
    ((Fintype.card F - 1 : ℂ)⁻¹) * ∑ χ ∈ mulCharFinset F, χ u = if u = 1 then 1 else 0 := by
  rw [sum_mulChar_eq_ite]
  split_ifs
  · exact inv_mul_cancel₀ (card_sub_one_ne_zero F)
  · exact mul_zero _

/-- Tagged column orthogonality at a unit $u \in F^\times$:
$\sum_{\chi \in \widehat{F^\times}} \chi(a)\chi(u^{-1})$ equals $|F| - 1$ if $a = u$ and $0$
otherwise. -/
theorem sum_mulChar_mul_inv_unit_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : F) (u : Fˣ) :
    ∑ χ ∈ mulCharFinset F, χ a * χ ((u⁻¹ : Fˣ) : F) =
      if a = (u : F) then (Fintype.card F : ℂ) - 1 else 0 := by
  have hmul : ∀ χ : MulChar F ℂ, χ a * χ ((u⁻¹ : Fˣ) : F) = χ (a * (u⁻¹ : Fˣ)) := fun χ ↦
    (map_mul χ _ _).symm
  simp_rw [hmul]
  rw [sum_mulChar_eq_ite]
  have hiff : a * ((u⁻¹ : Fˣ) : F) = 1 ↔ a = (u : F) := by
    constructor
    · intro h
      calc a = a * ((u⁻¹ : Fˣ) : F) * (u : F) := by rw [mul_assoc, Units.inv_mul, mul_one]
        _ = (u : F) := by rw [h, one_mul]
    · rintro rfl; exact Units.mul_inv u
  simp only [hiff]

/-- Every nontrivial multiplicative character on a finite field sums to $0$. -/
theorem sum_mulChar_eq_zero_of_ne_one {F R : Type*} [Field F] [Fintype F] [CommRing R]
    [IsDomain R] {η : MulChar F R} (hη : η ≠ 1) :
    ∑ y : F, η y = 0 :=
  MulChar.sum_eq_zero_of_ne_one hη

end CharacterOrthogonality

/-! ### 4. Gauss Sums, Jacobi Factorization, and Davenport–Hasse -/

section GaussAndJacobiFacts

/-- Jacobi–Gauss factorization for any primitive complex additive character $e$ when
$\chi \psi \neq 1$: $J'_F(\chi, \psi) = G_F(\chi, e) G_F(\psi, e) / G_F(\chi\psi, e)$. -/
theorem jacobiSum_eq_gaussSum_div {F : Type*} [Field F] [Fintype F] {χ ψ : MulChar F ℂ}
    (hχψ : χ * ψ ≠ 1) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    jacobiSum χ ψ = gaussSum χ e * gaussSum ψ e / gaussSum (χ * ψ) e :=
  jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hχψ he

/-- Jacobi–Gauss factorization specialized to `canonicalAddChar F`. -/
theorem jacobiSum_eq_gaussSum_div_canonicalAddChar {F : Type*} [Field F] [Fintype F] {p : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) F] {χ ψ : MulChar F ℂ} (hχψ : χ * ψ ≠ 1) :
    jacobiSum χ ψ =
      gaussSum χ (canonicalAddChar F (p := p)) * gaussSum ψ (canonicalAddChar F (p := p)) /
        gaussSum (χ * ψ) (canonicalAddChar F (p := p)) :=
  jacobiSum_eq_gaussSum_div hχψ (isPrimitive_canonicalAddChar F)

/-- Modulus of a nontrivial complex Gauss sum with respect to any primitive additive character:
$\|G_F(\rho, e)\| = \sqrt{|F|}$. -/
theorem norm_gaussSum_eq_sqrt_card {F : Type*} [Field F] [Fintype F] {ρ : MulChar F ℂ}
    (hρ : ρ ≠ 1) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    ‖gaussSum ρ e‖ = Real.sqrt (Fintype.card F) := by
  have hmul : gaussSum ρ e * star (gaussSum ρ e) = (Fintype.card F : ℂ) := by
    rw [star_gaussSum_eq, gaussSum_mul_gaussSum_eq_card hρ he]
  have hsq : ‖gaussSum ρ e‖ ^ 2 = (Fintype.card F : ℝ) := by
    have hre := congrArg Complex.re hmul
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      Complex.natCast_re] at hre
    exact hre
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Modulus of a nontrivial complex Gauss sum with respect to `canonicalAddChar F`. -/
theorem norm_gaussSum_canonicalAddChar {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] {ρ : MulChar F ℂ} (hρ : ρ ≠ 1) :
    ‖gaussSum ρ (canonicalAddChar F (p := p))‖ = Real.sqrt (Fintype.card F) :=
  norm_gaussSum_eq_sqrt_card hρ (isPrimitive_canonicalAddChar F)

/-- Davenport–Hasse Gauss-sum relation for `canonicalAddChar` across a finite-field extension
$L / K$: $G_L(\rho \circ \mathrm{N}_{L/K}) = (-1)^{[L:K] - 1} G_K(\rho)^{[L:K]}$. -/
theorem gaussSum_normLift_canonicalAddChar {K L : Type*} [Field K] [Fintype K] [Field L]
    [Fintype L] [Algebra K L] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [IsScalarTower (ZMod p) K L] (ρ : MulChar K ℂ) :
    gaussSum (ρ.normLift L) (canonicalAddChar L (p := p)) =
      (-1 : ℂ) ^ (Module.finrank K L - 1) *
        gaussSum ρ (canonicalAddChar K (p := p)) ^ Module.finrank K L := by
  rw [← traceLift_canonicalAddChar K L (p := p)]
  exact MulChar.gaussSum_normLift_traceLift (Or.inr (canonicalAddChar_ne_one K))

end GaussAndJacobiFacts

/-! ### 5. Modulus and Special Values of Jacobi Sums -/

section JacobiModulusAndSpecialValues

/-- Modulus of a nondegenerate complex Jacobi sum: if $\chi, \psi, \chi\psi \neq 1$, then
$\|J'_K(\chi, \psi)\| = \sqrt{|K|}$. -/
theorem norm_jacobiSum_eq_sqrt_card {K : Type*} [Field K] [Fintype K] {χ ψ : MulChar K ℂ}
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hχψ : χ * ψ ≠ 1) :
    ‖jacobiSum χ ψ‖ = Real.sqrt (Fintype.card K) := by
  let p : ℕ := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have he : (canonicalAddChar K (p := p)).IsPrimitive := isPrimitive_canonicalAddChar K
  have hsqrt_ne : Real.sqrt (Fintype.card K) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [jacobiSum_eq_gaussSum_div hχψ he, norm_div, norm_mul,
    norm_gaussSum_eq_sqrt_card hχ he, norm_gaussSum_eq_sqrt_card hψ he,
    norm_gaussSum_eq_sqrt_card hχψ he, mul_div_cancel_right₀ _ hsqrt_ne]

/-- Modulus of a nondegenerate complex shifted Jacobi sum: if $\chi, \psi, \chi\psi \neq 1$, then
$\|J_K(\chi, \psi)\| = \sqrt{|K|}$. -/
theorem norm_shiftedJacobiSum_eq_sqrt_card {K : Type*} [Field K] [Fintype K] {χ ψ : MulChar K ℂ}
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hχψ : χ * ψ ≠ 1) :
    ‖shiftedJacobiSum χ ψ‖ = Real.sqrt (Fintype.card K) := by
  have hneg : ‖χ (-1)‖ = 1 := by
    simpa only [Units.val_neg, Units.val_one] using MulChar.norm_apply_unit χ (-1 : Kˣ)
  rw [shiftedJacobiSum_eq_mul_jacobiSum, norm_mul, hneg, one_mul,
    norm_jacobiSum_eq_sqrt_card hχ hψ hχψ]

variable {F R : Type*} [Field F] [Fintype F] [CommRing R]

/-- Special value $J'_F(1, 1) = |F| - 2$. -/
theorem jacobiSum_one_one_eq :
    jacobiSum (1 : MulChar F R) 1 = (Fintype.card F : R) - 2 :=
  jacobiSum_one_one

/-- Special value $J_F(1, 1) = |F| - 2$. -/
theorem shiftedJacobiSum_one_one :
    shiftedJacobiSum (1 : MulChar F R) 1 = (Fintype.card F : R) - 2 := by
  rw [shiftedJacobiSum_eq_mul_jacobiSum, MulChar.one_apply isUnit_one.neg, one_mul,
    jacobiSum_one_one]

section DomainSpecialValues

variable [IsDomain R]

/-- Special value $J'_F(1, \psi) = -1$ for $\psi \neq 1$. -/
theorem jacobiSum_one_of_ne_one {ψ : MulChar F R} (hψ : ψ ≠ 1) :
    jacobiSum (1 : MulChar F R) ψ = -1 :=
  jacobiSum_one_nontrivial hψ

/-- Special value $J_F(1, \psi) = -1$ for $\psi \neq 1$. -/
theorem shiftedJacobiSum_one_of_ne_one {ψ : MulChar F R} (hψ : ψ ≠ 1) :
    shiftedJacobiSum (1 : MulChar F R) ψ = -1 := by
  rw [shiftedJacobiSum_eq_mul_jacobiSum, MulChar.one_apply isUnit_one.neg, one_mul,
    jacobiSum_one_of_ne_one hψ]

/-- Special value $J'_F(\chi, 1) = -1$ for $\chi \neq 1$. -/
theorem jacobiSum_of_ne_one_one {χ : MulChar F R} (hχ : χ ≠ 1) :
    jacobiSum χ (1 : MulChar F R) = -1 := by
  rw [jacobiSum_comm, jacobiSum_one_nontrivial hχ]

/-- Special value $J_F(\chi, 1) = -\chi(-1)$ for $\chi \neq 1$. -/
theorem shiftedJacobiSum_of_ne_one_one {χ : MulChar F R} (hχ : χ ≠ 1) :
    shiftedJacobiSum χ (1 : MulChar F R) = -χ (-1) := by
  rw [shiftedJacobiSum_eq_mul_jacobiSum, jacobiSum_of_ne_one_one hχ, mul_neg_one]

/-- Special value $J'_F(\chi, \psi) = -\chi(-1)$ when $\chi \neq 1$ and $\chi\psi = 1$ (which
automatically forces $\psi = \chi^{-1} \neq 1$). -/
theorem jacobiSum_of_mul_eq_one {χ ψ : MulChar F R} (hχ : χ ≠ 1) (hχψ : χ * ψ = 1) :
    jacobiSum χ ψ = -χ (-1) := by
  rw [eq_inv_of_mul_eq_one_right hχψ, jacobiSum_nontrivial_inv hχ]

/-- Special value $J_F(\chi, \psi) = -1$ when $\chi \neq 1$ and $\chi\psi = 1$ (which
automatically forces $\psi = \chi^{-1} \neq 1$). -/
theorem shiftedJacobiSum_of_mul_eq_one {χ ψ : MulChar F R} (hχ : χ ≠ 1) (hχψ : χ * ψ = 1) :
    shiftedJacobiSum χ ψ = -1 := by
  rw [shiftedJacobiSum_eq_mul_jacobiSum, jacobiSum_of_mul_eq_one hχ hχψ, mul_neg, ← map_mul,
    neg_mul_neg, one_mul, MulChar.map_one]

end DomainSpecialValues

end JacobiModulusAndSpecialValues

/-! ### 6. Davenport–Hasse Norm-Lift Comparison for Shifted Jacobi Sums -/

section NormLiftComparison

private lemma neg_one_pow_sub_one_mul_neg_one_pow {r : ℕ} (hr : 1 ≤ r) :
    (-1 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ r = -1 := by
  rw [← pow_add, show r - 1 + r = 2 * (r - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
    one_pow, one_mul]

private lemma normLift_apply_neg_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (χ : MulChar K ℂ) :
    χ.normLift L (-1) = χ (-1) ^ Module.finrank K L := by
  have hneg : (-1 : L) = algebraMap K L (-1) := by simp
  rw [hneg, MulChar.normLift_apply, Algebra.norm_algebraMap, map_pow]

/-- Power of the trivial shifted Jacobi sum:
$J_K(1, 1)^{[L:K]} = (|K| - 2)^{[L:K]}$. -/
theorem shiftedJacobiSum_one_one_pow {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L] :
    shiftedJacobiSum (1 : MulChar K ℂ) 1 ^ Module.finrank K L =
      ((Fintype.card K : ℂ) - 2) ^ Module.finrank K L := by
  rw [shiftedJacobiSum_one_one]

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- Trivial-character evaluation of the norm-lifted shifted Jacobi sum:
$J_L(\widetilde{1}, \widetilde{1}) = |K|^{[L:K]} - 2$. -/
theorem shiftedJacobiSum_normLift_one_one :
    shiftedJacobiSum ((1 : MulChar K ℂ).normLift L) ((1 : MulChar K ℂ).normLift L) =
      (Fintype.card K : ℂ) ^ Module.finrank K L - 2 := by
  rw [MulChar.normLift_one, shiftedJacobiSum_one_one,
    Module.card_eq_pow_finrank (K := K) (V := L), Nat.cast_pow]

/-- Davenport–Hasse comparison for shifted Jacobi sums whenever $(\chi, \psi) \neq (1, 1)$:
$J_L(\widetilde{\chi}, \widetilde{\psi}) = (-1)^{[L:K] - 1} J_K(\chi, \psi)^{[L:K]}$. -/
theorem shiftedJacobiSum_normLift_of_ne_one_one {χ ψ : MulChar K ℂ} (h : χ ≠ 1 ∨ ψ ≠ 1) :
    shiftedJacobiSum (χ.normLift L) (ψ.normLift L) =
      (-1 : ℂ) ^ (Module.finrank K L - 1) * shiftedJacobiSum χ ψ ^ Module.finrank K L := by
  have hr : 1 ≤ Module.finrank K L := Module.finrank_pos
  have hsign : (-1 : ℂ) ^ (Module.finrank K L - 1) * (-1 : ℂ) ^ Module.finrank K L = -1 :=
    neg_one_pow_sub_one_mul_neg_one_pow hr
  by_cases hχ : χ = 1
  · subst hχ
    have hψ : ψ ≠ 1 := h.resolve_left (not_not.mpr rfl)
    have hψL : ψ.normLift L ≠ 1 := MulChar.normLift_ne_one_iff.mpr hψ
    rw [MulChar.normLift_one, shiftedJacobiSum_one_of_ne_one hψL,
      shiftedJacobiSum_one_of_ne_one hψ, hsign]
  · by_cases hψ : ψ = 1
    · subst hψ
      have hχL : χ.normLift L ≠ 1 := MulChar.normLift_ne_one_iff.mpr hχ
      rw [MulChar.normLift_one, shiftedJacobiSum_of_ne_one_one hχL,
        shiftedJacobiSum_of_ne_one_one hχ, normLift_apply_neg_one, neg_eq_neg_one_mul (χ (-1)),
        mul_pow, ← mul_assoc, hsign, neg_one_mul]
    · by_cases hχψ : χ * ψ = 1
      · have hχL : χ.normLift L ≠ 1 := MulChar.normLift_ne_one_iff.mpr hχ
        have hχψL : χ.normLift L * ψ.normLift L = 1 := by
          rw [← MulChar.normLift_mul, hχψ, MulChar.normLift_one]
        rw [shiftedJacobiSum_of_mul_eq_one hχL hχψL, shiftedJacobiSum_of_mul_eq_one hχ hχψ, hsign]
      · rw [shiftedJacobiSum_eq_mul_jacobiSum, shiftedJacobiSum_eq_mul_jacobiSum,
          normLift_apply_neg_one, MulChar.jacobiSum_normLift_complex hχψ, mul_pow]
        ring

/-- Weighted sum comparison relating norm-lifted shifted Jacobi sums on $L$ to $r$-th powers of
shifted Jacobi sums on $K$. -/
theorem sum_weighted_shiftedJacobiSum_normLift (u v : Kˣ) :
    ∑ χ ∈ mulCharFinset K, ∑ ψ ∈ mulCharFinset K,
        χ ((u⁻¹ : Kˣ) : K) * ψ ((v⁻¹ : Kˣ) : K) *
          shiftedJacobiSum (χ.normLift L) (ψ.normLift L) =
      (Fintype.card K : ℂ) ^ Module.finrank K L - 2 +
        (-1 : ℂ) ^ (Module.finrank K L - 1) *
          ((∑ χ ∈ mulCharFinset K, ∑ ψ ∈ mulCharFinset K,
              χ ((u⁻¹ : Kˣ) : K) * ψ ((v⁻¹ : Kˣ) : K) *
                shiftedJacobiSum χ ψ ^ Module.finrank K L) -
            ((Fintype.card K : ℂ) - 2) ^ Module.finrank K L) := by
  classical
  have _ : Finite (MulChar K ℂ) := finite_mulChar_complex K
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite (MulChar K ℂ)
  simp_rw [mulCharFinset_eq_univ]
  let f : MulChar K ℂ × MulChar K ℂ → ℂ := fun p ↦
    p.1 ((u⁻¹ : Kˣ) : K) * p.2 ((v⁻¹ : Kˣ) : K) *
      shiftedJacobiSum (p.1.normLift L) (p.2.normLift L)
  let g : MulChar K ℂ × MulChar K ℂ → ℂ := fun p ↦
    p.1 ((u⁻¹ : Kˣ) : K) * p.2 ((v⁻¹ : Kˣ) : K) *
      shiftedJacobiSum p.1 p.2 ^ Module.finrank K L
  have hf_sum : ∑ χ : MulChar K ℂ, ∑ ψ : MulChar K ℂ,
      χ ((u⁻¹ : Kˣ) : K) * ψ ((v⁻¹ : Kˣ) : K) *
        shiftedJacobiSum (χ.normLift L) (ψ.normLift L) =
      f (1, 1) + ∑ p ∈ Finset.univ.erase (1, 1), f p := by
    rw [← Fintype.sum_prod_type' (fun χ ψ ↦ f (χ, ψ)),
      Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  have hg_sum : ∑ χ : MulChar K ℂ, ∑ ψ : MulChar K ℂ,
      χ ((u⁻¹ : Kˣ) : K) * ψ ((v⁻¹ : Kˣ) : K) *
        shiftedJacobiSum χ ψ ^ Module.finrank K L =
      g (1, 1) + ∑ p ∈ Finset.univ.erase (1, 1), g p := by
    rw [← Fintype.sum_prod_type' (fun χ ψ ↦ g (χ, ψ)),
      Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  have hf1 : f (1, 1) = (Fintype.card K : ℂ) ^ Module.finrank K L - 2 := by
    simp only [f, MulChar.one_apply_coe, one_mul, shiftedJacobiSum_normLift_one_one]
  have hg1 : g (1, 1) = ((Fintype.card K : ℂ) - 2) ^ Module.finrank K L := by
    simp only [g, MulChar.one_apply_coe, one_mul, shiftedJacobiSum_one_one_pow]
  have herase : ∑ p ∈ Finset.univ.erase (1, 1), f p =
      (-1 : ℂ) ^ (Module.finrank K L - 1) * ∑ p ∈ Finset.univ.erase (1, 1), g p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hne : p.1 ≠ 1 ∨ p.2 ≠ 1 := by
      have hpne : p ≠ (1, 1) := (Finset.mem_erase.mp hp).1
      exact not_and_or.mp fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h1 h2)
    simp only [f, g, shiftedJacobiSum_normLift_of_ne_one_one hne]
    ring
  rw [hf_sum, hg_sum, hf1, hg1, herase, add_sub_cancel_left]

end NormLiftComparison

/-! ### 7. Exact Character-Sum Formula for Cyclotomic Numbers of Order $|K| - 1$ -/

section ExactCharacterFormula

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- Cleared-denominator exact character-sum formula for $(a, b)_{|K|-1}$ over $L / K$. -/
theorem mul_cyclotomicNumber_eq_character_sum {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    ((Fintype.card K : ℂ) - 1) ^ 2 * (cyclotomicNumber ω (Fintype.card K - 1) a b : ℂ) =
      ∑ χ ∈ mulCharFinset K, ∑ ψ ∈ mulCharFinset K,
        χ (((normGen K ω ^ a)⁻¹ : Kˣ) : K) * ψ (((normGen K ω ^ b)⁻¹ : Kˣ) : K) *
          shiftedJacobiSum (χ.normLift L) (ψ.normLift L) := by
  classical
  set u : Kˣ := normGen K ω ^ a
  set v : Kˣ := normGen K ω ^ b
  rw [cyclotomicNumber_order_card_sub_one_eq_card_norm_fibers hω a b, Finset.card_filter,
    Nat.cast_sum, Finset.mul_sum]
  trans ∑ x : L, ∑ χ ∈ mulCharFinset K, ∑ ψ ∈ mulCharFinset K,
      χ ((u⁻¹ : Kˣ) : K) * ψ ((v⁻¹ : Kˣ) : K) * (χ.normLift L x * ψ.normLift L (x + 1))
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hprod :
        ((Fintype.card K : ℂ) - 1) ^ 2 *
            ((if Algebra.norm K x = (u : K) ∧ Algebra.norm K (x + 1) = (v : K)
              then (1 : ℕ) else 0 : ℕ) : ℂ) =
          (if Algebra.norm K x = (u : K) then (Fintype.card K : ℂ) - 1 else 0) *
            (if Algebra.norm K (x + 1) = (v : K) then (Fintype.card K : ℂ) - 1 else 0) := by
      split_ifs <;> simp_all [sq]
    rw [hprod, ← sum_mulChar_mul_inv_unit_eq_ite (Algebra.norm K x) u,
      ← sum_mulChar_mul_inv_unit_eq_ite (Algebra.norm K (x + 1)) v, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [MulChar.normLift_apply, MulChar.normLift_apply]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [shiftedJacobiSum_def, Finset.mul_sum]

/-- Exact character-sum formula for $(a, b)_{|K|-1}$ over $L / K$:
$(a, b)_{|K|-1} = (|K| - 1)^{-2} \sum_{\chi, \psi} \chi(\mathrm{N}_{L/K}(\omega)^{-a})
\psi(\mathrm{N}_{L/K}(\omega)^{-b}) J_L(\widetilde{\chi}, \widetilde{\psi})$. -/
theorem cyclotomicNumber_eq_character_sum {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    (cyclotomicNumber ω (Fintype.card K - 1) a b : ℂ) =
      (((Fintype.card K : ℂ) - 1) ^ 2)⁻¹ *
        ∑ χ ∈ mulCharFinset K, ∑ ψ ∈ mulCharFinset K,
          χ (((normGen K ω ^ a)⁻¹ : Kˣ) : K) * ψ (((normGen K ω ^ b)⁻¹ : Kˣ) : K) *
            shiftedJacobiSum (χ.normLift L) (ψ.normLift L) := by
  have hsq : ((Fintype.card K : ℂ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (card_sub_one_ne_zero K)
  rw [← mul_cyclotomicNumber_eq_character_sum hω a b, inv_mul_cancel_left₀ hsq]

end ExactCharacterFormula

end Papers.arxiv_2604_25461
