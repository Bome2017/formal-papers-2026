module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl J. Kreder III, "Universal Hermitian
   Projective Calculus for CH2", arXiv:2606.26129, https://arxiv.org/abs/2606.26129. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26129/README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2606_26129.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Strata, Pair Invariants, Quadrance, and Polar Spread for `CH^2`

Formalizes universal scaling laws over fields with involution, finite-field Frobenius layers,
complex projective strata and domain routing, pair invariants and Hermitian quadrance with
null-join witnesses, and polar spread / complex-geodesic incidence in signature `(2, 1)`.
-/

namespace Papers.arxiv_2606_26129

public section

section StarredFieldScaling

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem mk_eq_of_mem_span_singleton {v₀ v : V} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    (hmem : v ∈ Submodule.span K ({v₀} : Set V)) :
    Projectivization.mk K v hv = Projectivization.mk K v₀ hv₀ := by
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  exact (Projectivization.mk_eq_mk_iff K v v₀ hv hv₀).mpr
    ⟨Units.mk0 c (fun h0 => hv (by rw [h0, zero_smul] at hc; exact hc.symm)), hc⟩

/-- Distinct projective lines `[z]` and `[w]` correspond to linear independence of `![z, w]`. -/
theorem linearIndependent_pair_iff_mk_ne {z w : V} (hz : z ≠ 0) (hw : w ≠ 0) :
    LinearIndependent K ![z, w] ↔ Projectivization.mk K z hz ≠ Projectivization.mk K w hw := by
  rw [LinearIndependent.pair_iff]; refine ⟨fun hli heq => ?_, fun hne s t hsum => ?_⟩
  · rcases (Projectivization.mk_eq_mk_iff K z w hz hw).mp heq with ⟨a, ha⟩
    have ha' : (a : K) • w = z := ha
    exact one_ne_zero (hli 1 (-(a : K)) (by rw [one_smul, neg_smul, ha', add_neg_cancel])).1
  · by_cases hs : s = 0
    · exact ⟨hs, (smul_eq_zero.mp (by rwa [hs, zero_smul, zero_add] at hsum)).resolve_right hw⟩
    · exfalso; apply hne; rw [Projectivization.mk_eq_mk_iff]
      have ht : t ≠ 0 := fun h0 =>
        hs ((smul_eq_zero.mp (by rwa [h0, zero_smul, add_zero] at hsum)).resolve_right hz)
      have hsw : s • z = (-t) • w := (eq_neg_of_add_eq_zero_left hsum).trans (neg_smul t w).symm
      refine ⟨Units.mk0 (-(t / s)) (neg_ne_zero.mpr (div_ne_zero ht hs)), ?_⟩
      change (-(t / s)) • w = z
      rw [show -(t / s) = s⁻¹ * -t by field_simp [hs], ← smul_smul, ← hsw, inv_smul_smul₀ hs]

/-- A vector predicate `P : V → Prop` is scale-stable if preserved under nonzero scaling. -/
def IsScaleStablePred (P : V → Prop) : Prop := ∀ {c : K} {z : V}, c ≠ 0 → P z → P (c • z)
theorem isScaleStablePred_iff (P : V → Prop) :
    IsScaleStablePred (K := K) P ↔ ∀ {c : K} {z : V}, c ≠ 0 → P z → P (c • z) := by rfl

variable [StarRing K] (h : V →ₗ[K] V →ₗ⋆[K] K)

theorem star_ne_zero_iff (a : K) : star a ≠ 0 ↔ a ≠ 0 :=
  ⟨fun hne ha => hne (by rw [ha, star_zero]),
   fun ha hs => ha (by simpa only [star_star, star_zero] using congrArg star hs)⟩
theorem scalarNorm_ne_zero_iff (a : K) : scalarNorm a ≠ 0 ↔ a ≠ 0 := by
  rw [scalarNorm_def, ne_eq, mul_eq_zero, not_or, ← ne_eq, ← ne_eq, star_ne_zero_iff]
  exact ⟨fun hp => hp.1, fun ha => ⟨ha, ha⟩⟩
theorem form_smul_smul (lam mu : K) (z w : V) :
    h (lam • z) (mu • w) = lam * star mu * h z w := by
  rw [LinearMap.map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, smul_eq_mul]
  change lam * (star mu * h z w) = lam * star mu * h z w; ring
theorem pairNum_smul (lam mu : K) (z w : V) :
    pairNum h (lam • z) (mu • w) = scalarNorm lam * scalarNorm mu * pairNum h z w := by
  simp only [pairNum_def, form_smul_smul, scalarNorm_def]; ring
theorem pairDen_smul (lam mu : K) (z w : V) :
    pairDen h (lam • z) (mu • w) = scalarNorm lam * scalarNorm mu * pairDen h z w := by
  simp only [pairDen_def, form_smul_smul, scalarNorm_def]; ring
theorem gramDet2_smul (lam mu : K) (z w : V) :
    gramDet2 h (lam • z) (mu • w) = scalarNorm lam * scalarNorm mu * gramDet2 h z w := by
  simp only [gramDet2_def, ← pairDen_def, ← pairNum_def, pairDen_smul, pairNum_smul]; ring
theorem tripleProduct_smul (l₁ l₂ l₃ : K) (z₁ z₂ z₃ : V) :
    tripleProduct h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) =
      scalarNorm l₁ * scalarNorm l₂ * scalarNorm l₃ * tripleProduct h z₁ z₂ z₃ := by
  simp only [tripleProduct_def, form_smul_smul, scalarNorm_def]; ring
theorem crossRatioNum_smul (la lb lc ld : K) (a b c d : V) :
    crossRatioNum h (la • a) (lb • b) (lc • c) (ld • d) =
      (lc * ld * star la * star lb) * crossRatioNum h a b c d := by
  simp only [crossRatioNum_def, form_smul_smul]; ring
theorem crossRatioDen_smul (la lb lc ld : K) (a b c d : V) :
    crossRatioDen h (la • a) (lb • b) (lc • c) (ld • d) =
      (lc * ld * star la * star lb) * crossRatioDen h a b c d := by
  simp only [crossRatioDen_def, form_smul_smul]; ring

theorem crossRatio_smul {la lb lc ld : K} (ha : la ≠ 0) (hb : lb ≠ 0) (hc : lc ≠ 0)
    (hd : ld ≠ 0) (a b c d : V) :
    crossRatio h (la • a) (lb • b) (lc • c) (ld • d) = crossRatio h a b c d := by
  have hfac : lc * ld * star la * star lb ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hc hd)
    ((star_ne_zero_iff la).mpr ha)) ((star_ne_zero_iff lb).mpr hb)
  rw [crossRatio_def, ← crossRatioNum_def, ← crossRatioDen_def, crossRatioNum_smul,
    crossRatioDen_smul, mul_div_mul_left _ _ hfac, crossRatioNum_def, crossRatioDen_def,
    ← crossRatio_def]
theorem pairInv_smul {lam mu : K} (hlam : scalarNorm lam ≠ 0) (hmu : scalarNorm mu ≠ 0)
    (z w : V) : pairInv h (lam • z) (mu • w) = pairInv h z w := by
  rw [pairInv_def, ← pairNum_def, ← pairDen_def, pairNum_smul, pairDen_smul,
    mul_div_mul_left _ _ (mul_ne_zero hlam hmu), pairNum_def, pairDen_def, ← pairInv_def]
theorem quadrance_smul {lam mu : K} (hlam : scalarNorm lam ≠ 0) (hmu : scalarNorm mu ≠ 0)
    (z w : V) : quadrance h (lam • z) (mu • w) = quadrance h z w := by
  simp only [quadrance_def, pairInv_smul h hlam hmu]
theorem polarSpread_smul {lam mu : K} (hlam : scalarNorm lam ≠ 0) (hmu : scalarNorm mu ≠ 0)
    (p q : V) : polarSpread h (lam • p) (mu • q) = polarSpread h p q := by
  simp only [polarSpread_def, quadrance_smul h hlam hmu]

/-- Field-uniform null vector predicate `z ≠ 0 ∧ h(z, z) = 0`. -/
def IsNullVec (z : V) : Prop := z ≠ 0 ∧ h z z = 0
@[simp] theorem isNullVec_iff (z : V) : IsNullVec h z ↔ z ≠ 0 ∧ h z z = 0 := by rfl
/-- Field-uniform anisotropic (non-null) vector predicate `h(z, z) ≠ 0`. -/
def IsAnisotropicVec (z : V) : Prop := h z z ≠ 0
@[simp] theorem isAnisotropicVec_iff (z : V) : IsAnisotropicVec h z ↔ h z z ≠ 0 := by rfl
theorem isScaleStablePred_isNullVec : IsScaleStablePred (K := K) (IsNullVec h) := by
  intro c z hc hz; rw [isNullVec_iff] at hz ⊢
  exact ⟨smul_ne_zero hc hz.1, by rw [form_smul_smul, hz.2, mul_zero]⟩
theorem isScaleStablePred_isAnisotropicVec :
    IsScaleStablePred (K := K) (IsAnisotropicVec h) := by
  intro c z hc hz; rw [isAnisotropicVec_iff] at hz ⊢; rw [form_smul_smul]
  exact mul_ne_zero (mul_ne_zero hc ((star_ne_zero_iff c).mpr hc)) hz

end StarredFieldScaling

section FiniteFieldLayer

/-- Frobenius involution `a ↦ a ^ (p ^ r)` as a `StarRing` on a field of characteristic `p`. -/
@[instance_reducible]
def frobeniusStarRing (K : Type*) [Field K] (p r : ℕ) [CharP K p] [Fact (Nat.Prime p)]
    (hq : ∀ a : K, a ^ (p ^ r) ^ 2 = a) : StarRing K where
  star a := a ^ p ^ r
  star_involutive a := by change (a ^ p ^ r) ^ p ^ r = a; rw [← pow_mul, ← sq, hq a]
  star_mul x y := by change (x * y) ^ p ^ r = y ^ p ^ r * x ^ p ^ r; rw [mul_pow, mul_comm]
  star_add x y := add_pow_char_pow x y p r

theorem frobeniusStarRing_star {K : Type*} [Field K] (p r : ℕ) [CharP K p] [Fact (Nat.Prime p)]
    (hq : ∀ a : K, a ^ (p ^ r) ^ 2 = a) (a : K) :
    @star K (frobeniusStarRing K p r hq).toInvolutiveStar.toStar a = a ^ p ^ r := by rfl

private theorem frobenius_sq_eq_self_of_card {K : Type*} [Field K] [Fintype K] (p r : ℕ)
    (hcard : Fintype.card K = (p ^ r) ^ 2) (a : K) : a ^ (p ^ r) ^ 2 = a := by
  rw [← hcard]; exact FiniteField.pow_card a

/-- Frobenius `StarRing` on a finite field of cardinality `(p ^ r) ^ 2`. -/
@[instance_reducible]
noncomputable def frobeniusStarRingOfCard (K : Type*) [Field K] [Fintype K] (p r : ℕ)
    [CharP K p] [Fact (Nat.Prime p)] (hcard : Fintype.card K = (p ^ r) ^ 2) : StarRing K :=
  frobeniusStarRing K p r (frobenius_sq_eq_self_of_card p r hcard)

theorem scalarNorm_frobeniusStarRing {K : Type*} [Field K] (p r : ℕ) [CharP K p]
    [Fact (Nat.Prime p)] (hq : ∀ a : K, a ^ (p ^ r) ^ 2 = a) (a : K) :
    @scalarNorm K _ (frobeniusStarRing K p r hq) a = a ^ (p ^ r + 1) := by
  let _ : StarRing K := frobeniusStarRing K p r hq
  rw [scalarNorm_def, frobeniusStarRing_star, pow_succ']

theorem pairDen_smul_frobenius {K V : Type*} [Field K] [StarRing K] [AddCommGroup V]
    [Module K V] (h : V →ₗ[K] V →ₗ⋆[K] K) (q : ℕ) (hstar : ∀ a : K, star a = a ^ q)
    (lam mu : K) (z w : V) :
    pairDen h (lam • z) (mu • w) = lam ^ (q + 1) * mu ^ (q + 1) * pairDen h z w := by
  rw [pairDen_smul, scalarNorm_def, scalarNorm_def, hstar lam, hstar mu, ← pow_succ', ← pow_succ']

end FiniteFieldLayer

section ComplexScaling

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)

theorem pairNum_smul_complex (lam mu : ℂ) (z w : V) : pairNum h (lam • z) (mu • w) =
    ((‖lam‖ ^ 2 : ℝ) : ℂ) * ((‖mu‖ ^ 2 : ℝ) : ℂ) * pairNum h z w := by
  rw [pairNum_smul, scalarNorm_complex, scalarNorm_complex]
theorem pairDen_smul_complex (lam mu : ℂ) (z w : V) : pairDen h (lam • z) (mu • w) =
    ((‖lam‖ ^ 2 : ℝ) : ℂ) * ((‖mu‖ ^ 2 : ℝ) : ℂ) * pairDen h z w := by
  rw [pairDen_smul, scalarNorm_complex, scalarNorm_complex]
theorem gramDet2_smul_complex (lam mu : ℂ) (z w : V) : gramDet2 h (lam • z) (mu • w) =
    ((‖lam‖ ^ 2 : ℝ) : ℂ) * ((‖mu‖ ^ 2 : ℝ) : ℂ) * gramDet2 h z w := by
  rw [gramDet2_smul, scalarNorm_complex, scalarNorm_complex]
theorem tripleProduct_smul_complex (l₁ l₂ l₃ : ℂ) (z₁ z₂ z₃ : V) :
    tripleProduct h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) =
      ((‖l₁ * l₂ * l₃‖ ^ 2 : ℝ) : ℂ) * tripleProduct h z₁ z₂ z₃ := by
  rw [tripleProduct_smul, scalarNorm_complex, scalarNorm_complex, scalarNorm_complex]
  simp only [norm_mul, mul_pow, Complex.ofReal_mul]
theorem pairInv_smul_complex {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (z w : V) :
    pairInv h (lam • z) (mu • w) = pairInv h z w :=
  pairInv_smul h ((scalarNorm_ne_zero_iff lam).mpr hlam) ((scalarNorm_ne_zero_iff mu).mpr hmu) z w
theorem quadrance_smul_complex {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (z w : V) :
    quadrance h (lam • z) (mu • w) = quadrance h z w :=
  quadrance_smul h ((scalarNorm_ne_zero_iff lam).mpr hlam) ((scalarNorm_ne_zero_iff mu).mpr hmu) z w
theorem polarSpread_smul_complex {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (p q : V) :
    polarSpread h (lam • p) (mu • q) = polarSpread h p q := polarSpread_smul h
  ((scalarNorm_ne_zero_iff lam).mpr hlam) ((scalarNorm_ne_zero_iff mu).mpr hmu) p q

/-- Projective descent of the pair invariant `η_H([z], [w])` to `ℙ ℂ V`. -/
noncomputable def projPairInv (x y : Projectivization ℂ V) : ℂ :=
  Projectivization.lift (fun z => Projectivization.lift (fun w => pairInv h z.1 w.1)
    (fun a b t ht => by
      have ht0 : t ≠ 0 := fun h0 => a.2 (by rw [h0, zero_smul] at ht; exact ht)
      rw [ht]; simpa only [one_smul] using pairInv_smul_complex h one_ne_zero ht0 z.1 b.1) y)
    (fun a b t ht => by
      have ht0 : t ≠ 0 := fun h0 => a.2 (by rw [h0, zero_smul] at ht; exact ht)
      induction y using Projectivization.ind with | h w hw =>
        simp only [Projectivization.lift_mk]; rw [ht]
        simpa only [one_smul] using pairInv_smul_complex h ht0 one_ne_zero b.1 w) x
@[simp] theorem projPairInv_mk (z w : V) (hz : z ≠ 0) (hw : w ≠ 0) :
    projPairInv h (Projectivization.mk ℂ z hz) (Projectivization.mk ℂ w hw) = pairInv h z w := by
  rw [projPairInv, Projectivization.lift_mk, Projectivization.lift_mk]

/-- Projective descent of Hermitian quadrance `q_H([z], [w]) = 1 - η_H([z], [w])` to `ℙ ℂ V`. -/
noncomputable def projQuadrance (x y : Projectivization ℂ V) : ℂ := 1 - projPairInv h x y
@[simp] theorem projQuadrance_mk (z w : V) (hz : z ≠ 0) (hw : w ≠ 0) :
    projQuadrance h (Projectivization.mk ℂ z hz) (Projectivization.mk ℂ w hw) =
      quadrance h z w := by rw [projQuadrance, projPairInv_mk, quadrance_def]

/-- Projective descent of polar spread `S_H([p], [q]) = q_H([p], [q])` to `ℙ ℂ V`. -/
noncomputable def projPolarSpread (x y : Projectivization ℂ V) : ℂ := projQuadrance h x y
@[simp] theorem projPolarSpread_mk (p q : V) (hp : p ≠ 0) (hq : q ≠ 0) :
    projPolarSpread h (Projectivization.mk ℂ p hp) (Projectivization.mk ℂ q hq) =
      polarSpread h p q := by rw [projPolarSpread, projQuadrance_mk, polarSpread_def]

end ComplexScaling

section StrataAndRouting

/-- Three projective strata: internal (`HMinus`), null boundary (`HZero`), and pole (`HPlus`). -/
inductive Stratum : Type | HMinus | HZero | HPlus deriving DecidableEq, Repr

/-- Reusable domain predicate: both strata are non-null. -/
def NonNullPair (A B : Stratum) : Prop := A ≠ Stratum.HZero ∧ B ≠ Stratum.HZero
@[simp] theorem nonNullPair_iff (A B : Stratum) :
    NonNullPair A B ↔ A ≠ Stratum.HZero ∧ B ≠ Stratum.HZero := by rfl
/-- Reusable domain predicate: both strata are the null boundary stratum. -/
def BoundaryPair (A B : Stratum) : Prop := A = Stratum.HZero ∧ B = Stratum.HZero
@[simp] theorem boundaryPair_iff (A B : Stratum) :
    BoundaryPair A B ↔ A = Stratum.HZero ∧ B = Stratum.HZero := by rfl
/-- Reusable domain predicate: unordered pair `{HMinus, HZero}`. -/
def InteriorBoundary (A B : Stratum) : Prop :=
  (A = Stratum.HMinus ∧ B = Stratum.HZero) ∨ (A = Stratum.HZero ∧ B = Stratum.HMinus)
@[simp] theorem interiorBoundary_iff (A B : Stratum) : InteriorBoundary A B ↔
    (A = Stratum.HMinus ∧ B = Stratum.HZero) ∨ (A = Stratum.HZero ∧ B = Stratum.HMinus) := by rfl
/-- Reusable domain predicate: unordered pair `{HMinus, HPlus}`. -/
def InteriorPole (A B : Stratum) : Prop :=
  (A = Stratum.HMinus ∧ B = Stratum.HPlus) ∨ (A = Stratum.HPlus ∧ B = Stratum.HMinus)
@[simp] theorem interiorPole_iff (A B : Stratum) : InteriorPole A B ↔
    (A = Stratum.HMinus ∧ B = Stratum.HPlus) ∨ (A = Stratum.HPlus ∧ B = Stratum.HMinus) := by rfl
/-- Reusable domain predicate: unordered pair `{HZero, HPlus}`. -/
def BoundaryPole (A B : Stratum) : Prop :=
  (A = Stratum.HZero ∧ B = Stratum.HPlus) ∨ (A = Stratum.HPlus ∧ B = Stratum.HZero)
@[simp] theorem boundaryPole_iff (A B : Stratum) : BoundaryPole A B ↔
    (A = Stratum.HZero ∧ B = Stratum.HPlus) ∨ (A = Stratum.HPlus ∧ B = Stratum.HZero) := by rfl
/-- Reusable domain predicate: both strata are the positive pole stratum. -/
def PolePair (A B : Stratum) : Prop := A = Stratum.HPlus ∧ B = Stratum.HPlus
@[simp] theorem polePair_iff (A B : Stratum) :
    PolePair A B ↔ A = Stratum.HPlus ∧ B = Stratum.HPlus := by rfl

theorem stratum_pair_cases (A B : Stratum) :
    (A = Stratum.HMinus ∧ B = Stratum.HMinus) ∨ InteriorBoundary A B ∨ InteriorPole A B ∨
      BoundaryPair A B ∨ BoundaryPole A B ∨ PolePair A B := by cases A <;> cases B <;> simp
theorem nonNullPair_iff_cases (A B : Stratum) : NonNullPair A B ↔
    (A = Stratum.HMinus ∧ B = Stratum.HMinus) ∨ InteriorPole A B ∨ PolePair A B := by
  cases A <;> cases B <;> simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)

/-- Stratum of a vector `z : V` with respect to a complex Hermitian form `h`. -/
noncomputable def stratumOf (z : V) : Stratum := if (h z z).re < 0 then Stratum.HMinus
  else if (h z z).re = 0 then Stratum.HZero else Stratum.HPlus
theorem stratumOf_def (z : V) : stratumOf h z = if (h z z).re < 0 then Stratum.HMinus
    else if (h z z).re = 0 then Stratum.HZero else Stratum.HPlus := by rfl

@[simp] theorem stratumOf_eq_HMinus_iff (z : V) :
    stratumOf h z = Stratum.HMinus ↔ (h z z).re < 0 := by
  rw [stratumOf_def]; split_ifs with hlt <;> simp [hlt]
@[simp] theorem stratumOf_eq_HZero_iff (z : V) :
    stratumOf h z = Stratum.HZero ↔ (h z z).re = 0 := by
  rw [stratumOf_def]; split_ifs with hlt hzero <;> simp [ne_of_lt, *]
@[simp] theorem stratumOf_eq_HPlus_iff (z : V) :
    stratumOf h z = Stratum.HPlus ↔ 0 < (h z z).re := by
  rw [stratumOf_def]; split_ifs with hlt hzero
  exacts [by simp [not_lt_of_gt hlt], by simp [hzero],
    by simp [lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hzero)]]

theorem stratumOf_smul {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {c : ℂ} (hc : c ≠ 0) (z : V) : stratumOf h (c • z) = stratumOf h z := by
  have hre : (h (c • z) (c • z)).re = ‖c‖ ^ 2 * (h z z).re := by
    rw [form_smul_smul, ← scalarNorm_def, scalarNorm_complex]
    conv_lhs => rw [hh.self_eq_ofReal z, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpos : 0 < ‖c‖ ^ 2 := by positivity
  cases hs : stratumOf h z <;> simp only [stratumOf_eq_HMinus_iff, stratumOf_eq_HZero_iff,
    stratumOf_eq_HPlus_iff, hre] at hs ⊢ <;>
    [exact mul_neg_of_pos_of_neg hpos hs; rw [hs, mul_zero]; exact mul_pos hpos hs]

/-- Projective stratum on `ℙ ℂ V` for a Hermitian form `h`. -/
noncomputable def projStratum {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (x : Projectivization ℂ V) : Stratum :=
  Projectivization.lift (fun v => stratumOf h v.1) (fun a b t ht => by
    have ht0 : t ≠ 0 := fun h0 => a.2 (by rw [h0, zero_smul] at ht; exact ht)
    rw [ht]; exact stratumOf_smul hh ht0 b.1) x
@[simp] theorem projStratum_mk {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (z : V) (hz : z ≠ 0) : projStratum hh (Projectivization.mk ℂ z hz) = stratumOf h z :=
  Projectivization.lift_mk _ _ z hz

theorem pairDen_ne_zero_iff_nonNullPair {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (z w : V) : pairDen h z w ≠ 0 ↔ NonNullPair (stratumOf h z) (stratumOf h w) := by
  have h0 (x : V) : h x x = 0 ↔ (h x x).re = 0 :=
    ⟨fun h0 => by simp [h0], fun h0 => by rw [hh.self_eq_ofReal x, h0, Complex.ofReal_zero]⟩
  simp only [pairDen_def, mul_ne_zero_iff, nonNullPair_iff, ne_eq, stratumOf_eq_HZero_iff, ← h0]

theorem pairDen_eq_zero_of_null_stratum {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {z w : V} (hnull : stratumOf h z = Stratum.HZero ∨ stratumOf h w = Stratum.HZero) :
    pairDen h z w = 0 := by
  by_contra hne; have hnn := (pairDen_ne_zero_iff_nonNullPair hh z w).mp hne
  rcases hnull with hz | hw <;> [exact hnn.1 hz; exact hnn.2 hw]

theorem orth_nonNullPair_readout {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) {u v : V}
    (hnn : NonNullPair (stratumOf h u) (stratumOf h v)) (horth : h u v = 0) :
    pairDen h u v ≠ 0 ∧ pairInv h u v = 0 ∧ quadrance h u v = 1 :=
  ⟨(pairDen_ne_zero_iff_nonNullPair hh u v).mpr hnn,
   by rw [pairInv_def, horth, zero_mul, zero_div],
   by rw [quadrance_def, pairInv_def, horth, zero_mul, zero_div, sub_zero]⟩

theorem orth_interiorPole_readout {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) {u v : V}
    (hu : u ∈ VNeg h) (hv : v ∈ VPos h) (horth : h u v = 0) :
    Projectivization.mk ℂ v (ne_zero_of_mem_VPos hv) ∈ positivePoles h ∧
      Projectivization.mk ℂ u (ne_zero_of_mem_VNeg hu) ∈ complexGeodesic h v :=
  ⟨(mk_mem_positivePoles_iff hh _).mpr hv,
   (mk_mem_complexGeodesic_iff hh _).mpr ⟨(mem_hermOrth_iff h v u).mpr horth, hu⟩⟩

theorem orth_boundaryPole_readout {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) {u v : V}
    (hu : u ∈ VNull h) (hv : v ∈ VPos h) (horth : h u v = 0) :
    Projectivization.mk ℂ v (ne_zero_of_mem_VPos hv) ∈ positivePoles h ∧
      Projectivization.mk ℂ u (ne_zero_of_mem_VNull hu) ∈ boundaryChain h v :=
  ⟨(mk_mem_positivePoles_iff hh _).mpr hv,
   (mk_mem_boundaryChain_iff _).mpr ⟨(mem_hermOrth_iff h v u).mpr horth, hu⟩⟩

theorem orth_boundaryPair_readout {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {u v : V} (hu : u ∈ VNull h) (hv : v ∈ VNull h) (horth : h u v = 0) :
    Projectivization.mk ℂ u (ne_zero_of_mem_VNull hu) =
      Projectivization.mk ℂ v (ne_zero_of_mem_VNull hv) := by
  by_contra hne; exact hh.null_not_orthogonal hu hv hne horth

theorem orth_polePair_readout {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {u v : V} (hu : u ∈ VPos h)
    (hv : v ∈ VPos h) (horth : h u v = 0) :
    pairDen h u v ≠ 0 ∧ polarSpread h u v = 1 ∧ pairInv h u v = 0 :=
  have hpi : pairInv h u v = 0 := by rw [pairInv_def, horth, zero_mul, zero_div]
  have hd : pairDen h u v ≠ 0 := by
    rw [pairDen_def]; exact mul_ne_zero (self_ne_zero_of_mem_VPos hu) (self_ne_zero_of_mem_VPos hv)
  ⟨hd, by rw [polarSpread_def, quadrance_def, hpi, sub_zero], hpi⟩

end StrataAndRouting

section ProjectivePairAndQuadrance

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

theorem quadrance_eq_gramDet2_div (h : V →ₗ[K] V →ₗ⋆[K] K) {z w : V}
    (hz : h z z ≠ 0) (hw : h w w ≠ 0) : quadrance h z w = gramDet2 h z w / (h z z * h w w) := by
  have hden : h z z * h w w ≠ 0 := mul_ne_zero hz hw
  rw [quadrance_def, pairInv_def, gramDet2_def]; field_simp [hden]
theorem quadrance_eq_one_of_orth (h : V →ₗ[K] V →ₗ⋆[K] K) {z w : V}
    (hz : h z z ≠ 0) (hw : h w w ≠ 0) (horth : h z w = 0) :
    quadrance h z w = 1 := by
  rw [quadrance_eq_gramDet2_div h hz hw, gramDet2_def, horth, zero_mul, sub_zero,
    div_self (mul_ne_zero hz hw)]
theorem quadrance_eq_zero_iff_gramDet2_eq_zero (h : V →ₗ[K] V →ₗ⋆[K] K) {z w : V}
    (hz : h z z ≠ 0) (hw : h w w ≠ 0) : quadrance h z w = 0 ↔ gramDet2 h z w = 0 := by
  rw [quadrance_eq_gramDet2_div h hz hw, div_eq_zero_iff]
  exact ⟨fun hd => hd.resolve_right (mul_ne_zero hz hw), Or.inl⟩

theorem gramDet2_eq_zero_iff_exists_radical {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z w : V} (hli : LinearIndependent K ![z, w]) :
    gramDet2 h z w = 0 ↔ ∃ x ∈ Submodule.span K ({z, w} : Set V),
      x ≠ 0 ∧ ∀ y ∈ Submodule.span K ({z, w} : Set V), h x y = 0 := by
  constructor
  · intro hdet; by_cases hzz : h z z = 0
    · have hzw : h z w = 0 := (mul_eq_zero.mp (by
        rw [gramDet2_def, hzz, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet)).elim id
        (fun h2 => hh.eq_zero_comm.mpr h2)
      refine ⟨z, Submodule.subset_span (by simp), hli.ne_zero 0, fun y hy => ?_⟩
      rcases Submodule.mem_span_pair.mp hy with ⟨c, d, rfl⟩; simp [hzz, hzw]
    · set x : V := h z z • w - h w z • z
      have hxz : h x z = 0 := by simp [x]; ring
      have hxw : h x w = 0 := by simp [x]; rw [gramDet2_def] at hdet; linear_combination hdet
      refine ⟨x, Submodule.mem_span_pair.mpr ⟨-h w z, h z z, by rw [neg_smul, add_comm,
        ← sub_eq_add_neg]⟩, fun hx0 => hzz ((LinearIndependent.pair_iff.mp hli (-h w z) (h z z)
        (by rw [neg_smul, add_comm, ← sub_eq_add_neg]; exact hx0)).2), fun y hy => ?_⟩
      rcases Submodule.mem_span_pair.mp hy with ⟨c, d, rfl⟩; simp [hxz, hxw]
  · rintro ⟨x, hx_span, hx_ne, hrad⟩; rcases Submodule.mem_span_pair.mp hx_span with ⟨s, t, hst⟩
    have hst_ne : s ≠ 0 ∨ t ≠ 0 := by
      by_contra h0; push Not at h0; exact hx_ne (by simp [← hst, h0.1, h0.2])
    have hxz := hrad z (Submodule.subset_span (by simp))
    have hxw := hrad w (Submodule.subset_span (by simp))
    simp only [← hst, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at hxz hxw
    exact hst_ne.elim
      (fun hs => (mul_eq_zero.mp (show s * gramDet2 h z w = 0 by
        rw [gramDet2_def]; linear_combination h w w * hxz - h w z * hxw)).resolve_left hs)
      (fun ht => (mul_eq_zero.mp (show t * gramDet2 h z w = 0 by
        rw [gramDet2_def]; linear_combination -h z w * hxz + h z z * hxw)).resolve_left ht)

/-- Null-join witness vector `a * w - h(w, z) * z` where `a = h(z, z)`. -/
def nullJoinWitness (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) : V := h z z • w - h w z • z
theorem nullJoinWitness_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) :
    nullJoinWitness h z w = h z z • w - h w z • z := by rfl
theorem self_nullJoinWitness {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (z w : V) :
    h (nullJoinWitness h z w) (nullJoinWitness h z w) = h z z * gramDet2 h z w := by
  simp only [nullJoinWitness_def, map_sub, LinearMap.sub_apply, form_smul_smul,
    hh.self_star z, hh.star_apply w z, gramDet2_def]; ring
theorem nullJoinWitness_mem_span (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) :
    nullJoinWitness h z w ∈ Submodule.span K ({z, w} : Set V) :=
  Submodule.mem_span_pair.mpr ⟨-h w z, h z z,
    by rw [nullJoinWitness_def, neg_smul, add_comm, ← sub_eq_add_neg]⟩
theorem nullJoinWitness_self_eq_zero {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z w : V} (hg : gramDet2 h z w = 0) :
    h (nullJoinWitness h z w) (nullJoinWitness h z w) = 0 := by
  rw [self_nullJoinWitness hh z w, hg, mul_zero]

theorem nullJoinWitness_eq_zero_iff_mk_eq (h : V →ₗ[K] V →ₗ⋆[K] K) {z w : V}
    (hzz : h z z ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    nullJoinWitness h z w = 0 ↔ Projectivization.mk K z hz = Projectivization.mk K w hw := by
  rw [nullJoinWitness_def, sub_eq_zero, Projectivization.mk_eq_mk_iff]
  refine ⟨fun heq => ?_, fun ⟨a, ha⟩ => ?_⟩
  · have hwz : h w z ≠ 0 := fun h0 =>
      hw ((smul_eq_zero.mp (by rw [h0, zero_smul] at heq; exact heq)).resolve_left hzz)
    refine ⟨Units.mk0 (h z z / h w z) (div_ne_zero hzz hwz), ?_⟩
    change (h z z / h w z) • w = z
    rw [show h z z / h w z = (h w z)⁻¹ * h z z by rw [div_eq_inv_mul, mul_comm], ← smul_smul, heq,
      inv_smul_smul₀ hwz]
  · have ha' : (a : K) • w = z := ha
    have hzz' : h z z = (a : K) * h w z := by
      rw [congrArg (fun x => h x z) ha'.symm, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hzz', mul_comm, ← smul_smul, ha']

theorem nullJoinWitness_ne_zero (h : V →ₗ[K] V →ₗ⋆[K] K) {z w : V} (hzz : h z z ≠ 0)
    (hz : z ≠ 0) (hw : w ≠ 0) (hne : Projectivization.mk K z hz ≠ Projectivization.mk K w hw) :
    nullJoinWitness h z w ≠ 0 := mt (nullJoinWitness_eq_zero_iff_mk_eq h hzz hz hw).mp hne

theorem nullJoinWitness_mem_boundaryCH2 {W : Type*} [AddCommGroup W] [Module ℂ W]
    {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) {z w : W} (hzz : h z z ≠ 0)
    (hww : h w w ≠ 0) (hne : Projectivization.mk ℂ z (fun h0 => hzz (by simp [h0])) ≠
      Projectivization.mk ℂ w (fun h0 => hww (by simp [h0]))) (hg : gramDet2 h z w = 0) :
    ∃ hv : nullJoinWitness h z w ≠ 0,
      Projectivization.mk ℂ (nullJoinWitness h z w) hv ∈ boundaryCH2 h ∧
        nullJoinWitness h z w ∈ Submodule.span ℂ ({z, w} : Set W) :=
  let hv := nullJoinWitness_ne_zero h hzz _ _ hne
  ⟨hv, (mk_mem_boundaryCH2_iff hv).mpr ((mem_VNull_iff h _).mpr
    ⟨hv, nullJoinWitness_self_eq_zero hh hg⟩), nullJoinWitness_mem_span h z w⟩

end ProjectivePairAndQuadrance

section GeodesicsAndPolarity

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

theorem hermOrth_smul (h : V →ₗ[K] V →ₗ⋆[K] K) {lam : K} (hlam : lam ≠ 0) (p : V) :
    hermOrth h (lam • p) = hermOrth h p := by
  ext z; simp only [mem_hermOrth_iff, map_smulₛₗ, smul_eq_mul]
  exact mul_eq_zero_iff_left ((star_ne_zero_iff lam).mpr hlam)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem complexGeodesic_smul {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {lam : ℂ} (hlam : lam ≠ 0) (p : W) : complexGeodesic h (lam • p) = complexGeodesic h p := by
  ext x; induction x using Projectivization.ind with | h z hz =>
    rw [mk_mem_complexGeodesic_iff hh, mk_mem_complexGeodesic_iff hh, hermOrth_smul h hlam]
theorem boundaryChain_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {lam : ℂ} (hlam : lam ≠ 0) (p : W) :
    boundaryChain h (lam • p) = boundaryChain h p := by
  ext x; induction x using Projectivization.ind with | h z hz =>
    rw [mk_mem_boundaryChain_iff, mk_mem_boundaryChain_iff, hermOrth_smul h hlam]
theorem mk_mem_boundaryChain_iff_eq_zero (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {p x : W} (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ boundaryChain h p ↔ h x x = 0 ∧ h x p = 0 := by
  rw [mk_mem_boundaryChain_iff, mem_hermOrth_iff, mem_VNull_iff]
  exact ⟨fun ⟨hxp, _, hxx⟩ => ⟨hxx, hxp⟩, fun ⟨hxx, hxp⟩ => ⟨hxp, hx, hxx⟩⟩
theorem polarSpread_eq_gramDet2_div (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {p q : W}
    (hp : h p p ≠ 0) (hq : h q q ≠ 0) : polarSpread h p q = gramDet2 h p q / (h p p * h q q) := by
  rw [polarSpread_def, quadrance_eq_gramDet2_div h hp hq]
theorem hermOrthSubmodule_span_pair (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (u v : W) :
    hermOrthSubmodule h (Submodule.span ℂ ({u, v} : Set W)) = hermOrth h u ⊓ hermOrth h v := by
  ext x; simp only [mem_hermOrthSubmodule_iff, Submodule.mem_inf, mem_hermOrth_iff]
  refine ⟨fun hx => ⟨hx u (Submodule.subset_span (by simp)),
    hx v (Submodule.subset_span (by simp))⟩, fun ⟨hu, hv⟩ w hw => ?_⟩
  rcases Submodule.mem_span_pair.mp hw with ⟨c, d, rfl⟩; simp [hu, hv]
private theorem mem_hermOrth_span_pair_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {u v x : W} :
    x ∈ hermOrthSubmodule h (Submodule.span ℂ ({u, v} : Set W)) ↔ h x u = 0 ∧ h x v = 0 := by
  rw [hermOrthSubmodule_span_pair, Submodule.mem_inf, mem_hermOrth_iff, mem_hermOrth_iff]
private theorem boundaryChain_of_orth {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {ξ p : W} (hξ : ξ ∈ VNull h) (h0 : h p ξ = 0) :
    Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ∈ boundaryChain h p :=
  (mk_mem_boundaryChain_iff _).mpr ⟨(mem_hermOrth_iff h p ξ).mpr (hh.eq_zero_comm.mp h0), hξ⟩
private theorem mem_hermOrth_span_of_boundaryChain {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : IsHermitianForm h) {ξ η p : W} (hξ : ξ ≠ 0) (hη : η ≠ 0)
    (h1 : Projectivization.mk ℂ ξ hξ ∈ boundaryChain h p)
    (h2 : Projectivization.mk ℂ η hη ∈ boundaryChain h p) :
    p ∈ hermOrthSubmodule h (Submodule.span ℂ ({ξ, η} : Set W)) :=
  mem_hermOrth_span_pair_iff.mpr
    ⟨hh.eq_zero_comm.mp ((mem_hermOrth_iff h p ξ).mp ((mk_mem_boundaryChain_iff hξ).mp h1).1),
     hh.eq_zero_comm.mp ((mem_hermOrth_iff h p η).mp ((mk_mem_boundaryChain_iff hη).mp h2).1)⟩

theorem finrank_hermOrthSubmodule_span_pair {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : HasSignature21 h) {u v : W} (hli : LinearIndependent ℂ ![u, v]) :
    Module.finrank ℂ (hermOrthSubmodule h (Submodule.span ℂ ({u, v} : Set W))) = 1 := by
  let _ : FiniteDimensional ℂ W := hh.finiteDimensional
  let phi : W →ₗ[ℂ] (Fin 2 → ℂ) := ⟨⟨fun x => ![h x u, h x v], fun x y => by
    ext i; fin_cases i <;> simp⟩, fun c x => by ext i; fin_cases i <;> simp⟩
  have hker : LinearMap.ker phi = hermOrthSubmodule h (Submodule.span ℂ ({u, v} : Set W)) := by
    ext x; rw [LinearMap.mem_ker, mem_hermOrth_span_pair_iff]
    exact ⟨fun hx => ⟨congrFun hx 0, congrFun hx 1⟩,
      fun ⟨hu, hv⟩ => by ext i; fin_cases i <;> simp [phi, hu, hv]⟩
  have hrange_top : LinearMap.range phi = ⊤ := by
    by_contra hne
    have hfin := Submodule.finrank_lt hne; rw [Module.finrank_fin_fun] at hfin
    obtain ⟨a, b, hab_ne, hab_eq⟩ :
        ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ y ∈ LinearMap.range phi, a * y 0 + b * y 1 = 0 := by
      by_cases hbot : LinearMap.range phi = ⊥
      · exact ⟨1, 0, Or.inl one_ne_zero, fun y hy => by
          rw [hbot, Submodule.mem_bot] at hy; simp [hy]⟩
      · obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hspan : Submodule.span ℂ {w} = LinearMap.range phi := Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)) (by
            have h0 : Module.finrank ℂ (LinearMap.range phi) ≠ 0 :=
              fun hz => hbot (Submodule.finrank_eq_zero.mp hz)
            rw [finrank_span_singleton hw_ne]; omega)
        refine ⟨-w 1, w 0, ?_, fun y hy => ?_⟩
        · by_contra h0; push Not at h0; apply hw_ne
          ext i; fin_cases i <;> [exact h0.2; exact neg_eq_zero.mp h0.1]
        · rw [← hspan, Submodule.mem_span_singleton] at hy; rcases hy with ⟨c, rfl⟩
          simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hcf := LinearIndependent.pair_iff.mp hli (star a) (star b) (hh.nondegenerate_right
      fun x => by simpa [phi, map_add, map_smulₛₗ, smul_eq_mul] using hab_eq (phi x) ⟨x, rfl⟩)
    exact hab_ne.elim (fun ha => (star_ne_zero_iff a).mpr ha hcf.1)
      (fun hb => (star_ne_zero_iff b).mpr hb hcf.2)
  have hrk := LinearMap.finrank_range_add_finrank_ker phi
  rw [hrange_top, finrank_top, Module.finrank_fin_fun, hker, hh.finrank_eq_three] at hrk; omega

theorem gramDet3_of_orth_pair {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {u v v₀ : W} (h0u : h v₀ u = 0) (h0v : h v₀ v = 0) :
    gramDet3 h u v v₀ = gramDet2 h u v * h v₀ v₀ := by
  have hu0 := hh.eq_zero_comm.mp h0u; have hv0 := hh.eq_zero_comm.mp h0v
  rw [gramDet3_def, Matrix.det_fin_three]
  simp only [gramMatrix3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    hu0, hv0, h0u, h0v, gramDet2_def]; ring

private theorem linearIndependent_three_of_not_mem_span {u v w : W}
    (hli : LinearIndependent ℂ ![u, v]) (hw : w ∉ Submodule.span ℂ ({u, v} : Set W)) :
    LinearIndependent ℂ ![u, v, w] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hsum : c 0 • u + c 1 • v + c 2 • w = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
  have hc2 : c 2 = 0 := by
    by_contra h2; apply hw; rw [Submodule.mem_span_pair]; refine ⟨-(c 0 / c 2), -(c 1 / c 2), ?_⟩
    rw [← inv_smul_smul₀ h2 w, eq_neg_of_add_eq_zero_right hsum, smul_neg, smul_add, smul_smul,
      smul_smul, neg_add]; simp only [div_eq_inv_mul, mul_comm, neg_smul]
  rw [hc2, zero_smul, add_zero] at hsum
  have hc01 := LinearIndependent.pair_iff.mp hli (c 0) (c 1) hsum
  fin_cases i <;> [exact hc01.1; exact hc01.2; exact hc2]

private theorem gramDet2_im_eq_zero {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (p q : W) : (gramDet2 h p q).im = 0 := by
  rw [gramDet2_def, ← pairDen_def, ← pairNum_def, pairDen_def, hh.pairNum_eq_normSq p q,
    hh.self_eq_ofReal p, hh.self_eq_ofReal q, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_im]

private theorem hermOrth_pair_span_singleton {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q v₀ : W} (hli : LinearIndependent ℂ ![p, q])
    (hv₀ : v₀ ∈ hermOrthSubmodule h (Submodule.span ℂ ({p, q} : Set W))) (hv₀_ne : v₀ ≠ 0) :
    Submodule.span ℂ {v₀} = hermOrthSubmodule h (Submodule.span ℂ ({p, q} : Set W)) := by
  let _ : FiniteDimensional ℂ W := hh.finiteDimensional
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀))
    (by rw [finrank_span_singleton hv₀_ne, finrank_hermOrthSubmodule_span_pair hh hli])

private theorem hermOrth_pair_gen {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hli : LinearIndependent ℂ ![p, q]) :
    ∃ v₀ : W, v₀ ≠ 0 ∧ h v₀ p = 0 ∧ h v₀ q = 0 ∧
      Submodule.span ℂ {v₀} = hermOrthSubmodule h (Submodule.span ℂ ({p, q} : Set W)) := by
  have hnb : hermOrthSubmodule h (Submodule.span ℂ ({p, q} : Set W)) ≠ ⊥ := fun hb => by
    have hfin := finrank_hermOrthSubmodule_span_pair hh hli; rw [hb, finrank_bot] at hfin; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
  have ho := mem_hermOrth_span_pair_iff.mp hv₀_mem
  exact ⟨v₀, hv₀_ne, ho.1, ho.2, hermOrth_pair_span_singleton hh hli hv₀_mem hv₀_ne⟩

private theorem gramDet3_re_lt_zero_of_not_span {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q v₀ : W} (hli : LinearIndependent ℂ ![p, q])
    (hnot : v₀ ∉ Submodule.span ℂ ({p, q} : Set W)) : (gramDet3 h p q v₀).re < 0 :=
  lt_of_le_of_ne (hh.gramDet3_re_nonpos p q v₀) (fun heq =>
    ((hh.gramDet3_eq_zero_iff p q v₀).not.mpr
      (not_not.mpr (linearIndependent_three_of_not_mem_span hli hnot)))
      (Complex.ext heq (hh.gramDet3_im_eq_zero p q v₀)))

private theorem exists_gen_hermOrth_pair {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hli : LinearIndependent ℂ ![p, q]) :
    ∃ (v₀ : W) (hv₀_ne : v₀ ≠ 0), h v₀ p = 0 ∧ h v₀ q = 0 ∧
      ∀ x ∈ complexGeodesic h p ∪ boundaryChain h p,
        x ∈ complexGeodesic h q ∪ boundaryChain h q → x = Projectivization.mk ℂ v₀ hv₀_ne := by
  obtain ⟨v₀, hv₀_ne, h0p, h0q, hspan⟩ := hermOrth_pair_gen hh hli
  refine ⟨v₀, hv₀_ne, h0p, h0q, fun x hxp hxq => ?_⟩
  induction x using Projectivization.ind with | h z hz =>
    have hg (r) (hr : Projectivization.mk ℂ z hz ∈ complexGeodesic h r ∪ boundaryChain h r) :
        z ∈ hermOrth h r := hr.elim (fun g => ((mk_mem_complexGeodesic_iff
      hh.isHermitian hz).mp g).1) (fun b => ((mk_mem_boundaryChain_iff hz).mp b).1)
    exact mk_eq_of_mem_span_singleton hv₀_ne hz (hspan ▸ mem_hermOrth_span_pair_iff.mpr
      ⟨(mem_hermOrth_iff h p z).mp (hg p hxp), (mem_hermOrth_iff h q z).mp (hg q hxq)⟩)

private theorem gramDet2_mul_self_lt_zero {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q v₀ : W} (hli : LinearIndependent ℂ ![p, q]) (hv₀_ne : v₀ ≠ 0)
    (h0p : h v₀ p = 0) (h0q : h v₀ q = 0) (hdet_ne : (gramDet2 h p q).re ≠ 0) :
    (gramDet2 h p q).re * (h v₀ v₀).re < 0 := by
  have hlt := gramDet3_re_lt_zero_of_not_span hh hli (fun hmem => hdet_ne (by
    rw [(gramDet2_eq_zero_iff_exists_radical hh.isHermitian hli).mpr ⟨v₀, hmem, hv₀_ne,
      fun y hy => by rcases Submodule.mem_span_pair.mp hy with ⟨c, d, rfl⟩; simp [h0p, h0q]⟩,
      Complex.zero_re]))
  rwa [gramDet3_of_orth_pair hh.isHermitian h0p h0q, hh.isHermitian.self_eq_ofReal v₀,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hlt

private theorem geodesic_trichotomy {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hli : LinearIndependent ℂ ![p, q]) :
    (0 < (gramDet2 h p q).re ↔
      ∃! x : Projectivization ℂ W, x ∈ complexGeodesic h p ∩ complexGeodesic h q) ∧
    ((gramDet2 h p q).re = 0 ↔
      ∃! x : Projectivization ℂ W, x ∈ boundaryChain h p ∩ boundaryChain h q) ∧
    ((gramDet2 h p q).re < 0 ↔ (complexGeodesic h p ∪ boundaryChain h p) ∩
      (complexGeodesic h q ∪ boundaryChain h q) = ∅) := by
  obtain ⟨v₀, hv₀_ne, h0p, h0q, huniq⟩ := exists_gen_hermOrth_pair hh hli
  have hpos_f : 0 < (gramDet2 h p q).re →
      ∃! x : Projectivization ℂ W, x ∈ complexGeodesic h p ∩ complexGeodesic h q := fun hp => by
    have hn : v₀ ∈ VNeg h := (mem_VNeg_iff h v₀).mpr (by
      have := gramDet2_mul_self_lt_zero hh hli hv₀_ne h0p h0q (ne_of_gt hp); nlinarith)
    exact ⟨Projectivization.mk ℂ v₀ hv₀_ne,
      ⟨(mk_mem_complexGeodesic_iff hh.isHermitian hv₀_ne).mpr ⟨(mem_hermOrth_iff h p v₀).mpr h0p,
        hn⟩, (mk_mem_complexGeodesic_iff hh.isHermitian hv₀_ne).mpr ⟨(mem_hermOrth_iff h q v₀).mpr
        h0q, hn⟩⟩, fun y hy => huniq y (Or.inl hy.1) (Or.inl hy.2)⟩
  have hzero_f : (gramDet2 h p q).re = 0 →
      ∃! x : Projectivization ℂ W, x ∈ boundaryChain h p ∩ boundaryChain h q := fun hz => by
    obtain ⟨u, hu_span, hu_ne, hu_rad⟩ := (gramDet2_eq_zero_iff_exists_radical
      hh.isHermitian hli).mp (Complex.ext hz (gramDet2_im_eq_zero hh.isHermitian p q))
    have hu_null : u ∈ VNull h := (mem_VNull_iff h u).mpr ⟨hu_ne, hu_rad u hu_span⟩
    have hv₀_null : v₀ ∈ VNull h := by
      have heq := huniq (Projectivization.mk ℂ u hu_ne)
        (Or.inr ((mk_mem_boundaryChain_iff hu_ne).mpr ⟨(mem_hermOrth_iff h p u).mpr
          (hu_rad p (Submodule.subset_span (by simp))), hu_null⟩))
        (Or.inr ((mk_mem_boundaryChain_iff hu_ne).mpr ⟨(mem_hermOrth_iff h q u).mpr
          (hu_rad q (Submodule.subset_span (by simp))), hu_null⟩))
      rwa [← mk_mem_boundaryCH2_iff hv₀_ne, ← heq, mk_mem_boundaryCH2_iff hu_ne]
    exact ⟨Projectivization.mk ℂ v₀ hv₀_ne,
      ⟨boundaryChain_of_orth hh.isHermitian hv₀_null (hh.isHermitian.eq_zero_comm.mp h0p),
       boundaryChain_of_orth hh.isHermitian hv₀_null (hh.isHermitian.eq_zero_comm.mp h0q)⟩,
      fun y hy => huniq y (Or.inr hy.1) (Or.inr hy.2)⟩
  have hneg_f : (gramDet2 h p q).re < 0 → (complexGeodesic h p ∪ boundaryChain h p) ∩
      (complexGeodesic h q ∪ boundaryChain h q) = ∅ := fun hn => by
    have hv₀_pos : v₀ ∈ VPos h := (mem_VPos_iff h v₀).mpr (by
      have := gramDet2_mul_self_lt_zero hh hli hv₀_ne h0p h0q (ne_of_lt hn); nlinarith)
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxp hxq; rw [huniq x hxp hxq] at hxp; rcases hxp with hg | hb
    · linarith [(mem_VNeg_iff h v₀).mp ((mk_mem_complexGeodesic_iff hh.isHermitian hv₀_ne).mp
        hg).2, (mem_VPos_iff h v₀).mp hv₀_pos]
    · have h0 := ((mem_VNull_iff h v₀).mp ((mk_mem_boundaryChain_iff hv₀_ne).mp hb).2).2
      have hpos := (mem_VPos_iff h v₀).mp hv₀_pos; rw [h0, Complex.zero_re] at hpos; linarith
  have hdisj : (∃! x, x ∈ complexGeodesic h p ∩ complexGeodesic h q) →
      (∃! y, y ∈ boundaryChain h p ∩ boundaryChain h q) → False := by
    rintro ⟨x, hx, _⟩ ⟨y, hy, _⟩
    have hvn := (mem_VNeg_iff h v₀).mp ((mk_mem_complexGeodesic_iff hh.isHermitian hv₀_ne).mp
      (huniq x (Or.inl hx.1) (Or.inl hx.2) ▸ hx.1)).2
    rw [((mem_VNull_iff h v₀).mp ((mk_mem_boundaryChain_iff hv₀_ne).mp (huniq y (Or.inr hy.1)
      (Or.inr hy.2) ▸ hy.1)).2).2, Complex.zero_re] at hvn; linarith
  have hnA : (∃! x, x ∈ complexGeodesic h p ∩ complexGeodesic h q) → (complexGeodesic h p ∪
      boundaryChain h p) ∩ (complexGeodesic h q ∪ boundaryChain h q) ≠ ∅ := fun ⟨_, hx, _⟩ he =>
    Set.eq_empty_iff_forall_notMem.mp he _ ⟨Or.inl hx.1, Or.inl hx.2⟩
  have hnB : (∃! x, x ∈ boundaryChain h p ∩ boundaryChain h q) → (complexGeodesic h p ∪
      boundaryChain h p) ∩ (complexGeodesic h q ∪ boundaryChain h q) ≠ ∅ := fun ⟨_, hx, _⟩ he =>
    Set.eq_empty_iff_forall_notMem.mp he _ ⟨Or.inr hx.1, Or.inr hx.2⟩
  refine ⟨⟨hpos_f, fun hA => ?_⟩, ⟨hzero_f, fun hB => ?_⟩, ⟨hneg_f, fun he => ?_⟩⟩
  · rcases lt_trichotomy (gramDet2 h p q).re 0 with hlt | heq | hgt
    exacts [absurd (hneg_f hlt) (hnA hA), (hdisj hA (hzero_f heq)).elim, hgt]
  · rcases lt_trichotomy (gramDet2 h p q).re 0 with hlt | heq | hgt
    exacts [absurd (hneg_f hlt) (hnB hB), heq, (hdisj (hpos_f hgt) hB).elim]
  · rcases lt_trichotomy (gramDet2 h p q).re 0 with hlt | heq | hgt
    exacts [hlt, absurd he (hnB (hzero_f heq)), absurd he (hnA (hpos_f hgt))]

theorem polarSpread_sign_eq_gramDet2 {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {p q : W} (hp : p ∈ VPos h) (hq : q ∈ VPos h) :
    (polarSpread h p q).re = (gramDet2 h p q).re / ((h p p).re * (h q q).re) ∧
      (0 < (gramDet2 h p q).re ↔ 0 < (polarSpread h p q).re) ∧
      ((gramDet2 h p q).re = 0 ↔ polarSpread h p q = 0) ∧
      ((gramDet2 h p q).re < 0 ↔ (polarSpread h p q).re < 0) := by
  have hden_pos : 0 < (h p p).re * (h q q).re :=
    mul_pos ((mem_VPos_iff h p).mp hp) ((mem_VPos_iff h q).mp hq)
  have hps : polarSpread h p q = ((gramDet2 h p q).re / ((h p p).re * (h q q).re) : ℝ) := by
    rw [polarSpread_eq_gramDet2_div h (self_ne_zero_of_mem_VPos hp) (self_ne_zero_of_mem_VPos hq),
      show gramDet2 h p q = ((gramDet2 h p q).re : ℂ) from Complex.ext rfl
        (gramDet2_im_eq_zero hh p q), hh.self_eq_ofReal p, hh.self_eq_ofReal q]; push_cast; rfl
  have hre : (polarSpread h p q).re = (gramDet2 h p q).re / ((h p p).re * (h q q).re) := by
    rw [hps, Complex.ofReal_re]
  refine ⟨hre, by rw [hre, lt_div_iff₀ hden_pos, zero_mul], ?_,
    by rw [hre, div_lt_iff₀ hden_pos, zero_mul]⟩
  rw [hps, Complex.ofReal_eq_zero, div_eq_zero_iff]
  exact ⟨Or.inl, fun hz => hz.resolve_right (ne_of_gt hden_pos)⟩

theorem geodesic_position_pos_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hp : p ∈ VPos h) (hq : q ∈ VPos h) (hli : LinearIndependent ℂ ![p, q]) :
    (0 < (gramDet2 h p q).re ↔
      ∃! x : Projectivization ℂ W, x ∈ complexGeodesic h p ∩ complexGeodesic h q) ∧
    (0 < (polarSpread h p q).re ↔
      ∃! x : Projectivization ℂ W, x ∈ complexGeodesic h p ∩ complexGeodesic h q) :=
  ⟨(geodesic_trichotomy hh hli).1, (polarSpread_sign_eq_gramDet2
    hh.isHermitian hp hq).2.1.symm.trans (geodesic_trichotomy hh hli).1⟩

theorem geodesic_position_zero_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hp : p ∈ VPos h) (hq : q ∈ VPos h) (hli : LinearIndependent ℂ ![p, q]) :
    ((gramDet2 h p q).re = 0 ↔
      ∃! x : Projectivization ℂ W, x ∈ boundaryChain h p ∩ boundaryChain h q) ∧
    (polarSpread h p q = 0 ↔
      ∃! x : Projectivization ℂ W, x ∈ boundaryChain h p ∩ boundaryChain h q) :=
  ⟨(geodesic_trichotomy hh hli).2.1, (polarSpread_sign_eq_gramDet2
    hh.isHermitian hp hq).2.2.1.symm.trans (geodesic_trichotomy hh hli).2.1⟩

theorem geodesic_position_neg_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hp : p ∈ VPos h) (hq : q ∈ VPos h) (hli : LinearIndependent ℂ ![p, q]) :
    ((gramDet2 h p q).re < 0 ↔ (complexGeodesic h p ∪ boundaryChain h p) ∩
      (complexGeodesic h q ∪ boundaryChain h q) = ∅) ∧
    ((polarSpread h p q).re < 0 ↔ (complexGeodesic h p ∪ boundaryChain h p) ∩
      (complexGeodesic h q ∪ boundaryChain h q) = ∅) :=
  ⟨(geodesic_trichotomy hh hli).2.2, (polarSpread_sign_eq_gramDet2
    hh.isHermitian hp hq).2.2.2.symm.trans (geodesic_trichotomy hh hli).2.2⟩

theorem geodesic_orth_interior_intersection {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hp : p ∈ VPos h) (hq : q ∈ VPos h) (hli : LinearIndependent ℂ ![p, q]) :
    (h p q = 0 ↔ polarSpread h p q = 1) ∧ (h p q = 0 →
      ∃! x : Projectivization ℂ W, x ∈ complexGeodesic h p ∩ complexGeodesic h q) := by
  refine ⟨?_, fun horth => (geodesic_position_pos_iff hh hp hq hli).1.mp ?_⟩
  · rw [polarSpread_def, quadrance_def, sub_eq_self, pairInv_def, div_eq_zero_iff, mul_eq_zero,
      hh.isHermitian.eq_zero_comm (z := p) (w := q), or_self]
    exact ⟨Or.inl, fun hd => hd.resolve_right
      (mul_ne_zero (self_ne_zero_of_mem_VPos hp) (self_ne_zero_of_mem_VPos hq))⟩
  · rw [gramDet2_def, horth, zero_mul, sub_zero, hh.isHermitian.self_eq_ofReal p,
      hh.isHermitian.self_eq_ofReal q, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos ((mem_VPos_iff h p).mp hp) ((mem_VPos_iff h q).mp hq)

theorem unique_chain_through_boundary_points {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {ξ η : W} (hξ : ξ ∈ VNull h) (hη : η ∈ VNull h)
    (hne : Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ≠
      Projectivization.mk ℂ η (ne_zero_of_mem_VNull hη)) :
    ∃! P : Projectivization ℂ W, P ∈ positivePoles h ∧ ∃ (p : W) (hp : p ≠ 0),
      P = Projectivization.mk ℂ p hp ∧
        Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ∈ boundaryChain h p ∧
        Projectivization.mk ℂ η (ne_zero_of_mem_VNull hη) ∈ boundaryChain h p := by
  have hξ_ne := ne_zero_of_mem_VNull hξ; have hη_ne := ne_zero_of_mem_VNull hη
  have hli := (linearIndependent_pair_iff_mk_ne hξ_ne hη_ne).mpr hne
  have hξη : h ξ η ≠ 0 := hh.null_not_orthogonal hξ hη hne
  obtain ⟨p, hp_ne, hp_orth1, hp_orth2, hspan⟩ := hermOrth_pair_gen hh hli
  have hp_not : p ∉ Submodule.span ℂ ({ξ, η} : Set W) := fun hmem => by
    rcases Submodule.mem_span_pair.mp hmem with ⟨a, b, rfl⟩
    have h1 := hp_orth1; have h2 := hp_orth2
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      self_eq_zero_of_mem_VNull hξ, self_eq_zero_of_mem_VNull hη, mul_zero, zero_add,
      add_zero] at h1 h2
    exact hp_ne (by simp [(mul_eq_zero.mp h2).resolve_right hξη,
      (mul_eq_zero.mp h1).resolve_right (mt hh.isHermitian.eq_zero_comm.mp hξη)])
  have hdet3_lt := gramDet3_re_lt_zero_of_not_span hh hli hp_not
  rw [gramDet3_of_orth_pair hh.isHermitian hp_orth1 hp_orth2, gramDet2_def,
    self_eq_zero_of_mem_VNull hξ, zero_mul, zero_sub, ← pairNum_def,
    hh.isHermitian.pairNum_eq_normSq ξ η, hh.isHermitian.self_eq_ofReal p, neg_mul,
    ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re] at hdet3_lt
  have hnorm_pos : 0 < ‖h ξ η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξη)
  exact ⟨Projectivization.mk ℂ p hp_ne,
    ⟨(mk_mem_positivePoles_iff hh.isHermitian hp_ne).mpr ((mem_VPos_iff h p).mpr (by nlinarith)),
     p, hp_ne, rfl, boundaryChain_of_orth hh.isHermitian hξ hp_orth1,
     boundaryChain_of_orth hh.isHermitian hη hp_orth2⟩,
    fun P' ⟨_, p', hp'_ne, hP', hcξ, hcη⟩ => hP'.trans (mk_eq_of_mem_span_singleton hp_ne hp'_ne
      (hspan ▸ mem_hermOrth_span_of_boundaryChain hh.isHermitian hξ_ne hη_ne hcξ hcη))⟩

theorem unique_chain_pole_mem_hermOrthSubmodule {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {ξ η p : W} (hξ : ξ ∈ VNull h) (hη : η ∈ VNull h) (hp : p ≠ 0)
    (hne : Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ≠
      Projectivization.mk ℂ η (ne_zero_of_mem_VNull hη)) :
    (p ∈ VPos h ∧ Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ∈ boundaryChain h p ∧
      Projectivization.mk ℂ η (ne_zero_of_mem_VNull hη) ∈ boundaryChain h p) ↔
      p ∈ hermOrthSubmodule h (Submodule.span ℂ ({ξ, η} : Set W)) := by
  have hξ_ne := ne_zero_of_mem_VNull hξ; have hη_ne := ne_zero_of_mem_VNull hη
  refine ⟨fun ⟨_, h1, h2⟩ => mem_hermOrth_span_of_boundaryChain hh.isHermitian hξ_ne hη_ne h1 h2,
    fun hp_mem => ?_⟩
  obtain ⟨_, ⟨hP_pos, p₀, hp₀_ne, hp₀_eq, h1₀, h2₀⟩, _⟩ :=
    unique_chain_through_boundary_points hh hξ hη hne
  have hP_eq : Projectivization.mk ℂ p₀ hp₀_ne = Projectivization.mk ℂ p hp :=
    mk_eq_of_mem_span_singleton hp hp₀_ne
      ((hermOrth_pair_span_singleton hh ((linearIndependent_pair_iff_mk_ne hξ_ne hη_ne).mpr hne)
        hp_mem hp) ▸ mem_hermOrth_span_of_boundaryChain hh.isHermitian hξ_ne hη_ne h1₀ h2₀)
  have hp_orth := mem_hermOrth_span_pair_iff.mp hp_mem
  exact ⟨by rw [← mk_mem_positivePoles_iff hh.isHermitian hp, ← hP_eq, ← hp₀_eq]; exact hP_pos,
    boundaryChain_of_orth hh.isHermitian hξ hp_orth.1,
    boundaryChain_of_orth hh.isHermitian hη hp_orth.2⟩

end GeodesicsAndPolarity

end

end Papers.arxiv_2606_26129
