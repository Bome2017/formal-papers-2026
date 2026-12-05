module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongchang Li, Zhihao Zhu, Weijun Fang, Jun
   Zhang, Sihuang Hu, "Duality and Reverse Self-Dual Constructions for Hyperderivative
   Reed-Solomon Codes", arXiv:2607.19905 (v1), https://arxiv.org/abs/2607.19905. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19905/README.md.
-/

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.FieldTheory.FunctionField.Differential.RatFunc.Residue

/-!
# Formal Residues on the Projective Line and Local Hasse–Taylor Expansions

Formal Laurent expansions and residues at finite points `a ∈ F` and at `∞` over a field `F`,
local Hasse–Taylor expansions of regular rational functions, the local pole residue formula, and
the residue theorem on `ℙ¹` (Section II.C, Theorem 7, `arXiv:2607.19905v1`),
built on `TauCeti`'s function-field places, expansions, and Weil differential `dx`.

## Main declarations

* `taylorPowerSeriesAlgHom`, `laurentAt`: local Taylor map and Laurent embedding at `a ∈ F`.
* `resAt`, `resInfty`: formal residues at `a ∈ F` and at `∞`.
* `ratHasseDerivAt`, `ratHasseDerivAt_mul`, `resAt_div_mul_X_sub_C_pow`: Hasse derivatives of
  regular rational functions, Leibniz rule, and local pole residue formula.
* `residue_sum_eq_zero`, `residue_sum_eq_zero_of_deg_le`, `residue_sum_eq_zero_of_splits`,
  `residue_sum_eq_zero_of_splits_of_deg_le`: the residue theorem on `ℙ¹` and `deg A ≤ deg B - 2`
  corollaries.
-/

public section

namespace Papers.arxiv_2607_19905

open Polynomial
open HahnSeries (single ofPowerSeries ofPowerSeries_apply ofPowerSeries_injective)
open TauCeti.Place (adicOfIrreducible degree_adicOfIrreducible_X_sub_C degree_infty infty
  ord_adicOfIrreducible_X_sub_C_self ord_infty_inv_X)
open scoped BigOperators LaurentSeries PowerSeries

section LocalLaurentAndResidues

variable {F : Type*} [Field F]

/-! ### Local Taylor series and Laurent embedding at `a ∈ F` -/

/-- The `F`-algebra homomorphism `F[X] →ₐ[F] PowerSeries F` sending `p(X)` to `p(a + T)`. -/
noncomputable def taylorPowerSeriesAlgHom (a : F) : F[X] →ₐ[F] PowerSeries F where
  toRingHom := Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.taylorAlgHom a).toRingHom
  commutes' c := by
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.algebraMap_eq,
      PowerSeries.algebraMap_eq]

/-- Defining formula for `taylorPowerSeriesAlgHom`. -/
theorem taylorPowerSeriesAlgHom_def (a : F) (p : F[X]) :
    taylorPowerSeriesAlgHom a p = ((p.taylor a : F[X]) : PowerSeries F) := (rfl)

/-- The `n`-th coefficient of `taylorPowerSeriesAlgHom a p` is `(∂^{(n)} p)(a)`. -/
@[simp, grind =]
theorem taylorPowerSeriesAlgHom_coeff (a : F) (p : F[X]) (n : ℕ) :
    (taylorPowerSeriesAlgHom a p).coeff n = (Polynomial.hasseDeriv n p).eval a := by
  rw [taylorPowerSeriesAlgHom_def, Polynomial.coeff_coe, Polynomial.taylor_coeff]

/-- The constant coefficient of `taylorPowerSeriesAlgHom a p` is `p.eval a`. -/
@[simp, grind =]
theorem constantCoeff_taylorPowerSeriesAlgHom (a : F) (p : F[X]) :
    PowerSeries.constantCoeff (taylorPowerSeriesAlgHom a p) = p.eval a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, taylorPowerSeriesAlgHom_coeff,
    Polynomial.hasseDeriv_zero, LinearMap.id_apply]

/-- `taylorPowerSeriesAlgHom a` sends `X - C a` to the indeterminate `PowerSeries.X`. -/
@[simp, grind =]
theorem taylorPowerSeriesAlgHom_X_sub_C (a : F) :
    taylorPowerSeriesAlgHom a (Polynomial.X - Polynomial.C a) = PowerSeries.X := by
  ext n; rw [taylorPowerSeriesAlgHom_coeff]
  rcases n with _ | _ | n <;>
    simp [Polynomial.hasseDeriv_X, Polynomial.hasseDeriv_C, PowerSeries.coeff_X]

/-- `taylorPowerSeriesAlgHom a` is injective. -/
theorem taylorPowerSeriesAlgHom_injective (a : F) :
    Function.Injective (taylorPowerSeriesAlgHom a) := by
  intro p q h
  have h1 : ((p.taylor a : F[X]) : PowerSeries F) = ((q.taylor a : F[X]) : PowerSeries F) := h
  refine Polynomial.taylor_injective a ?_
  ext n; simpa [Polynomial.coeff_coe] using congrArg (fun s : PowerSeries F ↦ s.coeff n) h1

/-- For `p ≠ 0`, `taylorPowerSeriesAlgHom a p` is nonzero in `LaurentSeries F`. -/
theorem coe_taylorPowerSeriesAlgHom_ne_zero (a : F) {p : F[X]} (hp : p ≠ 0) :
    ((taylorPowerSeriesAlgHom a p : PowerSeries F) : LaurentSeries F) ≠ 0 :=
  (map_ne_zero_iff (ofPowerSeries ℤ F) ofPowerSeries_injective).mpr fun h0 ↦
    hp (taylorPowerSeriesAlgHom_injective a (h0.trans (map_zero _).symm))

/-- The local Laurent series embedding `RatFunc F →+* LaurentSeries F` at `a ∈ F`. -/
noncomputable def laurentAt (a : F) : RatFunc F →+* LaurentSeries F :=
  ((adicOfIrreducible (irreducible_X_sub_C a)).laurentSeriesExpansion
    (degree_adicOfIrreducible_X_sub_C a) (ord_adicOfIrreducible_X_sub_C_self a)).toRingHom

/-- Defining formula for `laurentAt`. -/
theorem laurentAt_def (a : F) :
    laurentAt a = ((adicOfIrreducible (irreducible_X_sub_C a)).laurentSeriesExpansion
      (degree_adicOfIrreducible_X_sub_C a) (ord_adicOfIrreducible_X_sub_C_self a)).toRingHom :=
  (rfl)

/-- `laurentAt a` sends `RatFunc.C c` to `HahnSeries.C c`. -/
@[simp, grind =]
theorem laurentAt_C (a c : F) : laurentAt a (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_eq_C, laurentAt_def]
  exact (AlgHom.commutes _ c).trans (by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C])

/-- `laurentAt a` commutes with scalar multiplication by `F`. -/
@[simp, grind =]
theorem laurentAt_smul (a c : F) (R : RatFunc F) : laurentAt a (c • R) = c • laurentAt a R := by
  rw [RatFunc.smul_eq_C_mul, map_mul, laurentAt_C, HahnSeries.C_mul_eq_smul]

/-- `laurentAt a` sends `RatFunc.X - RatFunc.C a` to `HahnSeries.single (1 : ℤ) (1 : F)`. -/
@[simp, grind =]
theorem laurentAt_X_sub_C (a : F) :
    laurentAt a (RatFunc.X - RatFunc.C a) = single (1 : ℤ) (1 : F) :=
  TauCeti.Place.laurentSeriesExpansion_uniformizer _ _ _

private lemma laurentAt_comp_X_sub_C (a : F) (q : F[X]) :
    laurentAt a (algebraMap F[X] (RatFunc F) (q.comp (Polynomial.X - Polynomial.C a))) =
      ((q : F[X]) : PowerSeries F) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, map_add, Polynomial.coe_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, RatFunc.algebraMap_C,
      map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      laurentAt_C, laurentAt_X_sub_C, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coe_mul, PowerSeries.coe_pow,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]

/-- Evaluation of `laurentAt a` on a polynomial `p : F[X]`. -/
@[simp, grind =]
theorem laurentAt_algebraMap (a : F) (p : F[X]) :
    laurentAt a (algebraMap F[X] (RatFunc F) p) =
      ((taylorPowerSeriesAlgHom a p : PowerSeries F) : LaurentSeries F) := by
  have hp : (p.taylor a).comp (Polynomial.X - Polynomial.C a) = p := by
    rw [Polynomial.taylor_apply, Polynomial.comp_assoc]; simp
  conv_lhs => rw [← hp]
  exact laurentAt_comp_X_sub_C a (p.taylor a)

/-- Evaluation of `laurentAt a` on a ratio `p / g` of polynomials. -/
theorem laurentAt_div (a : F) (p g : F[X]) :
    laurentAt a (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) g) =
      ((taylorPowerSeriesAlgHom a p : PowerSeries F) : LaurentSeries F) /
        ((taylorPowerSeriesAlgHom a g : PowerSeries F) : LaurentSeries F) := by
  rw [map_div₀, laurentAt_algebraMap, laurentAt_algebraMap]

/-! ### Formal residue `resAt` at finite points -/

/-- The formal residue `Res_{x = a} R(x)` via `TauCeti`'s residue at the place `X - a`. -/
noncomputable def resAt (a : F) (R : RatFunc F) : F :=
  (adicOfIrreducible (irreducible_X_sub_C a)).residue
    (degree_adicOfIrreducible_X_sub_C a) (ord_adicOfIrreducible_X_sub_C_self a) R

/-- Defining formula for `resAt` as the `T⁻¹`-coefficient of `laurentAt a R`. -/
theorem resAt_def (a : F) (R : RatFunc F) : resAt a R = (laurentAt a R).coeff (-1) :=
  TauCeti.Place.residue_apply _ _ _ R

/-- Residue at `a` of `0` is `0`. -/
@[simp] theorem resAt_zero (a : F) : resAt a (0 : RatFunc F) = 0 := map_zero _

/-- Residue at `a` is additive. -/
theorem resAt_add (a : F) (R₁ R₂ : RatFunc F) :
    resAt a (R₁ + R₂) = resAt a R₁ + resAt a R₂ := map_add _ R₁ R₂

/-- Residue at `a` respects subtraction. -/
theorem resAt_sub (a : F) (R₁ R₂ : RatFunc F) :
    resAt a (R₁ - R₂) = resAt a R₁ - resAt a R₂ := map_sub _ R₁ R₂

/-- Residue at `a` respects negation. -/
theorem resAt_neg (a : F) (R : RatFunc F) : resAt a (-R) = -resAt a R := map_neg _ R

/-- Residue at `a` is `F`-linear. -/
theorem resAt_smul (a c : F) (R : RatFunc F) : resAt a (c • R) = c * resAt a R := by simp [resAt]

/-- Residue at `a` of a finite sum is the sum of residues. -/
theorem resAt_sum {ι : Type*} (s : Finset ι) (a : F) (f : ι → RatFunc F) :
    resAt a (∑ i ∈ s, f i) = ∑ i ∈ s, resAt a (f i) := map_sum _ f s

/-- If `laurentAt a R` lies in the image of `PowerSeries F`, then `resAt a R = 0`. -/
theorem resAt_of_mem_powerSeries {a : F} {R : RatFunc F}
    (h : ∃ s : PowerSeries F, (s : LaurentSeries F) = laurentAt a R) : resAt a R = 0 := by
  obtain ⟨s, hs⟩ := h
  rw [resAt_def, ← hs, ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩; simp only [Nat.castOrderEmbedding_apply] at hn; omega

private lemma div_mem_integers_adicOfIrreducible (a : F) (p : F[X]) {g : F[X]}
    (hg : g.eval a ≠ 0) :
    algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) g ∈
      (adicOfIrreducible (irreducible_X_sub_C a)).integers := by
  rw [TauCeti.Place.mem_integers_iff_ord_nonneg,
    TauCeti.Place.ord_adicOfIrreducible (irreducible_X_sub_C a)]
  have hg0 : g ≠ 0 := fun h0 ↦ hg (by simp [h0])
  have hdvd : (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) g).denom ∣ g :=
    (RatFunc.denom_dvd hg0).mpr ⟨p, rfl⟩
  have hndvd : ¬ (Polynomial.X - Polynomial.C a) ∣
      (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) g).denom :=
    fun h ↦ hg (Polynomial.dvd_iff_isRoot.mp (h.trans hdvd))
  rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, sub_zero]
  exact Int.natCast_nonneg _

/-- Any rational function `p / g` with `g(a) ≠ 0` is regular at `a`, hence has `resAt a = 0`. -/
theorem resAt_div_eq_zero_of_eval_ne_zero (a : F) (p : F[X]) {g : F[X]} (hg : g.eval a ≠ 0) :
    resAt a (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) g) = 0 :=
  TauCeti.Place.residue_eq_zero_of_mem_integers _ _ _
    (div_mem_integers_adicOfIrreducible a p hg)

/-- Any polynomial has residue `0` at every finite point `a ∈ F`. -/
@[simp] theorem resAt_algebraMap (a : F) (p : F[X]) :
    resAt a (algebraMap F[X] (RatFunc F) p) = 0 := by
  simpa using resAt_div_eq_zero_of_eval_ne_zero a p (g := 1) (by simp)

/-- `Res_{x = a} (x - a)^{-(t + 1)}` is `1` when `t = 0` and `0` when `t ≥ 1`. -/
theorem resAt_inv_X_sub_C_pow (a : F) (t : ℕ) :
    resAt a ((RatFunc.X - RatFunc.C a) ^ (-(t + 1 : ℤ))) = if t = 0 then 1 else 0 := by
  rw [resAt, TauCeti.Place.residue_zpow_uniformizer]; split_ifs <;> first | rfl | omega

/-- `Res_{x = a} (x - b)^{-(t + 1)} = 0` whenever `a ≠ b`. -/
theorem resAt_inv_X_sub_C_pow_of_ne {a b : F} (hab : a ≠ b) (t : ℕ) :
    resAt a ((RatFunc.X - RatFunc.C b) ^ (-(t + 1 : ℤ))) = 0 :=
  TauCeti.Place.residue_eq_zero_of_mem_integers _ _ _ (by
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_zpow,
      TauCeti.Place.ord_X_sub_C_eq_zero_of_ne b
        (TauCeti.Place.adicOfIrreducible_X_sub_C_injective.ne hab)
        (TauCeti.Place.adicOfIrreducible_ne_infty _), mul_zero])

/-! ### Local Hasse–Taylor expansion of regular rational functions -/

/-- Local Taylor power series of `p / g` at `a` when `g(a) ≠ 0`. -/
noncomputable def regularSeriesAt (a : F) (p g : F[X]) (hg : g.eval a ≠ 0) : PowerSeries F :=
  (adicOfIrreducible (irreducible_X_sub_C a)).powerSeriesExpansion
    (degree_adicOfIrreducible_X_sub_C a) (ord_adicOfIrreducible_X_sub_C_self a)
    ⟨algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) g,
      div_mem_integers_adicOfIrreducible a p hg⟩

/-- The image of `regularSeriesAt a p g hg` in `LaurentSeries F` equals `laurentAt a (p / g)`. -/
theorem coe_regularSeriesAt (a : F) (p g : F[X]) (hg : g.eval a ≠ 0) :
    ((regularSeriesAt a p g hg : PowerSeries F) : LaurentSeries F) =
      laurentAt a (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) g) :=
  (TauCeti.Place.laurentSeriesExpansion_coe _ _ _ _).symm

/-- Multiplicativity of `regularSeriesAt`. -/
theorem regularSeriesAt_mul (a : F) (p₁ p₂ g₁ g₂ : F[X])
    (hg₁ : g₁.eval a ≠ 0) (hg₂ : g₂.eval a ≠ 0) :
    regularSeriesAt a (p₁ * p₂) (g₁ * g₂) (by simp [hg₁, hg₂]) =
      regularSeriesAt a p₁ g₁ hg₁ * regularSeriesAt a p₂ g₂ hg₂ := by
  dsimp only [regularSeriesAt]; rw [← map_mul]; congr 1; ext; simp [div_mul_div_comm]

/-- The `j`-th Hasse derivative `∂^{(j)} (p / g)(a)` (totalized to `0` if `g(a) = 0`). -/
noncomputable def ratHasseDerivAt (j : ℕ) (a : F) (p g : F[X]) : F := by
  classical
  exact if hg : g.eval a ≠ 0 then (regularSeriesAt a p g hg).coeff j else 0

/-- Defining formula for `ratHasseDerivAt` when `g(a) ≠ 0`. -/
theorem ratHasseDerivAt_of_eval_ne_zero (j : ℕ) (a : F) (p g : F[X]) (hg : g.eval a ≠ 0) :
    ratHasseDerivAt j a p g = (regularSeriesAt a p g hg).coeff j := by
  classical
  simp [ratHasseDerivAt, hg]

/-- For `g = 1`, `ratHasseDerivAt j a p 1` reduces to `(∂^{(j)} p)(a)`. -/
@[simp, grind =]
theorem ratHasseDerivAt_one (j : ℕ) (a : F) (p : F[X]) :
    ratHasseDerivAt j a p 1 = (Polynomial.hasseDeriv j p).eval a := by
  have h1 : (1 : F[X]).eval a ≠ 0 := by simp
  have hser : regularSeriesAt a p 1 h1 = taylorPowerSeriesAlgHom a p := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [coe_regularSeriesAt, map_one, div_one, laurentAt_algebraMap]
  rw [ratHasseDerivAt_of_eval_ne_zero j a p 1 h1, hser, taylorPowerSeriesAlgHom_coeff]

/-- `ratHasseDerivAt j a · g` is additive in the numerator `p`. -/
theorem ratHasseDerivAt_add (j : ℕ) (a : F) (p₁ p₂ g : F[X]) :
    ratHasseDerivAt j a (p₁ + p₂) g = ratHasseDerivAt j a p₁ g + ratHasseDerivAt j a p₂ g := by
  classical
  by_cases hg : g.eval a ≠ 0
  · have hser : regularSeriesAt a (p₁ + p₂) g hg =
        regularSeriesAt a p₁ g hg + regularSeriesAt a p₂ g hg :=
      ofPowerSeries_injective (Γ := ℤ) (by
        rw [map_add, coe_regularSeriesAt, coe_regularSeriesAt, coe_regularSeriesAt,
          ← map_add, map_add, add_div])
    rw [ratHasseDerivAt_of_eval_ne_zero j a (p₁ + p₂) g hg,
      ratHasseDerivAt_of_eval_ne_zero j a p₁ g hg,
      ratHasseDerivAt_of_eval_ne_zero j a p₂ g hg, hser, map_add]
  · simp [ratHasseDerivAt, hg]

/-- `ratHasseDerivAt j a · g` commutes with scalar multiplication in the numerator `p`. -/
theorem ratHasseDerivAt_smul (j : ℕ) (a c : F) (p g : F[X]) :
    ratHasseDerivAt j a (Polynomial.C c * p) g = c * ratHasseDerivAt j a p g := by
  classical
  by_cases hg : g.eval a ≠ 0
  · have hser : regularSeriesAt a (Polynomial.C c * p) g hg =
        PowerSeries.C c * regularSeriesAt a p g hg :=
      ofPowerSeries_injective (Γ := ℤ) (by
        rw [coe_regularSeriesAt, map_mul, RatFunc.algebraMap_C, mul_div_assoc,
          ← RatFunc.smul_eq_C_mul, laurentAt_smul, ← coe_regularSeriesAt,
          ← HahnSeries.C_mul_eq_smul, map_mul, HahnSeries.ofPowerSeries_C])
    rw [ratHasseDerivAt_of_eval_ne_zero j a (Polynomial.C c * p) g hg,
      ratHasseDerivAt_of_eval_ne_zero j a p g hg, hser, PowerSeries.coeff_C_mul]
  · simp [ratHasseDerivAt, hg]

/-- **Leibniz product rule for `ratHasseDerivAt`**: when `g₁(a) ≠ 0` and `g₂(a) ≠ 0`,
`∂^{(n)} ((p₁ * p₂) / (g₁ * g₂))(a) = ∑_{i + j = n} ∂^{(i)} (p₁ / g₁)(a) * ∂^{(j)} (p₂ / g₂)(a)`. -/
theorem ratHasseDerivAt_mul (n : ℕ) (a : F) (p₁ p₂ g₁ g₂ : F[X])
    (hg₁ : g₁.eval a ≠ 0) (hg₂ : g₂.eval a ≠ 0) :
    ratHasseDerivAt n a (p₁ * p₂) (g₁ * g₂) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        ratHasseDerivAt ij.1 a p₁ g₁ * ratHasseDerivAt ij.2 a p₂ g₂ := by
  rw [ratHasseDerivAt_of_eval_ne_zero n a _ _ (by simp [hg₁, hg₂] : (g₁ * g₂).eval a ≠ 0),
    regularSeriesAt_mul a p₁ p₂ g₁ g₂ hg₁ hg₂, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [ratHasseDerivAt_of_eval_ne_zero ij.1 a p₁ g₁ hg₁,
    ratHasseDerivAt_of_eval_ne_zero ij.2 a p₂ g₂ hg₂]

/-- **Local residue formula**: for `1 ≤ s` and `g(a) ≠ 0`,
`Res_{x = a} (p(x) / (g(x) (x - a)^s)) = ∂^{(s - 1)} (p / g)(a)`. -/
theorem resAt_div_mul_X_sub_C_pow (a : F) (p g : F[X]) (hg : g.eval a ≠ 0)
    {s : ℕ} (hs : 1 ≤ s) :
    resAt a (algebraMap F[X] (RatFunc F) p /
        (algebraMap F[X] (RatFunc F) g * (RatFunc.X - RatFunc.C a) ^ s)) =
      ratHasseDerivAt (s - 1) a p g := by
  rw [ratHasseDerivAt_of_eval_ne_zero (s - 1) a p g hg]
  have hpow : (RatFunc.X - RatFunc.C a : RatFunc F) ^ ((s - 1) + 1) *
      (algebraMap F[X] (RatFunc F) p /
        (algebraMap F[X] (RatFunc F) g * (RatFunc.X - RatFunc.C a) ^ s)) =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) g := by
    have hne : (RatFunc.X - RatFunc.C a : RatFunc F) ^ s ≠ 0 :=
      pow_ne_zero s (TauCeti.RatFunc.X_sub_C_ne_zero a)
    rw [Nat.sub_add_cancel hs]; field_simp
  have hz : (RatFunc.X - RatFunc.C a : RatFunc F) ^ ((s - 1) + 1) *
      (algebraMap F[X] (RatFunc F) p /
        (algebraMap F[X] (RatFunc F) g * (RatFunc.X - RatFunc.C a) ^ s)) ∈
      (adicOfIrreducible (irreducible_X_sub_C a)).integers :=
    hpow ▸ div_mem_integers_adicOfIrreducible a p hg
  rw [resAt, TauCeti.Place.residue_eq_coeff_powerSeriesExpansion _ _ _ (s - 1) hz]
  congr 2; exact Subtype.ext hpow

/-- If `g(a) ≠ 0` and `∂^{(j)} (p / g)(a) = 0` for all `j < s`, then `(∂^{(j)} p)(a) = 0` for all
`j < s`. -/
theorem forall_hasseDeriv_eval_eq_zero_of_forall_ratHasseDerivAt_eq_zero
    (a : F) (p g : F[X]) (hg : g.eval a ≠ 0) (s : ℕ)
    (h : ∀ j < s, ratHasseDerivAt j a p g = 0) :
    ∀ j < s, (Polynomial.hasseDeriv j p).eval a = 0 := by
  intro j hj
  have h1 : (1 : F[X]).eval a ≠ 0 := by simp
  have hser : regularSeriesAt a p 1 h1 = regularSeriesAt a p g hg * regularSeriesAt a g 1 h1 := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [PowerSeries.coe_mul, coe_regularSeriesAt, coe_regularSeriesAt, coe_regularSeriesAt,
      map_one, div_one, div_one, ← map_mul]
    have hg_ne : algebraMap F[X] (RatFunc F) g ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr fun h0 ↦ hg (by simp [h0])
    exact congrArg (laurentAt a) (div_mul_cancel₀ _ hg_ne).symm
  rw [← ratHasseDerivAt_one j a p, ratHasseDerivAt_of_eval_ne_zero j a p 1 h1, hser,
    PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  have hzero := h ij.1 (by omega)
  rw [ratHasseDerivAt_of_eval_ne_zero ij.1 a p g hg] at hzero
  rw [hzero, zero_mul]

/-! ### Residue at `∞` and Residue Theorem on `ℙ¹` -/

/-- The formal residue `Res_{x = ∞} R(x)` via `TauCeti`'s residue `-res_{P_∞, x⁻¹} (x² R(x))`. -/
noncomputable def resInfty (R : RatFunc F) : F :=
  -(infty F).residue (degree_infty F) ord_infty_inv_X (RatFunc.X ^ 2 * R)

/-- Defining formula for `resInfty`. -/
theorem resInfty_def (R : RatFunc F) :
    resInfty R = -(infty F).residue (degree_infty F) ord_infty_inv_X (RatFunc.X ^ 2 * R) := (rfl)

/-- Residue at `∞` of `0` is `0`. -/
@[simp] theorem resInfty_zero : resInfty (0 : RatFunc F) = 0 := by simp [resInfty_def]

/-- Residue at `∞` is additive. -/
theorem resInfty_add (R₁ R₂ : RatFunc F) : resInfty (R₁ + R₂) = resInfty R₁ + resInfty R₂ := by
  rw [resInfty_def, mul_add, map_add, resInfty_def, resInfty_def]; ring

/-- Residue at `∞` is `F`-linear. -/
theorem resInfty_smul (c : F) (R : RatFunc F) : resInfty (c • R) = c * resInfty R := by
  simp [resInfty_def]

/-- Residue at `∞` of a finite sum is the sum of residues at `∞`. -/
theorem resInfty_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc F) :
    resInfty (∑ i ∈ s, f i) = ∑ i ∈ s, resInfty (f i) := by
  simp [resInfty_def, Finset.mul_sum, map_sum, Finset.sum_neg_distrib]

/-- Every polynomial has residue `0` at `∞`. -/
@[simp]
theorem resInfty_algebraMap (q : F[X]) : resInfty (algebraMap F[X] (RatFunc F) q) = 0 := by
  rw [resInfty_def, ← TauCeti.repartitionDualComponent_ratFuncWeilDifferential_infty,
    TauCeti.repartitionDualComponent_ratFuncWeilDifferential_algebraMap]

private lemma sum_resAt_add_resInfty_eq_zero {z : RatFunc F} (s : Finset F)
    (hz_nonrat : ∀ P : TauCeti.Place F (RatFunc F), P.degree ≠ 1 → z ∈ P.integers)
    (hz_out : ∀ a ∉ s, resAt a z = 0) :
    (∑ a ∈ s, resAt a z) + resInfty z = 0 := by
  have hsum := TauCeti.finsum_residue_adicOfIrreducible_X_sub_C hz_nonrat
  have hsupp : Function.support (fun a : F ↦ resAt a z) ⊆ ↑s := fun a ha ↦ by
    by_contra hmem; exact ha (hz_out a hmem)
  have hfin : ∑ᶠ a : F, resAt a z = ∑ a ∈ s, resAt a z := by
    change ∑ᶠ a : F, (fun x : F ↦ resAt x z) a = ∑ a ∈ s, resAt a z
    exact finsum_eq_sum_of_support_subset _ hsupp
  change (∑ᶠ a : F, resAt a z) =
    (infty F).residue (degree_infty F) ord_infty_inv_X (RatFunc.X ^ 2 * z) at hsum
  rw [hfin] at hsum; rw [resInfty_def, ← hsum, add_neg_cancel]

/-- `Res_{x = ∞} (x - α)^{-(t + 1)}` is `-1` when `t = 0` and `0` when `t ≥ 1`. -/
theorem resInfty_inv_X_sub_C_pow (α : F) (t : ℕ) :
    resInfty ((RatFunc.X - RatFunc.C α) ^ (-(t + 1 : ℤ))) = if t = 0 then -1 else 0 := by
  classical
  set z : RatFunc F := (RatFunc.X - RatFunc.C α) ^ (-(t + 1 : ℤ))
  have hz_reg : ∀ {P : TauCeti.Place F (RatFunc F)},
      P ≠ adicOfIrreducible (irreducible_X_sub_C α) → P ≠ infty F → z ∈ P.integers := by
    intro P hPα hPinf
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_zpow,
      TauCeti.Place.ord_X_sub_C_eq_zero_of_ne α hPα hPinf, mul_zero]
  have htot := sum_resAt_add_resInfty_eq_zero {α}
    (fun P hdeg ↦ hz_reg (fun h ↦ hdeg (h ▸ degree_adicOfIrreducible_X_sub_C α))
      (fun h ↦ hdeg (h ▸ degree_infty F)))
    (fun a ha ↦ TauCeti.Place.residue_eq_zero_of_mem_integers _ _ _
      (hz_reg (TauCeti.Place.adicOfIrreducible_X_sub_C_injective.ne (by simpa using ha))
        (TauCeti.Place.adicOfIrreducible_ne_infty _)))
  rw [Finset.sum_singleton, add_eq_zero_iff_eq_neg'] at htot
  rw [htot, resAt_inv_X_sub_C_pow]
  split_ifs <;> ring

private lemma resInfty_div_eq_zero_of_deg_le {A B : F[X]} (hB : B ≠ 0)
    (hdeg : A.degree + 2 ≤ B.degree) :
    resInfty (algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B) = 0 := by
  by_cases hA : A = 0
  · simp [hA]
  · set R : RatFunc F := algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B
    have hdeg_nat : A.natDegree + 2 ≤ B.natDegree := by
      rw [Polynomial.degree_eq_natDegree hA, Polynomial.degree_eq_natDegree hB] at hdeg
      exact_mod_cast hdeg
    have hord : 0 ≤ (infty F).ord (RatFunc.X ^ 2 * R) := by
      rw [(infty F).ord_mul (pow_ne_zero 2 RatFunc.X_ne_zero)
          (div_ne_zero (RatFunc.algebraMap_ne_zero hA) (RatFunc.algebraMap_ne_zero hB)),
        TauCeti.Place.ord_pow, TauCeti.Place.ord_infty, RatFunc.intDegree_X,
        (infty F).ord_div (RatFunc.algebraMap_ne_zero hA) (RatFunc.algebraMap_ne_zero hB),
        TauCeti.Place.ord_infty, TauCeti.Place.ord_infty,
        RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
      omega
    rw [resInfty_def, TauCeti.Place.residue_eq_zero_of_mem_integers _ _ _
      ((infty F).mem_integers_iff_ord_nonneg.mpr hord), neg_zero]

/-- **Theorem 7 (Residue Theorem on `ℙ¹`, general splitting denominator)**: for `R = A(x) / B(x)`
with `B ≠ 0` splitting over `F` and all roots of `B` in `Set.range α` (for `α` injective),
`∑ ℓ, resAt (α ℓ) R + resInfty R = 0`. -/
theorem residue_sum_eq_zero_of_splits {m : ℕ} {α : Fin m → F} (hα : Function.Injective α)
    (A B : F[X]) (hB : B ≠ 0) (hsplit : B.Splits)
    (hroots : ∀ x : F, B.eval x = 0 → x ∈ Set.range α) :
    let R : RatFunc F := algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B
    (∑ ℓ : Fin m, resAt (α ℓ) R) + resInfty R = 0 := by
  classical
  intro R
  have hrat_pole : ∀ {q : F[X]} (hq : Irreducible q),
      R ∉ (adicOfIrreducible hq).integers →
      ∃ ℓ : Fin m, adicOfIrreducible hq = adicOfIrreducible (irreducible_X_sub_C (α ℓ)) := by
    intro q hq hnot
    have hneg : (adicOfIrreducible hq).ord R < 0 := lt_of_not_ge fun h ↦
      hnot ((adicOfIrreducible hq).mem_integers_iff_ord_nonneg.mpr h)
    have hqB : q ∣ B :=
      ((TauCeti.Place.ord_adicOfIrreducible_neg_iff hq).mp hneg).trans
        ((RatFunc.denom_dvd hB).mpr ⟨A, rfl⟩)
    have hq_split : q.Splits := hsplit.of_dvd hB hqB
    have hq_deg_ne : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq.ne_zero, hq_split.natDegree_eq_one_of_irreducible hq]
      decide
    obtain ⟨x, hx⟩ := hq_split.exists_eval_eq_zero hq_deg_ne
    have hxdvdq : Polynomial.X - Polynomial.C x ∣ q := Polynomial.dvd_iff_isRoot.mpr hx
    obtain ⟨ℓ, rfl⟩ := hroots x
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hxdvdq.trans hqB) (by simp))
    exact ⟨ℓ, (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq
      (irreducible_X_sub_C (α ℓ))).mpr
        ((irreducible_X_sub_C (α ℓ)).associated_of_dvd hq hxdvdq).symm⟩
  have htot := sum_resAt_add_resInfty_eq_zero (Finset.univ.image α)
    (fun P hdeg ↦ by
      rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
      · exact absurd (degree_infty F) hdeg
      · by_contra hnot; obtain ⟨ℓ, hP⟩ := hrat_pole hq hnot
        exact hdeg (hP ▸ degree_adicOfIrreducible_X_sub_C (α ℓ)))
    (fun a ha ↦ TauCeti.Place.residue_eq_zero_of_mem_integers _ _ _ (by
      by_contra hnot; obtain ⟨ℓ, hP⟩ := hrat_pole (irreducible_X_sub_C a) hnot
      exact ha (Finset.mem_image.mpr
        ⟨ℓ, Finset.mem_univ ℓ, (TauCeti.Place.adicOfIrreducible_X_sub_C_injective hP).symm⟩)))
  rwa [Finset.sum_image (fun ℓ₁ _ ℓ₂ _ h ↦ hα h)] at htot

/-- **Theorem 7 (Degree-bound corollary on `ℙ¹`, general splitting denominator)**: if
`R = A(x) / B(x)` with `B ≠ 0` splitting over `F`, all roots of `B` in `Set.range α`, and
`A.degree + 2 ≤ B.degree`, then `resInfty R = 0` and `∑ ℓ, resAt (α ℓ) R = 0`. -/
theorem residue_sum_eq_zero_of_splits_of_deg_le {m : ℕ} {α : Fin m → F}
    (hα : Function.Injective α) {A B : F[X]} (hB : B ≠ 0) (hsplit : B.Splits)
    (hroots : ∀ x : F, B.eval x = 0 → x ∈ Set.range α) (hdeg : A.degree + 2 ≤ B.degree) :
    let R : RatFunc F := algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B
    resInfty R = 0 ∧ ∑ ℓ : Fin m, resAt (α ℓ) R = 0 := by
  intro R
  have hsum := residue_sum_eq_zero_of_splits hα A B hB hsplit hroots
  have hinf := resInfty_div_eq_zero_of_deg_le hB hdeg
  exact ⟨hinf, by simpa [R, hinf] using hsum⟩

private lemma prod_X_sub_C_pow_props {m : ℕ} (α : Fin m → F) (e : Fin m → ℕ) :
    let B : F[X] := ∏ ℓ : Fin m, (Polynomial.X - Polynomial.C (α ℓ)) ^ (e ℓ)
    B ≠ 0 ∧ B.Splits ∧ ∀ x : F, B.eval x = 0 → x ∈ Set.range α := by
  intro B
  refine ⟨(Polynomial.monic_prod_of_monic _ _
      fun ℓ _ ↦ (Polynomial.monic_X_sub_C (α ℓ)).pow (e ℓ)).ne_zero,
    Polynomial.Splits.prod fun ℓ _ ↦ (Polynomial.Splits.X_sub_C (α ℓ)).pow (e ℓ), fun x hx ↦ ?_⟩
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hx
  obtain ⟨ℓ, -, hℓ⟩ := hx; rw [Polynomial.eval_pow, pow_eq_zero_iff'] at hℓ
  exact ⟨ℓ, (sub_eq_zero.mp (by simpa using hℓ.1)).symm⟩

/-- **Theorem 7 (Residue Theorem on `ℙ¹`)**: for `R = A(x) / ∏_{ℓ = 1}^m (x - α_ℓ)^{e_ℓ}`
with pairwise distinct `α_ℓ ∈ F`, `∑ ℓ, resAt (α ℓ) R + resInfty R = 0`. -/
theorem residue_sum_eq_zero {m : ℕ} {α : Fin m → F} (hα : Function.Injective α)
    (e : Fin m → ℕ) (A : F[X]) :
    let B : F[X] := ∏ ℓ : Fin m, (Polynomial.X - Polynomial.C (α ℓ)) ^ (e ℓ)
    let R : RatFunc F := algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B
    (∑ ℓ : Fin m, resAt (α ℓ) R) + resInfty R = 0 :=
  have ⟨hB, hsplit, hroots⟩ := prod_X_sub_C_pow_props α e
  residue_sum_eq_zero_of_splits hα A _ hB hsplit hroots

/-- **Theorem 7 (Degree-bound corollary on `ℙ¹`)**: if `R = A(x) / ∏_{ℓ = 1}^m (x - α_ℓ)^{e_ℓ}`
satisfies `A.degree + 2 ≤ B.degree`, then `resInfty R = 0` and `∑ ℓ, resAt (α ℓ) R = 0`. -/
theorem residue_sum_eq_zero_of_deg_le {m : ℕ} {α : Fin m → F} (hα : Function.Injective α)
    (e : Fin m → ℕ) {A : F[X]}
    (hdeg : A.degree + 2 ≤ (∏ ℓ : Fin m, (Polynomial.X - Polynomial.C (α ℓ)) ^ (e ℓ)).degree) :
    let B : F[X] := ∏ ℓ : Fin m, (Polynomial.X - Polynomial.C (α ℓ)) ^ (e ℓ)
    let R : RatFunc F := algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B
    resInfty R = 0 ∧ ∑ ℓ : Fin m, resAt (α ℓ) R = 0 :=
  have ⟨hB, hsplit, hroots⟩ := prod_X_sub_C_pow_props α e
  residue_sum_eq_zero_of_splits_of_deg_le hα hB hsplit hroots hdeg

end LocalLaurentAndResidues

end Papers.arxiv_2607_19905
