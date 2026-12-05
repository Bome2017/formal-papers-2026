module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Cid, "Semisimple derivations, rational
   slice and kernels over affine domains", arXiv:2603.19587 (v1),
   https://arxiv.org/abs/2603.19587. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2603_19587.Examples
public import Papers.arxiv_2603_19587.SemiInvariants

import PaperLib.FieldTheory.RatFunc.Derivative
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Rational Slices and Kernels over Fraction Fields and Localizations

This module formalizes Section 4 of Luis Cid's preprint *Semisimple derivations, rational
slices, and kernels over affine domains* (`arXiv:2603.19587v1`), together with the sharp repair of
Remark 4.1 and an intended-domain joint witness on $\overline{\mathbb{Q}}[x, y]$. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2603_19587.kerIntermediateField`: the kernel intermediate field
  $\ker(D_K) \subseteq K$ of a $k$-derivation on a field extension $K/k$.
- `Papers.arxiv_2603_19587.exists_rational_slice_of_faithful_gmAction`,
  `Papers.arxiv_2603_19587.exists_rational_slice_of_injective_gmActionOfIntSemisimple`:
  sharp repair of Remark 4.1 yielding a nonzero rational slice
  $s \in \mathrm{Frac}(B) \setminus \{0\}$ with $D(s) = s$ when the associated
  $\mathbb{G}_m$-action is faithful.
- `Papers.arxiv_2603_19587.kerIntermediateField_eq_adjoin`,
  `Papers.arxiv_2603_19587.adjoin_slice_over_kerIntermediateField_eq_top`,
  `Papers.arxiv_2603_19587.localization_kerIntermediateField_eq_adjoin`,
  `Papers.arxiv_2603_19587.localization_adjoin_slice_over_ker_eq_top`:
  Theorem 4.2, proving
  $\ker(D|_K) = k(b_1 s^{-\lambda_1}, \dots, b_n s^{-\lambda_n})$ and $K = \ker(D|_K)(s)$.
- `Papers.arxiv_2603_19587.isIntSemisimpleDerivation_of_adjoin_eq_top`,
  `Papers.arxiv_2603_19587.kerSubalgebra_localizationAway_eq_adjoin`:
  Proposition 4.3, proving
  $\ker(D|_{B_s}) = k[b_1 s^{-\lambda_1}, \dots, b_n s^{-\lambda_n}]$.
- `Papers.arxiv_2603_19587.kerSubalgebra_eq_comap_localizationAway`,
  `Papers.arxiv_2603_19587.kerSubalgebra_eq_comap_adjoin_localizationAway`,
  `Papers.arxiv_2603_19587.mem_kerSubalgebra_iff_mem_adjoin_localizationAway`:
  Corollary 4.4, recovering $\ker(D)$ as
  $\ker(D|_{B_s}) \cap B = k[b_1 s^{-\lambda_1}, \dots, b_n s^{-\lambda_n}] \cap B$.
- `Papers.arxiv_2603_19587.injective_gmActionOfIntSemisimple_example210Deriv`,
  `Papers.arxiv_2603_19587.example210_rational_slice_witness`,
  `Papers.arxiv_2603_19587.joint_rationalSliceKernels_witness`:
  concrete joint witness over $\overline{\mathbb{Q}}$ and $\overline{\mathbb{Q}}[x, y]$ for
  $D = x \partial_x - y \partial_y$ and $s = x$.

## Source correspondence

- Section 4 (`arXiv:2603.19587v1`):
  - Remark 4.1 (`\label{rem:CiLi-rational}`, sharp repair):
    `exists_rational_slice_of_faithful_gmAction`,
    `exists_rational_slice_of_injective_gmActionOfIntSemisimple`.
  - Theorem 4.2: `kerIntermediateField`,
    `kerIntermediateField_eq_adjoin`, `adjoin_slice_over_kerIntermediateField_eq_top`,
    `localization_kerIntermediateField_eq_adjoin`, `localization_adjoin_slice_over_ker_eq_top`.
  - Proposition 4.3:
    `isIntSemisimpleDerivation_of_adjoin_eq_top`, `kerSubalgebra_localizationAway_eq_adjoin`.
  - Corollary 4.4:
    `kerSubalgebra_eq_comap_localizationAway`, `kerSubalgebra_eq_comap_adjoin_localizationAway`,
    `mem_kerSubalgebra_iff_mem_adjoin_localizationAway`.

## Formalization notes

- Remark 4.1 (`\label{rem:CiLi-rational}`, `arXiv:2603.19587v1`) omits faithfulness of the
  $\mathbb{G}_m$-action (see `Papers.arxiv_2603_19587.remark_4_1_counterexample` in
  `Examples.lean`). Adding faithfulness yields the sharp repair
  `exists_rational_slice_of_faithful_gmAction`.
-/

public section

namespace Papers.arxiv_2603_19587

section KernelIntermediateField

/-- The kernel $k$-intermediate field $\ker(D_K) = \{x \in K \mid D_K(x) = 0\} \subseteq K$ of a
$k$-derivation $D_K : K \to K$ on a field extension $K / k$. -/
def kerIntermediateField {k K : Type*} [Field k] [Field K] [Algebra k K]
    (D_K : Derivation k K K) : IntermediateField k K :=
  D_K.constantSubfield.toIntermediateField (Derivation.algebraMap_mem_constantSubfield D_K)

/-- Membership characterization for `kerIntermediateField D_K`. -/
@[simp, grind =]
theorem mem_kerIntermediateField_iff {k K : Type*} [Field k] [Field K] [Algebra k K]
    {D_K : Derivation k K K} {x : K} :
    x ∈ kerIntermediateField D_K ↔ D_K x = 0 :=
  Iff.rfl

/-- Explicit definitional unfolding of `kerIntermediateField`. -/
theorem kerIntermediateField_def {k K : Type*} [Field k] [Field K] [Algebra k K]
    (D_K : Derivation k K K) :
    kerIntermediateField D_K =
      D_K.constantSubfield.toIntermediateField
        (Derivation.algebraMap_mem_constantSubfield D_K) := by
  ext x
  exact mem_kerIntermediateField_iff.trans (Derivation.mem_constantSubfield_iff).symm

/-- Underlying subfield of `kerIntermediateField D_K` coincides with `D_K.constantSubfield`. -/
@[simp]
theorem kerIntermediateField_toSubfield {k K : Type*} [Field k] [Field K] [Algebra k K]
    (D_K : Derivation k K K) :
    (kerIntermediateField D_K).toSubfield = D_K.constantSubfield := by
  ext x
  exact mem_kerIntermediateField_iff.trans (Derivation.mem_constantSubfield_iff).symm

end KernelIntermediateField

section RationalSliceRepair

/-- Existence of a rational slice under faithfulness: over an algebraically closed field $k$ of
characteristic zero, if $D \in \mathrm{SSD}^*(B)$ on a $k$-domain $B$ is associated with a
faithful $\mathbb{G}_m$-action $\sigma : k^\times \hookrightarrow \mathrm{Aut}_k(B)$, then the
extension of $D$ to the fraction field $K = \mathrm{Frac}(B)$ admits a nonzero rational slice
$s \in K \setminus \{0\}$ satisfying $D(s) = s$. -/
theorem exists_rational_slice_of_faithful_gmAction {k B : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing B] [Algebra k B] [IsDomain B] {K : Type*} [Field K] [Algebra k K]
    [Algebra B K] [IsScalarTower k B K] [IsFractionRing B K] {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) (σ : kˣ →* (B ≃ₐ[k] B))
    (hσ_inj : Function.Injective σ)
    (hσ_act : ∀ (t : kˣ) (m : ℤ) (b : B), D b = (m : k) • b →
      σ t b = ((t ^ m : kˣ) : k) • b) :
    ∃ s : K, s ≠ 0 ∧ D.localization (nonZeroDivisors B) K s = s := by
  obtain ⟨f, hf0, _, s₀, hs₀_ne, hs₀_eq⟩ :=
    exists_local_slice_of_faithful_gmAction hD σ hσ_inj hσ_act
  have hfK0 : (IsScalarTower.toAlgHom k B K) f ≠ 0 := by
    rw [IsScalarTower.toAlgHom_apply]
    exact (map_ne_zero_iff (algebraMap B K) (IsFractionRing.injective B K)).mpr hf0
  let φ : Localization.Away f →ₐ[k] K :=
    IsLocalization.Away.liftAlgHom f (IsUnit.mk0 _ hfK0)
  have hφ_alg : ∀ b : B, φ (algebraMap B (Localization.Away f) b) = algebraMap B K b :=
    fun b ↦ by simp [φ, IsLocalization.Away.liftAlgHom_apply]
  let D_f := D.localization (Submonoid.powers f) (Localization.Away f)
  let D_K := D.localization (nonZeroDivisors B) K
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, a, hxa⟩ := IsLocalization.Away.surj f x
    rw [← map_pow] at hxa
    have haK : algebraMap B K a = 0 := by
      rw [← hφ_alg, ← hxa, map_mul, hx, zero_mul]
    have ha0 : a = 0 := IsFractionRing.injective B K (haK.trans (map_zero _).symm)
    rw [ha0, map_zero, map_pow] at hxa
    exact (IsLocalization.Away.algebraMap_pow_isUnit f n).mul_left_eq_zero.mp hxa
  have hφ_deriv : ∀ x : Localization.Away f, D_K (φ x) = φ (D_f x) := by
    intro x
    obtain ⟨n, a, hxa⟩ := IsLocalization.Away.surj f x
    rw [← map_pow] at hxa
    have hpow_ne : algebraMap B K (f ^ n) ≠ 0 :=
      (map_ne_zero_iff (algebraMap B K) (IsFractionRing.injective B K)).mpr (pow_ne_zero n hf0)
    have h1 := congrArg (fun z ↦ D_K (φ z)) hxa
    rw [map_mul φ, hφ_alg, hφ_alg, D_K.leibniz, Derivation.localization_algebraMap,
      Derivation.localization_algebraMap, smul_eq_mul, smul_eq_mul] at h1
    have h2 := congrArg (fun z ↦ φ (D_f z)) hxa
    rw [D_f.leibniz, Derivation.localization_algebraMap, Derivation.localization_algebraMap,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hφ_alg, hφ_alg, hφ_alg] at h2
    have hdiff : algebraMap B K (f ^ n) * D_K (φ x) = algebraMap B K (f ^ n) * φ (D_f x) := by
      linear_combination h1 - h2
    exact mul_left_cancel₀ hpow_ne hdiff
  refine ⟨φ s₀, ?_, ?_⟩
  · exact (map_ne_zero_iff φ hφ_inj).mpr hs₀_ne
  · rw [hφ_deriv s₀, hs₀_eq]

/-- Specialization of `exists_rational_slice_of_faithful_gmAction` to the canonical
$\mathbb{G}_m$-action `gmActionOfIntSemisimple hD` when it is faithful. -/
theorem exists_rational_slice_of_injective_gmActionOfIntSemisimple {k B : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing B] [Algebra k B] [IsDomain B] {K : Type*} [Field K]
    [Algebra k K] [Algebra B K] [IsScalarTower k B K] [IsFractionRing B K]
    {D : Derivation k B B} (hD : IsIntSemisimpleDerivation D)
    (h_inj : Function.Injective (gmActionOfIntSemisimple hD)) :
    ∃ s : K, s ≠ 0 ∧ D.localization (nonZeroDivisors B) K s = s :=
  exists_rational_slice_of_faithful_gmAction hD (gmActionOfIntSemisimple hD) h_inj
    fun t _ _ hb ↦ gmActionOfIntSemisimple_apply_of_mem hD t hb

end RationalSliceRepair

section FractionFieldKernel

open scoped Polynomial

private lemma apply_pow_nat_slice {k K : Type*} [Field k] [Field K] [Algebra k K]
    (D_K : Derivation k K K) {s : K} (hDs : D_K s = s) (n : ℕ) :
    D_K (s ^ n) = (n : K) * s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D_K.leibniz, ih, hDs, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

private lemma apply_aeval_slice {k K : Type*} [Field k] [Field K] [Algebra k K]
    (D_K : Derivation k K K) {L : IntermediateField k K}
    (hL : L ≤ kerIntermediateField D_K) {s : K} (hDs : D_K s = s) (Q : L[X]) :
    D_K (Polynomial.aeval s Q) = s * Polynomial.aeval s (Polynomial.derivative Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, mul_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
    have ha_zero : D_K (algebraMap L K a) = 0 := mem_kerIntermediateField_iff.mp (hL a.2)
    rw [D_K.leibniz, ha_zero, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      apply_pow_nat_slice D_K hDs n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Polynomial.aeval_monomial, map_mul, map_natCast, pow_succ]
      push_cast
      ring

/-- Fraction-field kernel description: over a field $k$ of characteristic zero, if
$D_K : K \to K$ is a $k$-derivation on a field extension $K/k$, $s \in K \setminus \{0\}$
satisfies $D_K(s) = s$, and $K$ is generated over $k$ by integer-weight semi-invariants
$\{b_i\}_{i \in \iota}$ with $D_K(b_i) = \lambda_i b_i$ ($\lambda_i \in \mathbb{Z}$), then
$\ker(D_K) = k(\{b_i s^{-\lambda_i}\}_{i \in \iota})$. -/
theorem kerIntermediateField_eq_adjoin {k K : Type*} [Field k] [CharZero k] [Field K]
    [Algebra k K] (D_K : Derivation k K K) {s : K} (hs : s ≠ 0) (hDs : D_K s = s)
    {ι : Type*} (b : ι → K) (lam : ι → ℤ) (hDb : ∀ i, D_K (b i) = (lam i : k) • b i)
    (hgen : IntermediateField.adjoin k (Set.range b) = ⊤) :
    kerIntermediateField D_K =
      IntermediateField.adjoin k (Set.range fun i ↦ b i * s ^ (-lam i)) := by
  let u : ι → K := fun i ↦ b i * s ^ (-lam i)
  let L : IntermediateField k K := IntermediateField.adjoin k (Set.range u)
  have hL_le : L ≤ kerIntermediateField D_K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_kerIntermediateField_iff.mpr (apply_mul_zpow_neg_eq_zero D_K hs hDs (hDb i))
  have hrest : (IntermediateField.adjoin L ({s} : Set K)).restrictScalars k = ⊤ := by
    rw [IntermediateField.adjoin_adjoin_left, Set.union_singleton]
    exact (adjoin_slice_and_invariants_eq_top D_K hs hDs b lam hDb hgen).1
  have hLs_top : IntermediateField.adjoin L ({s} : Set K) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x ∈ (⊤ : IntermediateField k K) := trivial
    rwa [← hrest] at hx
  have htrans : Transcendental L s := by
    intro halg
    have hint : IsIntegral L s := isAlgebraic_iff_isIntegral.mp halg
    let P : L[X] := minpoly L s
    have hP_monic : P.Monic := minpoly.monic hint
    have hP_aeval : Polynomial.aeval s P = 0 := minpoly.aeval L s
    have hP_deg_pos : P.natDegree ≠ 0 := fun h0 ↦ by
      simp [Polynomial.eq_one_of_monic_natDegree_zero hP_monic h0] at hP_aeval
    have hderiv_aeval : Polynomial.aeval s (Polynomial.derivative P) = 0 := by
      have hmul0 : s * Polynomial.aeval s (Polynomial.derivative P) = 0 := by
        rw [← apply_aeval_slice D_K hL_le hDs P, hP_aeval, map_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left hs
    have hderiv_ne : Polynomial.derivative P ≠ 0 := by
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
      exact Polynomial.derivative_ne_zero.mpr hP_deg_pos
    have hmin_le : P.degree ≤ (Polynomial.derivative P).degree :=
      minpoly.degree_le_of_ne_zero L s hderiv_ne hderiv_aeval
    have hlt : (Polynomial.derivative P).degree < P.degree :=
      Polynomial.degree_derivative_lt (minpoly.ne_zero hint)
    exact (not_le_of_gt hlt) hmin_le
  let e : RatFunc L ≃ₐ[L] K :=
    ((RatFunc.algEquivOfTranscendental s htrans).trans
      (IntermediateField.equivOfEq hLs_top)).trans IntermediateField.topEquiv
  have he_X : e (RatFunc.X : RatFunc L) = s := by
    change ((RatFunc.algEquivOfTranscendental s htrans (RatFunc.X : RatFunc L)) : K) = s
    exact RatFunc.algEquivOfTranscendental_X s htrans
  have he_poly : ∀ p : L[X], e (algebraMap L[X] (RatFunc L) p) = Polynomial.aeval s p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      have hC : e (RatFunc.C a) = algebraMap L K a := by
        rw [← RatFunc.algebraMap_C, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply L L[X] (RatFunc L) a, e.commutes]
      rw [map_mul, map_pow, hC, he_X, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  have he_deriv : ∀ r : RatFunc L, D_K (e r) = e (RatFunc.X * RatFunc.deriv r) := by
    have hpoly_case : ∀ p : L[X],
        D_K (e (algebraMap L[X] (RatFunc L) p)) =
          e (RatFunc.X * RatFunc.deriv (algebraMap L[X] (RatFunc L) p)) := by
      intro p
      rw [he_poly p, apply_aeval_slice D_K hL_le hDs p, RatFunc.deriv_algebraMap, map_mul,
        he_X, he_poly p.derivative]
    intro r
    let q_rf : RatFunc L := algebraMap L[X] (RatFunc L) r.denom
    let p_rf : RatFunc L := algebraMap L[X] (RatFunc L) r.num
    have hq0 : e q_rf ≠ 0 := by
      refine (map_ne_zero_iff e e.injective).mpr ?_
      exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
    have hrq : r * q_rf = p_rf := by
      conv_lhs => rw [← RatFunc.num_div_denom r]
      exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))
    have h1 := congrArg (fun z ↦ D_K (e z)) hrq
    rw [map_mul, D_K.leibniz, smul_eq_mul, smul_eq_mul, hpoly_case r.denom,
      hpoly_case r.num, map_mul, map_mul] at h1
    have h2 := congrArg (fun z ↦ e (RatFunc.X * RatFunc.deriv z)) hrq
    dsimp only [q_rf, p_rf] at h2
    rw [RatFunc.deriv_mul, mul_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul] at h2
    have hmul_eq : e q_rf * D_K (e r) = e q_rf * (e RatFunc.X * e (RatFunc.deriv r)) := by
      linear_combination h1 - h2
    rw [← map_mul] at hmul_eq
    exact mul_left_cancel₀ hq0 hmul_eq
  refine le_antisymm ?_ hL_le
  intro f hf
  have hDf : D_K f = 0 := mem_kerIntermediateField_iff.mp hf
  let r : RatFunc L := e.symm f
  have hderiv_zero : e (RatFunc.X * RatFunc.deriv r) = 0 := by
    rw [← he_deriv r]
    simpa [r] using hDf
  have hX_deriv : (RatFunc.X : RatFunc L) * RatFunc.deriv r = 0 :=
    e.injective (hderiv_zero.trans (map_zero e).symm)
  have hdr0 : RatFunc.deriv r = 0 := (mul_eq_zero.mp hX_deriv).resolve_left RatFunc.X_ne_zero
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨c, hc⟩ := RatFunc.eq_C_of_deriv_eq_zero hdr0
  have hf_eq : f = algebraMap L K c := by
    rw [← e.apply_symm_apply f]
    change e r = _
    rw [hc, ← RatFunc.algebraMap_C, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply L L[X] (RatFunc L) c, e.commutes]
  exact hf_eq ▸ c.2

/-- Slice generation over the kernel field: if $D_K$ admits a nonzero slice $s$ ($D_K(s) = s$)
and $K$ is generated over $k$ by integer-weight semi-invariants $\{b_i\}_{i \in \iota}$
($D_K(b_i) = \lambda_i b_i$, $\lambda_i \in \mathbb{Z}$), then $K = \ker(D_K)(s)$ (in arbitrary
characteristic). -/
theorem adjoin_slice_over_kerIntermediateField_eq_top {k K : Type*} [Field k]
    [Field K] [Algebra k K] (D_K : Derivation k K K) {s : K} (hs : s ≠ 0) (hDs : D_K s = s)
    {ι : Type*} (b : ι → K) (lam : ι → ℤ) (hDb : ∀ i, D_K (b i) = (lam i : k) • b i)
    (hgen : IntermediateField.adjoin k (Set.range b) = ⊤) :
    IntermediateField.adjoin (kerIntermediateField D_K) ({s} : Set K) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : x ∈ IntermediateField.adjoin k (Set.range b) := by rw [hgen]; trivial
  have hadj_le : IntermediateField.adjoin k (Set.range b) ≤
      (IntermediateField.adjoin (kerIntermediateField D_K) ({s} : Set K)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    let F := IntermediateField.adjoin (kerIntermediateField D_K) ({s} : Set K)
    have hu_mem : b i * s ^ (-lam i) ∈ F := by
      have hu_ker : b i * s ^ (-lam i) ∈ kerIntermediateField D_K :=
        mem_kerIntermediateField_iff.mpr (apply_mul_zpow_neg_eq_zero D_K hs hDs (hDb i))
      exact F.algebraMap_mem ⟨b i * s ^ (-lam i), hu_ker⟩
    have hs_mem : s ∈ F := IntermediateField.subset_adjoin _ _ (Set.mem_singleton s)
    have hmul : (b i * s ^ (-lam i)) * s ^ lam i = b i := by
      rw [mul_assoc, ← zpow_add₀ hs, neg_add_cancel, zpow_zero, mul_one]
    change b i ∈ F
    rw [← hmul]
    exact F.mul_mem hu_mem (zpow_mem hs_mem (lam i))
  exact hadj_le hx

/-- Specialization of `kerIntermediateField_eq_adjoin` to the canonical extension of
$D \in \mathrm{Der}_k(B)$ to a fraction field $K$ of $B$. -/
theorem localization_kerIntermediateField_eq_adjoin {k B K : Type*} [Field k] [CharZero k]
    [CommRing B] [Algebra k B] [Field K] [Algebra k K] [Algebra B K] [IsScalarTower k B K]
    [IsFractionRing B K] (D : Derivation k B B) {s : K} (hs : s ≠ 0)
    (hDs : D.localization (nonZeroDivisors B) K s = s) {ι : Type*} (b : ι → K) (lam : ι → ℤ)
    (hDb : ∀ i, D.localization (nonZeroDivisors B) K (b i) = (lam i : k) • b i)
    (hgen : IntermediateField.adjoin k (Set.range b) = ⊤) :
    kerIntermediateField (D.localization (nonZeroDivisors B) K) =
      IntermediateField.adjoin k (Set.range fun i ↦ b i * s ^ (-lam i)) :=
  kerIntermediateField_eq_adjoin (D.localization (nonZeroDivisors B) K) hs hDs b lam hDb hgen

/-- Specialization of `adjoin_slice_over_kerIntermediateField_eq_top` to the canonical
extension of $D \in \mathrm{Der}_k(B)$ to a fraction field $K$ of $B$. -/
theorem localization_adjoin_slice_over_ker_eq_top {k B K : Type*} [Field k]
    [CommRing B] [Algebra k B] [Field K] [Algebra k K] [Algebra B K] [IsScalarTower k B K]
    [IsFractionRing B K] (D : Derivation k B B) {s : K} (hs : s ≠ 0)
    (hDs : D.localization (nonZeroDivisors B) K s = s) {ι : Type*} (b : ι → K) (lam : ι → ℤ)
    (hDb : ∀ i, D.localization (nonZeroDivisors B) K (b i) = (lam i : k) • b i)
    (hgen : IntermediateField.adjoin k (Set.range b) = ⊤) :
    IntermediateField.adjoin (kerIntermediateField (D.localization (nonZeroDivisors B) K))
      ({s} : Set K) = ⊤ :=
  adjoin_slice_over_kerIntermediateField_eq_top (D.localization (nonZeroDivisors B) K) hs hDs
    b lam hDb hgen

end FractionFieldKernel

section LocalizationKernel

private lemma apply_pow_nat_eigenvector' {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (D : Derivation k B B) {a : B} {lam : ℤ} (ha : D a = (lam : k) • a) (n : ℕ) :
    D (a ^ n) = ((n : ℤ) * lam : k) • (a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D.leibniz, ih, ha, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
      Algebra.smul_def, Algebra.smul_def]
    push_cast
    ring

private lemma apply_finset_prod_eigenvector' {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
    (D : Derivation k B B) (J : Finset ι) (g : ι → B) (w : ι → ℤ)
    (hg : ∀ i ∈ J, D (g i) = (w i : k) • g i) :
    D (∏ i ∈ J, g i) = ((∑ i ∈ J, w i : ℤ) : k) • (∏ i ∈ J, g i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz]
    have hgi : D (g i) = (w i : k) • g i := hg i (Finset.mem_insert_self i J)
    have hgJ : D (∏ j ∈ J, g j) = ((∑ j ∈ J, w j : ℤ) : k) • (∏ j ∈ J, g j) :=
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [hgi, hgJ, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def, Int.cast_add, map_add]
    ring

private lemma apply_unit_inv_eigenvector {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (u : Aˣ) {μ : k} (hDu : D (u : A) = μ • (u : A)) :
    D ((u⁻¹ : Aˣ) : A) = (-μ) • ((u⁻¹ : Aˣ) : A) := by
  have h1 : D ((u : A) * ((u⁻¹ : Aˣ) : A)) = 0 := by rw [u.mul_inv, D.map_one_eq_zero]
  rw [D.leibniz, hDu, smul_eq_mul, smul_eq_mul, Algebra.smul_def] at h1
  have h2 : (u : A) * D ((u⁻¹ : Aˣ) : A) + algebraMap k A μ = 0 := by
    rwa [mul_left_comm, u.inv_mul, mul_one] at h1
  have h3 : ((u⁻¹ : Aˣ) : A) * ((u : A) * D ((u⁻¹ : Aˣ) : A)) = D ((u⁻¹ : Aˣ) : A) := by
    rw [← mul_assoc, u.inv_mul, one_mul]
  rw [← h3, eq_neg_of_add_eq_zero_left h2, neg_smul, Algebra.smul_def, mul_neg, mul_comm]

private lemma apply_unit_zpow_eigenvector {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (u : Aˣ) {μ : k} (hDu : D (u : A) = μ • (u : A)) (m : ℤ) :
    D ((u ^ m : Aˣ) : A) = ((m : k) * μ) • ((u ^ m : Aˣ) : A) := by
  have hnat : ∀ n : ℕ, D ((u ^ n : Aˣ) : A) = ((n : k) * μ) • ((u ^ n : Aˣ) : A) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, D.leibniz, ih, hDu, smul_eq_mul, smul_eq_mul,
        Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      push_cast
      ring
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have hpow := apply_unit_inv_eigenvector D (u ^ (n + 1)) (hnat (n + 1))
    rw [hpow]
    push_cast
    rw [neg_mul, neg_smul]

/-- Any $k$-algebra generated by integer-weight semi-invariants $\{b_i\}_{i \in \iota}$ for a
derivation $D \in \mathrm{Der}_k(B)$ automatically satisfies $D \in \mathrm{SSD}^*(B)$
(`IsIntSemisimpleDerivation D`). -/
theorem isIntSemisimpleDerivation_of_adjoin_eq_top {k B : Type*} [Field k] [CommRing B]
    [Algebra k B] (D : Derivation k B B) {ι : Type*} (b : ι → B) (lam : ι → ℤ)
    (hDb : ∀ i, D (b i) = (lam i : k) • b i) (hb_gen : Algebra.adjoin k (Set.range b) = ⊤) :
    IsIntSemisimpleDerivation D := by
  have hspan_int :
      (⨆ m : ℤ, Module.End.eigenspace D.toLinearMap (m : k)) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx_range : x ∈ (MvPolynomial.aeval (R := k) b).range := by
      rw [MvPolynomial.aeval_range, hb_gen]
      trivial
    obtain ⟨p, hp⟩ := hx_range
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
    rw [← hp, p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def (R := k) (p.coeff α)]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem (∑ i ∈ α.support, (α i : ℤ) * lam i) ?_
    rw [Module.End.mem_eigenspace_iff]
    change D (α.prod fun i k ↦ b i ^ k) =
      ((∑ i ∈ α.support, (α i : ℤ) * lam i : ℤ) : k) • (α.prod fun i k ↦ b i ^ k)
    rw [Finsupp.prod]
    refine apply_finset_prod_eigenvector' D α.support (fun i ↦ b i ^ α i)
      (fun i ↦ (α i : ℤ) * lam i) fun i _ ↦ ?_
    have hpow := apply_pow_nat_eigenvector' D (hDb i) (α i)
    rwa [← Int.cast_mul] at hpow
  rw [isIntSemisimpleDerivation_iff]
  refine ⟨?_, ?_⟩
  · rw [isSemisimpleDerivation_iff, isSemisimpleEndo_def]
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : x ∈ ⨆ m : ℤ, Module.End.eigenspace D.toLinearMap (m : k) := hspan_int ▸ trivial
    exact iSup_le (fun m : ℤ ↦
      le_iSup (fun μ : k ↦ Module.End.eigenspace D.toLinearMap μ) (m : k)) hx
  · intro μ hμ
    by_contra hnot
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have hv_int : v ∈ ⨆ m : ℤ, Module.End.eigenspace D.toLinearMap (m : k) := hspan_int ▸ trivial
    have hle : (⨆ m : ℤ, Module.End.eigenspace D.toLinearMap (m : k)) ≤
        ⨆ (ν : k) (_ : ν ∈ Set.range (Int.cast : ℤ → k)),
          Module.End.eigenspace D.toLinearMap ν :=
      iSup_le fun m ↦ le_iSup_of_le (m : k)
        (le_iSup (fun _ : (m : k) ∈ Set.range (Int.cast : ℤ → k) ↦
          Module.End.eigenspace D.toLinearMap (m : k)) ⟨m, rfl⟩)
    exact hv.2 (Submodule.disjoint_def.mp
      ((Module.End.eigenspaces_iSupIndep D.toLinearMap).disjoint_biSup hnot) v hv.1 (hle hv_int))

/-- Localized kernel description: over a field $k$ of characteristic zero, if
$B = k[\{b_i\}_{i \in \iota}]$ is generated by integer-weight semi-invariants
$D(b_i) = \lambda_i b_i$ ($\lambda_i \in \mathbb{Z}$) and $s \in B$ satisfies $D(s) = s$, then in
the principal localization $B_s = B[s^{-1}]$,
$\ker(D|_{B_s}) = k[\{b_i s^{-\lambda_i}\}_{i \in \iota}]$. -/
theorem kerSubalgebra_localizationAway_eq_adjoin {k B : Type*} [Field k] [CharZero k]
    [CommRing B] [Algebra k B] (D : Derivation k B B) {s : B} (hDs : D s = s) {ι : Type*}
    (b : ι → B) (lam : ι → ℤ) (hDb : ∀ i, D (b i) = (lam i : k) • b i)
    (hb_gen : Algebra.adjoin k (Set.range b) = ⊤)
    (B_s : Type*) [CommRing B_s] [Algebra k B_s] [Algebra B B_s] [IsScalarTower k B B_s]
    [IsLocalization.Away s B_s] :
    (D.localization (Submonoid.powers s) B_s).kerSubalgebra =
      Algebra.adjoin k (Set.range fun i ↦
        algebraMap B B_s (b i) *
          (((IsLocalization.Away.algebraMap_isUnit (S := B_s) s).unit ^ (-lam i) : B_sˣ) :
            B_s)) := by
  classical
  let s_unit : B_sˣ := (IsLocalization.Away.algebraMap_isUnit (S := B_s) s).unit
  let D_s : Derivation k B_s B_s := D.localization (Submonoid.powers s) B_s
  let u : ι → B_s := fun i ↦ algebraMap B B_s (b i) * ((s_unit ^ (-lam i) : B_sˣ) : B_s)
  have hs_unit_val : (s_unit : B_s) = algebraMap B B_s s := rfl
  have hDs_unit : D_s (s_unit : B_s) = (1 : k) • (s_unit : B_s) := by
    rw [hs_unit_val, one_smul]
    change D.localization (Submonoid.powers s) B_s (algebraMap B B_s s) = algebraMap B B_s s
    rw [Derivation.localization_algebraMap, hDs]
  have hDs_zpow : ∀ m : ℤ,
      D_s ((s_unit ^ m : B_sˣ) : B_s) = (m : k) • ((s_unit ^ m : B_sˣ) : B_s) := by
    intro m
    simpa [mul_one] using apply_unit_zpow_eigenvector D_s s_unit hDs_unit m
  have hDb_loc :
      ∀ i : ι, D_s (algebraMap B B_s (b i)) = (lam i : k) • algebraMap B B_s (b i) := by
    intro i
    change D.localization (Submonoid.powers s) B_s (algebraMap B B_s (b i)) =
      (lam i : k) • algebraMap B B_s (b i)
    rw [Derivation.localization_algebraMap, hDb i, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply k B B_s, ← Algebra.smul_def]
  have hle_right : Algebra.adjoin k (Set.range u) ≤ D_s.kerSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Derivation.mem_kerSubalgebra_iff]
    dsimp only [u]
    rw [D_s.leibniz, hDb_loc i, hDs_zpow (-lam i), smul_eq_mul, smul_eq_mul, Algebra.smul_def,
      Algebra.smul_def, Int.cast_neg, map_neg]
    ring
  refine le_antisymm ?_ hle_right
  intro f hf
  rw [Derivation.mem_kerSubalgebra_iff] at hf
  obtain ⟨m, x, hfm⟩ := IsLocalization.Away.surj s f
  have hpow_unit : algebraMap B B_s s ^ m = ((s_unit ^ (m : ℤ) : B_sˣ) : B_s) := by
    rw [← hs_unit_val, zpow_natCast, Units.val_pow_eq_pow_val]
  have hf_eq : f = algebraMap B B_s x * ((s_unit ^ (-(m : ℤ)) : B_sˣ) : B_s) := by
    have hmul := congrArg (· * ((s_unit ^ (-(m : ℤ)) : B_sˣ) : B_s)) hfm
    rw [hpow_unit, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, mul_one] at hmul
    exact hmul
  have hx_range : x ∈ (MvPolynomial.aeval (R := k) b).range := by
    rw [MvPolynomial.aeval_range, hb_gen]
    trivial
  obtain ⟨p, hp⟩ := hx_range
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
  let term : (ι →₀ ℕ) → B_s := fun α ↦
    p.coeff α •
      (algebraMap B B_s (∏ i ∈ α.support, b i ^ α i) * ((s_unit ^ (-(m : ℤ)) : B_sˣ) : B_s))
  let w : (ι →₀ ℕ) → ℤ := fun α ↦ (∑ i ∈ α.support, (α i : ℤ) * lam i) - (m : ℤ)
  have hf_sum : f = ∑ α ∈ p.support, term α := by
    conv_lhs => rw [hf_eq, ← hp, p.as_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, map_mul, ← IsScalarTower.algebraMap_apply k B B_s,
      mul_assoc, ← Algebra.smul_def (R := k) (p.coeff α), Finsupp.prod]
  have hterm_eig : ∀ α : ι →₀ ℕ, term α ∈ Module.End.eigenspace D_s.toLinearMap (w α : k) := by
    intro α
    rw [Module.End.mem_eigenspace_iff]
    change D_s (term α) = (w α : k) • term α
    dsimp only [term, w]
    rw [Derivation.map_smul, D_s.leibniz, hDs_zpow (-(m : ℤ))]
    have hprod_deriv :
        D_s (algebraMap B B_s (∏ i ∈ α.support, b i ^ α i)) =
          ((∑ i ∈ α.support, (α i : ℤ) * lam i : ℤ) : k) •
            algebraMap B B_s (∏ i ∈ α.support, b i ^ α i) := by
      have hb_prod : D (∏ i ∈ α.support, b i ^ α i) =
          ((∑ i ∈ α.support, (α i : ℤ) * lam i : ℤ) : k) • (∏ i ∈ α.support, b i ^ α i) := by
        refine apply_finset_prod_eigenvector' D α.support (fun i ↦ b i ^ α i)
          (fun i ↦ (α i : ℤ) * lam i) fun i _ ↦ ?_
        have hpow := apply_pow_nat_eigenvector' D (hDb i) (α i)
        rwa [← Int.cast_mul] at hpow
      change D.localization (Submonoid.powers s) B_s (algebraMap B B_s _) = _
      rw [Derivation.localization_algebraMap, hb_prod, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply k B B_s, ← Algebra.smul_def]
    rw [hprod_deriv]
    simp only [smul_eq_mul, Algebra.smul_def, Int.cast_sub, Int.cast_natCast, Int.cast_neg,
      map_sub, map_neg]
    ring
  let weights : Finset ℤ := insert 0 (p.support.image w)
  let g : ℤ → B_s := fun ν ↦ ∑ α ∈ p.support with w α = ν, term α
  have hg_eig : ∀ ν : ℤ, g ν ∈ Module.End.eigenspace D_s.toLinearMap (ν : k) := by
    intro ν
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hwa : w α = ν := (Finset.mem_filter.mp hα).2
    rw [← hwa]
    exact hterm_eig α
  have hfib : f = g 0 + ∑ ν ∈ weights.erase 0, g ν := by
    rw [hf_sum, ← Finset.sum_fiberwise_of_maps_to
      (fun α hα ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem w hα)) term,
      ← Finset.add_sum_erase weights g (Finset.mem_insert_self 0 _)]
  have hrem_zero :
      ∑ ν ∈ weights.erase 0, g ν ∈ Module.End.eigenspace D_s.toLinearMap (0 : k) := by
    have hf0 : f ∈ Module.End.eigenspace D_s.toLinearMap (0 : k) := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      exact hf
    have hg0 : g 0 ∈ Module.End.eigenspace D_s.toLinearMap (0 : k) := by
      simpa using hg_eig 0
    have hdiff : ∑ ν ∈ weights.erase 0, g ν = f - g 0 := eq_sub_of_add_eq' hfib.symm
    rw [hdiff]
    exact Submodule.sub_mem _ hf0 hg0
  have hrem_ne :
      ∑ ν ∈ weights.erase 0, g ν ∈
        ⨆ (μ : k) (_ : μ ≠ 0), Module.End.eigenspace D_s.toLinearMap μ := by
    refine Submodule.sum_mem _ fun ν hν ↦ ?_
    have hν0 : ν ≠ 0 := Finset.ne_of_mem_erase hν
    have hνk : (ν : k) ≠ 0 := Int.cast_ne_zero.mpr hν0
    exact Submodule.mem_iSup_of_mem (ν : k) (Submodule.mem_iSup_of_mem hνk (hg_eig ν))
  have hdisj : Disjoint (Module.End.eigenspace D_s.toLinearMap (0 : k))
      (⨆ (μ : k) (_ : μ ≠ 0), Module.End.eigenspace D_s.toLinearMap μ) := by
    have hbi : (⨆ (μ : k) (_ : μ ≠ 0), Module.End.eigenspace D_s.toLinearMap μ) =
        ⨆ (μ ∈ ({(0 : k)}ᶜ : Set k)), Module.End.eigenspace D_s.toLinearMap μ := by
      simp [Set.mem_compl_iff]
    rw [hbi]
    exact (Module.End.eigenspaces_iSupIndep D_s.toLinearMap).disjoint_biSup
      (Set.notMem_compl_iff.mpr rfl)
  have hrem0 : ∑ ν ∈ weights.erase 0, g ν = 0 :=
    Submodule.disjoint_def.mp hdisj _ hrem_zero hrem_ne
  rw [hrem0, add_zero] at hfib
  rw [hfib]
  refine Subalgebra.sum_mem _ fun α hα ↦ ?_
  have hw0 : w α = 0 := (Finset.mem_filter.mp hα).2
  have hm_eq : -(m : ℤ) = ∑ i ∈ α.support, (α i : ℤ) * (-lam i) := by
    rw [← sub_eq_zero.mp hw0, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hzpow_sum :
      (s_unit ^ (∑ i ∈ α.support, (α i : ℤ) * (-lam i)) : B_sˣ) =
        ∏ i ∈ α.support, s_unit ^ ((α i : ℤ) * (-lam i)) := by
    induction α.support using Finset.induction_on with
    | empty => simp
    | insert i J hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]
  have hprod_unit :
      ((s_unit ^ (-(m : ℤ)) : B_sˣ) : B_s) =
        ∏ i ∈ α.support, ((s_unit ^ (-lam i) : B_sˣ) : B_s) ^ α i := by
    rw [hm_eq, hzpow_sum, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm (α i : ℤ) (-lam i), zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  have hterm_eq : term α = p.coeff α • ∏ i ∈ α.support, u i ^ α i := by
    dsimp only [term, u]
    rw [hprod_unit, map_prod, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, mul_pow]
  rw [hterm_eq]
  refine Subalgebra.smul_mem _ (Subalgebra.prod_mem _ fun i _ ↦ ?_) _
  exact Subalgebra.pow_mem (Algebra.adjoin k (Set.range u)) (Algebra.subset_adjoin ⟨i, rfl⟩) _

/-- Intersection formula with the localized kernel: for any derivation $D \in \mathrm{Der}_k(B)$ on
a domain $B$ and $s \in B \setminus \{0\}$, $\ker(D) = \ker(D|_{B_s}) \cap B$. -/
theorem kerSubalgebra_eq_comap_localizationAway {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [IsDomain B] (D : Derivation k B B) {s : B} (hs : s ≠ 0) (B_s : Type*) [CommRing B_s]
    [Algebra k B_s] [Algebra B B_s] [IsScalarTower k B B_s] [IsLocalization.Away s B_s] :
    D.kerSubalgebra =
      (D.localization (Submonoid.powers s) B_s).kerSubalgebra.comap
        (IsScalarTower.toAlgHom k B B_s) := by
  have hle : Submonoid.powers s ≤ nonZeroDivisors B := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hs)
  have hinj : Function.Injective (algebraMap B B_s) := IsLocalization.injective B_s hle
  ext f
  rw [Subalgebra.mem_comap, IsScalarTower.toAlgHom_apply, Derivation.mem_kerSubalgebra_iff,
    Derivation.mem_kerSubalgebra_iff, Derivation.localization_algebraMap]
  exact ⟨fun hf ↦ by rw [hf, map_zero], fun hf ↦ hinj (hf.trans (map_zero _).symm)⟩

/-- Subalgebra intersection formula: under the hypotheses of
`kerSubalgebra_localizationAway_eq_adjoin` together with `[IsDomain B]` and `s ≠ 0`,
$\ker(D) = k[\{b_i s^{-\lambda_i}\}_{i \in \iota}] \cap B$. -/
theorem kerSubalgebra_eq_comap_adjoin_localizationAway {k B : Type*} [Field k] [CharZero k]
    [CommRing B] [Algebra k B] [IsDomain B] (D : Derivation k B B) {s : B} (hs : s ≠ 0)
    (hDs : D s = s) {ι : Type*} (b : ι → B) (lam : ι → ℤ)
    (hDb : ∀ i, D (b i) = (lam i : k) • b i) (hb_gen : Algebra.adjoin k (Set.range b) = ⊤)
    (B_s : Type*) [CommRing B_s] [Algebra k B_s] [Algebra B B_s] [IsScalarTower k B B_s]
    [IsLocalization.Away s B_s] :
    D.kerSubalgebra =
      (Algebra.adjoin k (Set.range fun i ↦
        algebraMap B B_s (b i) *
          (((IsLocalization.Away.algebraMap_isUnit (S := B_s) s).unit ^ (-lam i) : B_sˣ) :
            B_s))).comap
        (IsScalarTower.toAlgHom k B B_s) := by
  rw [kerSubalgebra_eq_comap_localizationAway D hs B_s,
    kerSubalgebra_localizationAway_eq_adjoin D hDs b lam hDb hb_gen B_s]

/-- Elementwise formulation of `kerSubalgebra_eq_comap_adjoin_localizationAway`:
$f \in \ker(D)$ if and only if the image of $f$ in $B_s$ lies in
$k[\{b_i s^{-\lambda_i}\}_{i \in \iota}]$. -/
theorem mem_kerSubalgebra_iff_mem_adjoin_localizationAway {k B : Type*} [Field k] [CharZero k]
    [CommRing B] [Algebra k B] [IsDomain B] (D : Derivation k B B) {s : B} (hs : s ≠ 0)
    (hDs : D s = s) {ι : Type*} (b : ι → B) (lam : ι → ℤ)
    (hDb : ∀ i, D (b i) = (lam i : k) • b i) (hb_gen : Algebra.adjoin k (Set.range b) = ⊤)
    (B_s : Type*) [CommRing B_s] [Algebra k B_s] [Algebra B B_s] [IsScalarTower k B B_s]
    [IsLocalization.Away s B_s] (f : B) :
    f ∈ D.kerSubalgebra ↔
      algebraMap B B_s f ∈
        Algebra.adjoin k (Set.range fun i ↦
          algebraMap B B_s (b i) *
            (((IsLocalization.Away.algebraMap_isUnit (S := B_s) s).unit ^ (-lam i) : B_sˣ) :
              B_s)) := by
  rw [kerSubalgebra_eq_comap_adjoin_localizationAway D hs hDs b lam hDb hb_gen B_s,
    Subalgebra.mem_comap, IsScalarTower.toAlgHom_apply]

end LocalizationKernel

section JointWitness

/-- The $\mathbb{G}_m$-action associated with `example210Deriv k` is faithful because $X_0$ has
weight $1$. -/
theorem injective_gmActionOfIntSemisimple_example210Deriv (k : Type*) [Field k] [CharZero k] :
    Function.Injective
      (gmActionOfIntSemisimple (isIntSemisimpleDerivation_example210Deriv k)) := by
  intro t₁ t₂ ht
  have hX := congrArg (fun σ ↦ σ (MvPolynomial.X 0)) ht
  have hX0 : example210Deriv k (MvPolynomial.X 0) = ((1 : ℤ) : k) • MvPolynomial.X 0 := by
    rw [example210Deriv_X_zero, Int.cast_one, one_smul]
  rw [gmActionOfIntSemisimple_apply_of_mem _ t₁ hX0,
    gmActionOfIntSemisimple_apply_of_mem _ t₂ hX0, zpow_one, zpow_one] at hX
  have hc := congrArg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff (Finsupp.single 0 1)) hX
  simp only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X, ↓reduceIte,
    mul_one] at hc
  exact Units.ext hc

/-- Concrete witness for rational-slice existence on $\overline{\mathbb{Q}}[x, y]$ with
$D = x \partial_x - y \partial_y$. -/
theorem example210_rational_slice_witness :
    let k := AlgebraicClosure ℚ
    let B := MvPolynomial (Fin 2) k
    let K := FractionRing B
    ∃ s : K, s ≠ 0 ∧
      (example210Deriv k).localization (nonZeroDivisors B) K s = s :=
  exists_rational_slice_of_injective_gmActionOfIntSemisimple
    (isIntSemisimpleDerivation_example210Deriv (AlgebraicClosure ℚ))
    (injective_gmActionOfIntSemisimple_example210Deriv (AlgebraicClosure ℚ))

/-- Concrete intended-domain joint witness instantiating rational-slice existence under a faithful
$\mathbb{G}_m$-action, the fraction-field kernel description, the localized kernel description, and
the intersection formula simultaneously on $k = \overline{\mathbb{Q}}$,
$B = \overline{\mathbb{Q}}[x, y]$, $D = x \partial_x - y \partial_y$, slice $s = x$, generators
$b = (x, y)$, and weights $\lambda = (1, -1)$. -/
theorem joint_rationalSliceKernels_witness :
    let k := AlgebraicClosure ℚ
    let B := MvPolynomial (Fin 2) k
    let D := example210Deriv k
    let s : B := MvPolynomial.X 0
    let b : Fin 2 → B := ![MvPolynomial.X 0, MvPolynomial.X 1]
    let lam : Fin 2 → ℤ := ![1, -1]
    let K := FractionRing B
    let D_K := D.localization (nonZeroDivisors B) K
    let s_K : K := algebraMap B K s
    let b_K : Fin 2 → K := fun i ↦ algebraMap B K (b i)
    let B_s := Localization.Away s
    let D_s := D.localization (Submonoid.powers s) B_s
    let s_unit : B_sˣ := (IsLocalization.Away.algebraMap_isUnit (S := B_s) s).unit
    let u_s : Fin 2 → B_s := fun i ↦ algebraMap B B_s (b i) * ((s_unit ^ (-lam i) : B_sˣ) : B_s)
    IsAlgClosed k ∧ CharZero k ∧ Algebra.FiniteType k B ∧ IsDomain B ∧
      IsIntSemisimpleDerivation D ∧ s ≠ 0 ∧ D s = s ∧
      Function.Injective (gmActionOfIntSemisimple (isIntSemisimpleDerivation_example210Deriv k)) ∧
      (s_K ≠ 0 ∧ D_K s_K = s_K) ∧
      (∀ i, D_K (b_K i) = (lam i : k) • b_K i) ∧
      IntermediateField.adjoin k (Set.range b_K) = ⊤ ∧
      kerIntermediateField D_K =
        IntermediateField.adjoin k (Set.range fun i ↦ b_K i * s_K ^ (-lam i)) ∧
      kerIntermediateField D_K =
        IntermediateField.adjoin k
          ({algebraMap B K (MvPolynomial.X 0 * MvPolynomial.X 1)} : Set K) ∧
      IntermediateField.adjoin (kerIntermediateField D_K) ({s_K} : Set K) = ⊤ ∧
      (∀ i, D (b i) = (lam i : k) • b i) ∧
      Algebra.adjoin k (Set.range b) = ⊤ ∧
      D_s.kerSubalgebra = Algebra.adjoin k (Set.range u_s) ∧
      D_s.kerSubalgebra =
        Algebra.adjoin k ({algebraMap B B_s (MvPolynomial.X 0 * MvPolynomial.X 1)} : Set B_s) ∧
      D.kerSubalgebra = D_s.kerSubalgebra.comap (IsScalarTower.toAlgHom k B B_s) ∧
      D.kerSubalgebra =
        (Algebra.adjoin k (Set.range u_s)).comap (IsScalarTower.toAlgHom k B B_s) ∧
      (∀ f : B, f ∈ D.kerSubalgebra ↔ algebraMap B B_s f ∈ Algebra.adjoin k (Set.range u_s)) ∧
      MvPolynomial.X 0 * MvPolynomial.X 1 ∈ D.kerSubalgebra ∧
      (MvPolynomial.X 0 : B) ∉ D.kerSubalgebra ∧
      (MvPolynomial.X 0 * MvPolynomial.X 1 : B) ∉ Set.range (algebraMap k B) := by
  intro k B D s b lam K D_K s_K b_K B_s D_s s_unit u_s
  have hs0 : s ≠ 0 := MvPolynomial.X_ne_zero 0
  have hDs : D s = s := example210Deriv_X_zero k
  have hsK0 : s_K ≠ 0 :=
    (map_ne_zero_iff (algebraMap B K) (IsFractionRing.injective B K)).mpr hs0
  have hDK_s : D_K s_K = s_K := by
    dsimp [D_K, s_K]
    rw [Derivation.localization_algebraMap, hDs]
  have hDb : ∀ i, D (b i) = (lam i : k) • b i := by
    intro i
    fin_cases i <;> simp [D, b, lam]
  have hDb_K : ∀ i, D_K (b_K i) = (lam i : k) • b_K i := by
    intro i
    dsimp [D_K, b_K]
    rw [Derivation.localization_algebraMap, hDb i, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply k B K, ← Algebra.smul_def]
  have hrange_b : Set.range b = Set.range (MvPolynomial.X : Fin 2 → B) := by
    ext x
    constructor <;> (rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩])
  have hb_gen : Algebra.adjoin k (Set.range b) = ⊤ := by
    rw [hrange_b, MvPolynomial.adjoin_range_X]
  have hgen_K : IntermediateField.adjoin k (Set.range b_K) = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have halg_in : ∀ g : B, algebraMap B K g ∈ IntermediateField.adjoin k (Set.range b_K) := by
      intro g
      have hg_top : g ∈ Algebra.adjoin k (Set.range b) := by rw [hb_gen]; trivial
      induction hg_top using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      | algebraMap r =>
        rw [← IsScalarTower.algebraMap_apply k B K]
        exact (IntermediateField.adjoin k (Set.range b_K)).algebraMap_mem r
      | add x y _ _ ihx ihy =>
        rw [map_add]
        exact (IntermediateField.adjoin k (Set.range b_K)).add_mem ihx ihy
      | mul x y _ _ ihx ihy =>
        rw [map_mul]
        exact (IntermediateField.adjoin k (Set.range b_K)).mul_mem ihx ihy
    exact (IntermediateField.adjoin k (Set.range b_K)).div_mem (halg_in p) (halg_in q)
  have hker_K :=
    localization_kerIntermediateField_eq_adjoin D hsK0 hDK_s b_K lam hDb_K hgen_K
  have htop_K :=
    localization_adjoin_slice_over_ker_eq_top D hsK0 hDK_s b_K lam hDb_K hgen_K
  have hker_K_xy :
      IntermediateField.adjoin k (Set.range fun i ↦ b_K i * s_K ^ (-lam i)) =
        IntermediateField.adjoin k
          ({algebraMap B K (MvPolynomial.X 0 * MvPolynomial.X 1)} : Set K) := by
    have h1 : b_K 1 * s_K ^ (-lam 1) = algebraMap B K (MvPolynomial.X 0 * MvPolynomial.X 1) := by
      dsimp [b_K, b, s_K, s, lam]
      rw [zpow_one, ← map_mul, mul_comm]
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_le_iff.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · have h0 : b_K 0 * s_K ^ (-lam 0) = 1 := by
          dsimp [b_K, b, s_K, s, lam]; rw [zpow_neg_one, mul_inv_cancel₀ hsK0]
        change b_K 0 * s_K ^ (-lam 0) ∈ _; rw [h0]
        exact (IntermediateField.adjoin k _).one_mem
      · change b_K 1 * s_K ^ (-lam 1) ∈ _; rw [h1]
        exact IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
    · rintro _ rfl
      rw [← h1]
      exact IntermediateField.subset_adjoin k _ ⟨1, rfl⟩
  have hker_Bs :=
    kerSubalgebra_localizationAway_eq_adjoin D hDs b lam hDb hb_gen B_s
  have hker_Bs_xy :
      Algebra.adjoin k (Set.range u_s) =
        Algebra.adjoin k
          ({algebraMap B B_s (MvPolynomial.X 0 * MvPolynomial.X 1)} : Set B_s) := by
    have h1 : u_s 1 = algebraMap B B_s (MvPolynomial.X 0 * MvPolynomial.X 1) := by
      dsimp [u_s, b, lam]; rw [zpow_one]
      change algebraMap B B_s (MvPolynomial.X 1) * algebraMap B B_s s = _
      rw [← map_mul, mul_comm]
    refine le_antisymm (Algebra.adjoin_le_iff.mpr ?_) (Algebra.adjoin_le_iff.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · have h0 : u_s 0 = 1 := by
          dsimp [u_s, b, lam]
          change (s_unit : B_s) * ((s_unit ^ (-1 : ℤ) : B_sˣ) : B_s) = 1
          rw [zpow_neg_one, Units.mul_inv]
        change u_s 0 ∈ _; rw [h0]; exact (Algebra.adjoin k _).one_mem
      · change u_s 1 ∈ _; rw [h1]; exact Algebra.subset_adjoin (Set.mem_singleton _)
    · rintro _ rfl
      rw [← h1]; exact Algebra.subset_adjoin ⟨1, rfl⟩
  have hcor1 := kerSubalgebra_eq_comap_localizationAway D hs0 B_s
  have hcor2 := kerSubalgebra_eq_comap_adjoin_localizationAway D hs0 hDs b lam hDb hb_gen B_s
  have hcor3 := mem_kerSubalgebra_iff_mem_adjoin_localizationAway D hs0 hDs b lam hDb hb_gen B_s
  have hX0_notMem : (MvPolynomial.X 0 : B) ∉ D.kerSubalgebra := by
    rw [Derivation.mem_kerSubalgebra_iff]
    change D s ≠ 0
    rw [hDs]
    exact hs0
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    isIntSemisimpleDerivation_example210Deriv k, hs0, hDs,
    injective_gmActionOfIntSemisimple_example210Deriv k, ⟨hsK0, hDK_s⟩, hDb_K, hgen_K,
    hker_K, hker_K.trans hker_K_xy, htop_K, hDb, hb_gen, hker_Bs, hker_Bs.trans hker_Bs_xy,
    hcor1, hcor2, hcor3, xy_mem_kerSubalgebra_example210Deriv k, hX0_notMem,
    X_zero_mul_X_one_notMem_range_algebraMap k⟩

end JointWitness

end Papers.arxiv_2603_19587
