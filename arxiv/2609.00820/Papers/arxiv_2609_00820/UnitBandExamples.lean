module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiro Hiranouchi, "Krasner Completions of
   Filtered Bands", arXiv:2609.00820, https://arxiv.org/abs/2609.00820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Band.Hyperring
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2609_00820.UnitBand

import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Multivariate Power-Series and Nodal-Curve Unit Band Examples

This module formalizes the concluding examples of Section 3.4 of Toshiro Hiranouchi,
*"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`):

1. **Multivariate power series $k\llbracket x_1, \dots, x_d \rrbracket$**: the local ring
   `LocalMvPoly k d` ($k[x_1, \dots, x_d]_{(x_1, \dots, x_d)}$), maximal ideal `localVarsIdeal k d`,
   identification of its maximal-adic completion with `MvPowerSeries (Fin d) k`
   (`adicCompletionLocalMvPolyEquiv`), the resulting Krasner completion isomorphism
   `unitBandMvPowerSeriesEquiv`, and proofs that for `1 ≤ d` neither
   `UnitBand (MvPowerSeries (Fin d) k)` nor the Krasner completion arises from any commutative
   Krasner hyperring or Krasner hyperfield (`unitBandMvPowerSeries_isEmpty_bandEquiv_hyperring`,
   `unitBandMvPowerSeries_isEmpty_bandEquiv_hyperfield`,
   `krasnerCompletionLocalMvPoly_isEmpty_bandEquiv_hyperfield`).
2. **Nodal curve $k\llbracket x, y \rrbracket / (x y)$**: the local nodal ring `LocalNodeRing k`
   ($k[x, y]_{(x, y)} / (x y)$), maximal ideal `localNodeIdeal k`, formal nodal ring
   `FormalNodeRing k`, identification of the adic completion (`adicCompletionLocalNodeEquiv`), the
   Krasner completion isomorphism (`unitBandFormalNodeEquiv`), and non-hyperring/non-hyperfield
   separation theorems (`unitBandFormalNode_isEmpty_bandEquiv_hyperring`,
   `unitBandFormalNode_isEmpty_bandEquiv_hyperfield`,
   `krasnerCompletionLocalNode_isEmpty_bandEquiv_hyperfield`).
3. **Concrete `ℚ` non-vacuity witness**: `nontrivial_formalNodeRing` and
   `exists_concrete_nonHyperfield_adic_krasnerCompletion`.

## Source correspondence

- Source paper: `band.tex` (`arXiv:2609.00820`)
  - End of Section 3.4 (Example):
    `Papers.arxiv_2609_00820.mvVarsIdeal`, `Papers.arxiv_2609_00820.LocalMvPoly`,
    `Papers.arxiv_2609_00820.localVarsIdeal`,
    `Papers.arxiv_2609_00820.adicCompletionLocalMvPolyEquiv`,
    `Papers.arxiv_2609_00820.unitBandMvPowerSeriesEquiv`,
    `Papers.arxiv_2609_00820.unitBandMvPowerSeries_isEmpty_bandEquiv_hyperring`,
    `Papers.arxiv_2609_00820.unitBandMvPowerSeries_isEmpty_bandEquiv_hyperfield`,
    `Papers.arxiv_2609_00820.krasnerCompletionLocalMvPoly_isEmpty_bandEquiv_hyperfield`,
    `Papers.arxiv_2609_00820.LocalNodeRing`, `Papers.arxiv_2609_00820.localNodeIdeal`,
    `Papers.arxiv_2609_00820.FormalNodeRing`,
    `Papers.arxiv_2609_00820.adicCompletionLocalNodeEquiv`,
    `Papers.arxiv_2609_00820.unitBandFormalNodeEquiv`,
    `Papers.arxiv_2609_00820.unitBandFormalNode_isEmpty_bandEquiv_hyperring`,
    `Papers.arxiv_2609_00820.unitBandFormalNode_isEmpty_bandEquiv_hyperfield`,
    `Papers.arxiv_2609_00820.krasnerCompletionLocalNode_isEmpty_bandEquiv_hyperfield`.
-/

public section

namespace Papers.arxiv_2609_00820

open scoped Band

universe u v w

private noncomputable def adicCompletionRingEquivOfQuotPowEquiv
    {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂] (I₁ : Ideal R₁) (I₂ : Ideal R₂)
    (e : ∀ n : ℕ, (R₁ ⧸ I₁ ^ n) ≃+* (R₂ ⧸ I₂ ^ n))
    (he : ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n) (x : R₁ ⧸ I₁ ^ n),
      Ideal.Quotient.factorPow I₂ hmn (e n x) = e m (Ideal.Quotient.factorPow I₁ hmn x)) :
    AdicCompletion I₁ R₁ ≃+* AdicCompletion I₂ R₂ :=
  let fwd : AdicCompletion I₁ R₁ →+* AdicCompletion I₂ R₂ :=
    AdicCompletion.liftRingHom I₂
      (fun n ↦ (e n).toRingHom.comp (AdicCompletion.evalₐ I₁ n).toRingHom)
      (fun {m n} hmn ↦ RingHom.ext fun x ↦ by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, he hmn, AdicCompletionHelpers.factorPow_evalₐ])
  let bwd : AdicCompletion I₂ R₂ →+* AdicCompletion I₁ R₁ :=
    AdicCompletion.liftRingHom I₁
      (fun n ↦ (e n).symm.toRingHom.comp (AdicCompletion.evalₐ I₂ n).toRingHom)
      (fun {m n} hmn ↦ RingHom.ext fun y ↦ (e m).injective <| by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, (e m).apply_symm_apply, ← he hmn, (e n).apply_symm_apply,
          AdicCompletionHelpers.factorPow_evalₐ])
  have hfwd_eval : ∀ (n : ℕ) (x : AdicCompletion I₁ R₁),
      AdicCompletion.evalₐ I₂ n (fwd x) = e n (AdicCompletion.evalₐ I₁ n x) :=
    fun n x ↦ AdicCompletion.evalₐ_liftRingHom I₂ _ _ n x
  have hbwd_eval : ∀ (n : ℕ) (y : AdicCompletion I₂ R₂),
      AdicCompletion.evalₐ I₁ n (bwd y) = (e n).symm (AdicCompletion.evalₐ I₂ n y) :=
    fun n y ↦ AdicCompletion.evalₐ_liftRingHom I₁ _ _ n y
  RingEquiv.ofRingHom fwd bwd
    (RingHom.ext fun y ↦ AdicCompletion.ext_evalₐ fun n ↦ by
      rw [RingHom.comp_apply, RingHom.id_apply, hfwd_eval, hbwd_eval, (e n).apply_symm_apply])
    (RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
      rw [RingHom.comp_apply, RingHom.id_apply, hbwd_eval, hfwd_eval, (e n).symm_apply_apply])

/-! ### Multivariate Power Series $k\llbracket x_1, \dots, x_d \rrbracket$ -/

section MvPowerSeriesExample

/-- Homogeneous maximal ideal $(x_1, \dots, x_d)$ generated by the variables in
`MvPolynomial (Fin d) k`. -/
noncomputable def mvVarsIdeal (k : Type u) [Field k] (d : ℕ) : Ideal (MvPolynomial (Fin d) k) :=
  MvPolynomial.idealOfVars (Fin d) k

lemma mvVarsIdeal_def (k : Type u) [Field k] (d : ℕ) :
    mvVarsIdeal k d = MvPolynomial.idealOfVars (Fin d) k := by rfl

/-- `mvVarsIdeal k d` is the kernel of `MvPolynomial.constantCoeff`. -/
theorem mvVarsIdeal_eq_ker_constantCoeff (k : Type u) [Field k] (d : ℕ) :
    mvVarsIdeal k d = RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin d) k →+* k) := by
  ext p
  rw [mvVarsIdeal_def, ← pow_one (MvPolynomial.idealOfVars (Fin d) k),
    MvPolynomial.mem_pow_idealOfVars_iff', RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  refine ⟨fun h ↦ h 0 (by simp), fun h0 α hα ↦ ?_⟩
  rw [(Finsupp.degree_eq_zero_iff α).mp (Nat.lt_one_iff.mp hα)]; exact h0

/-- Over a field `k`, `mvVarsIdeal k d` is a maximal ideal of `MvPolynomial (Fin d) k`. -/
instance instIsMaximalMvVarsIdeal (k : Type u) [Field k] (d : ℕ) :
    (mvVarsIdeal k d).IsMaximal := by
  rw [mvVarsIdeal_eq_ker_constantCoeff]
  exact RingHom.ker_isMaximal_of_surjective MvPolynomial.constantCoeff
    (fun c ↦ ⟨MvPolynomial.C c, by simp⟩)

/-- Over a field `k`, `mvVarsIdeal k d` is a prime ideal of `MvPolynomial (Fin d) k`. -/
instance instIsPrimeMvVarsIdeal (k : Type u) [Field k] (d : ℕ) :
    (mvVarsIdeal k d).IsPrime := Ideal.IsMaximal.isPrime inferInstance

/-- Localization $k[x_1, \dots, x_d]_{(x_1, \dots, x_d)}$ of `MvPolynomial (Fin d) k` at the maximal
ideal `mvVarsIdeal k d`. -/
abbrev LocalMvPoly (k : Type u) [Field k] (d : ℕ) : Type u :=
  Localization.AtPrime (mvVarsIdeal k d)

/-- Unique maximal ideal of `LocalMvPoly k d`. -/
noncomputable def localVarsIdeal (k : Type u) [Field k] (d : ℕ) : Ideal (LocalMvPoly k d) :=
  IsLocalRing.maximalIdeal (LocalMvPoly k d)

lemma localVarsIdeal_def (k : Type u) [Field k] (d : ℕ) :
    localVarsIdeal k d = IsLocalRing.maximalIdeal (LocalMvPoly k d) := by rfl

/-- `localVarsIdeal k d` is generated by the image of `mvVarsIdeal k d` under `algebraMap`. -/
theorem localVarsIdeal_eq_map (k : Type u) [Field k] (d : ℕ) :
    localVarsIdeal k d =
      Ideal.map (algebraMap (MvPolynomial (Fin d) k) (LocalMvPoly k d)) (mvVarsIdeal k d) :=
  Localization.AtPrime.map_eq_maximalIdeal.symm

/-- `localVarsIdeal k d` is contained in the Jacobson radical `Ideal.jacobson ⊥` of
`LocalMvPoly k d`. -/
theorem localVarsIdeal_le_jacobson (k : Type u) [Field k] (d : ℕ) :
    localVarsIdeal k d ≤ Ideal.jacobson ⊥ := IsLocalRing.maximalIdeal_le_jacobson ⊥

/-- Canonical ring isomorphism identifying the `(x_1, \dots, x_d)`-adic completion of
$k[x_1, \dots, x_d]_{(x_1, \dots, x_d)}$ with $k\llbracket x_1, \dots, x_d \rrbracket$. -/
noncomputable def adicCompletionLocalMvPolyEquiv (k : Type u) [Field k] (d : ℕ) :
    AdicCompletion (localVarsIdeal k d) (LocalMvPoly k d) ≃+* MvPowerSeries (Fin d) k :=
  (adicCompletionRingEquivOfQuotPowEquiv (mvVarsIdeal k d) (localVarsIdeal k d)
    (fun n ↦ (IsLocalization.AtPrime.equivQuotMaximalIdealPow
      (mvVarsIdeal k d) (LocalMvPoly k d) n).toRingEquiv)
    (fun _ _ _ x ↦ Quotient.inductionOn' x fun _ ↦ rfl)).symm.trans
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) k).symm.toRingEquiv

/-- Canonical band isomorphism identifying $B^\times(k\llbracket x_1, \dots, x_d \rrbracket)$ with
the Krasner completion of $B^\times(k[x_1, \dots, x_d]_{(x_1, \dots, x_d)})$ with respect to
$(1 + I^n)_{n \ge 1}$. -/
noncomputable def unitBandMvPowerSeriesEquiv (k : Type u) [Field k] (d : ℕ) :
    UnitBand (MvPowerSeries (Fin d) k) ≃ᵇ
      (unitBandFiltration (localVarsIdeal k d)).KrasnerCompletion :=
  (UnitBand.mapEquiv (adicCompletionLocalMvPolyEquiv k d).symm).trans
    (unitBandAdicComparisonEquiv (localVarsIdeal k d) (localVarsIdeal_le_jacobson k d))

/-- When `1 ≤ d`, `UnitBand (MvPowerSeries (Fin d) k)` is not isomorphic as a band to
`HyperringBand H` for any commutative Krasner hyperring `H`. -/
theorem unitBandMvPowerSeries_isEmpty_bandEquiv_hyperring (k : Type u) [Field k] {d : ℕ}
    (hd : 1 ≤ d) (H : Type w) [CommKrasnerHyperring H] :
    IsEmpty (UnitBand (MvPowerSeries (Fin d) k) ≃ᵇ HyperringBand H) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let t : MvPowerSeries (Fin d) k := MvPowerSeries.X i₀
  have hu_neg1_add : IsUnit (-1 + t) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_neg, map_one,
      MvPowerSeries.constantCoeff_X, add_zero]
    exact isUnit_one.neg
  let a : UnitBand (MvPowerSeries (Fin d) k) := 1
  let b : UnitBand (MvPowerSeries (Fin d) k) := UnitBand.ofUnit hu_neg1_add.unit
  refine Band.isEmpty_bandEquiv_hyperringBand_of_add_notMem'
    (unitSubband (MvPowerSeries (Fin d) k)) (a := a) (b := b) ?_ H
  have hsum : (a : MvPowerSeries (Fin d) k) + (b : MvPowerSeries (Fin d) k) = t := by
    dsimp only [a, b]
    rw [OneMemClass.coe_one, UnitBand.coe_ofUnit, hu_neg1_add.unit_spec, add_neg_cancel_left]
  rw [hsum, mem_unitSubband_iff]
  rintro (ht0 | htu)
  · have hcoeff : MvPowerSeries.coeff (Finsupp.single i₀ 1) t = 1 :=
      MvPowerSeries.coeff_index_single_self_X i₀
    rw [ht0, map_zero] at hcoeff; exact zero_ne_one hcoeff
  · rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X] at htu
    exact not_isUnit_zero htu

/-- When `1 ≤ d`, `UnitBand (MvPowerSeries (Fin d) k)` does not arise from any Krasner hyperfield
`H`. -/
theorem unitBandMvPowerSeries_isEmpty_bandEquiv_hyperfield (k : Type u) [Field k] {d : ℕ}
    (hd : 1 ≤ d) (H : Type w) [KrasnerHyperfield H] :
    IsEmpty (UnitBand (MvPowerSeries (Fin d) k) ≃ᵇ HyperringBand H) :=
  unitBandMvPowerSeries_isEmpty_bandEquiv_hyperring k hd H

/-- When `1 ≤ d`, the Krasner completion of `UnitBand (LocalMvPoly k d)` with respect to
`unitBandFiltration (localVarsIdeal k d)` does not arise from any Krasner hyperfield `H`. -/
theorem krasnerCompletionLocalMvPoly_isEmpty_bandEquiv_hyperfield (k : Type u) [Field k] {d : ℕ}
    (hd : 1 ≤ d) (H : Type w) [KrasnerHyperfield H] :
    IsEmpty ((unitBandFiltration (localVarsIdeal k d)).KrasnerCompletion ≃ᵇ HyperringBand H) :=
  ⟨fun e ↦ (unitBandMvPowerSeries_isEmpty_bandEquiv_hyperfield k hd H).false
    ((unitBandMvPowerSeriesEquiv k d).trans e)⟩

end MvPowerSeriesExample

/-! ### Nodal-Curve Power Series $k\llbracket x, y \rrbracket / (x y)$ -/

section NodalCurveExample

/-- Local nodal-curve ring $k[x, y]_{(x, y)} / (x y)$ over a field `k`. -/
abbrev LocalNodeRing (k : Type u) [Field k] : Type u :=
  LocalMvPoly k 2 ⧸
    Ideal.span {(algebraMap (MvPolynomial (Fin 2) k) (LocalMvPoly k 2)
      (MvPolynomial.X 0 * MvPolynomial.X 1))}

/-- Maximal ideal $(x, y)$ of `LocalNodeRing k`, defined as the image of `localVarsIdeal k 2`. -/
noncomputable def localNodeIdeal (k : Type u) [Field k] :
    @Ideal (LocalNodeRing k) CommRing.toCommSemiring.toSemiring :=
  Ideal.map (Ideal.Quotient.mk _) (localVarsIdeal k 2)

lemma localNodeIdeal_def (k : Type u) [Field k] :
    localNodeIdeal k = Ideal.map (Ideal.Quotient.mk _) (localVarsIdeal k 2) := by rfl

/-- Formal nodal-curve power-series ring $k\llbracket x, y \rrbracket / (x y)$ over a field `k`. -/
abbrev FormalNodeRing (k : Type u) [Field k] : Type u :=
  MvPowerSeries (Fin 2) k ⧸
    Ideal.span {((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k))}

/-- `localNodeIdeal k` is contained in the Jacobson radical `Ideal.jacobson ⊥` of
`LocalNodeRing k`. -/
theorem localNodeIdeal_le_jacobson (k : Type u) [Field k] :
    localNodeIdeal k ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.jacobson, Ideal.mem_sInf]
  rintro M ⟨_, hMmax⟩
  let qMap := Ideal.Quotient.mk
    (Ideal.span {(algebraMap (MvPolynomial (Fin 2) k) (LocalMvPoly k 2)
      (MvPolynomial.X 0 * MvPolynomial.X 1))})
  have hcomap_max : (M.comap qMap).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective qMap Ideal.Quotient.mk_surjective
  have hcomap_eq : M.comap qMap = localVarsIdeal k 2 := IsLocalRing.eq_maximalIdeal hcomap_max
  have hmap_eq : localNodeIdeal k = M := by
    rw [localNodeIdeal_def, ← hcomap_eq]
    exact Ideal.map_comap_of_surjective qMap Ideal.Quotient.mk_surjective M
  exact hmap_eq ▸ hx

private lemma mem_span_X0_mul_X1_mvPowerSeries_iff {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} :
    f ∈ Ideal.span {((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k))} ↔
      ∀ α : Fin 2 →₀ ℕ, (α 0 = 0 ∨ α 1 = 0) → MvPowerSeries.coeff α f = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩ α (hα0 | hα1)
    · exact MvPowerSeries.X_dvd_iff.mp ⟨MvPowerSeries.X 1 * g, mul_assoc _ _ _⟩ α hα0
    · exact MvPowerSeries.X_dvd_iff.mp ⟨MvPowerSeries.X 0 * g, by ring⟩ α hα1
  · intro h
    obtain ⟨ψ, rfl⟩ :=
      (MvPowerSeries.X_dvd_iff (s := (0 : Fin 2))).mpr fun α hα0 ↦ h α (Or.inl hα0)
    have hcoeff_shift : ∀ β : Fin 2 →₀ ℕ,
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1 + β) (MvPowerSeries.X 0 * ψ) =
          MvPowerSeries.coeff β ψ := fun β ↦ by
      rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single (0 : Fin 2) 1, β)]
      · rw [MvPowerSeries.coeff_index_single_self_X, one_mul]
      · rintro ⟨u, v⟩ huv hne
        rw [MvPowerSeries.coeff_X]
        split_ifs with hu
        · subst hu; rw [Finset.mem_antidiagonal] at huv
          exact (hne (Prod.ext rfl (add_left_cancel huv))).elim
        · exact zero_mul _
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    have hψ : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ∣ ψ :=
      MvPowerSeries.X_dvd_iff.mpr fun β hβ1 ↦ by
        rw [← hcoeff_shift β]
        exact h (Finsupp.single 0 1 + β) (Or.inr (by simp [hβ1]))
    obtain ⟨χ, rfl⟩ := hψ
    exact ⟨χ, (mul_assoc _ _ _).symm⟩

private lemma mem_pow_sup_span_X0_mul_X1_mvPoly_iff {k : Type u} [Field k] (n : ℕ)
    {p : MvPolynomial (Fin 2) k} :
    p ∈ mvVarsIdeal k 2 ^ n ⊔
        Ideal.span {((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k))} ↔
      ∀ α : Fin 2 →₀ ℕ, Finsupp.degree α < n → (α 0 = 0 ∨ α 1 = 0) → p.coeff α = 0 := by
  refine ⟨?_, ?_⟩
  · intro hp α hdeg haxis
    rcases Submodule.mem_sup.mp hp with ⟨q, hq, r, hr, rfl⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hq0 : q.coeff α = 0 := (MvPolynomial.mem_pow_idealOfVars_iff' n q).mp hq α hdeg
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hr
    have hr_ps : ((MvPolynomial.X 0 * MvPolynomial.X 1 * g : MvPolynomial (Fin 2) k) :
        MvPowerSeries (Fin 2) k) ∈
        Ideal.span {((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k))} :=
      Ideal.mem_span_singleton.mpr ⟨(g : MvPowerSeries (Fin 2) k), by simp⟩
    have hr0 : (MvPolynomial.X 0 * MvPolynomial.X 1 * g).coeff α = 0 := by
      rw [← MvPolynomial.coeff_coe]
      exact mem_span_X0_mul_X1_mvPowerSeries_iff.mp hr_ps α haxis
    rw [hq0, hr0, add_zero]
  · intro h
    rw [p.as_sum]
    refine sum_mem fun α hα ↦ ?_
    by_cases hdeg : n ≤ Finsupp.degree α
    · exact Ideal.mem_sup_left ((MvPolynomial.monomial_mem_pow_idealOfVars_iff n α
        (MvPolynomial.mem_support_iff.mp hα)).mpr hdeg)
    · refine Ideal.mem_sup_right ?_
      have hne0 : p.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
      have haxis : ¬ (α 0 = 0 ∨ α 1 = 0) := fun hax ↦ hne0 (h α (Nat.lt_of_not_ge hdeg) hax)
      push Not at haxis
      let δ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      have hδ : δ ≤ α := fun i ↦ by
        fin_cases i
        · simpa [δ] using Nat.one_le_iff_ne_zero.mpr haxis.1
        · simpa [δ] using Nat.one_le_iff_ne_zero.mpr haxis.2
      rw [Ideal.mem_span_singleton]
      refine ⟨MvPolynomial.monomial (α - δ) (p.coeff α), ?_⟩
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.monomial_mul_monomial, one_mul]
      change MvPolynomial.monomial _ _ = MvPolynomial.monomial (δ + (α - δ)) (p.coeff α)
      rw [add_tsub_cancel_of_le hδ]

private lemma ideal_map_pow_of_mul_comm {R S : Type*} [Semiring R] [Semiring S]
    (hS : ∀ a b : S, a * b = b * a) (f : R →+* S) (I : Ideal R) :
    ∀ n : ℕ, Ideal.map f (I ^ n) = Ideal.map f I ^ n
  | 0 => by rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top,
      Ideal.map_top]
  | n + 1 => by
    rw [Submodule.pow_succ, Submodule.pow_succ, ← ideal_map_pow_of_mul_comm hS f I n]
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
      rw [Ideal.mem_comap, map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem f ha) (Ideal.mem_map_of_mem f hb)
    · refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact add_mem h1 h2)
        (fun r _ _ h1 ↦ by
          change (r * _) * y ∈ _; rw [mul_assoc]; exact Ideal.mul_mem_left _ r h1) hx
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
        (fun r _ _ h1 ↦ by
          change f a * (r * _) ∈ _
          rw [← mul_assoc, hS (f a) r, mul_assoc]
          exact Ideal.mul_mem_left _ r h1) hy
      rintro _ ⟨b, hb, rfl⟩
      rw [← map_mul]
      exact Ideal.mem_map_of_mem f (Ideal.mul_mem_mul ha hb)

private noncomputable def localNodeQuotPowEquiv (k : Type u) [Field k] (n : ℕ) :
    (MvPolynomial (Fin 2) k ⧸
        (mvVarsIdeal k 2 ^ n ⊔
          Ideal.span {((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k))})) ≃+*
      (LocalNodeRing k ⧸ localNodeIdeal k ^ n) := by
  let P := MvPolynomial (Fin 2) k
  let L := LocalMvPoly k 2
  let J_P : Ideal P := Ideal.span {((MvPolynomial.X 0 * MvPolynomial.X 1 : P))}
  let J_L : Ideal L := Ideal.span {(algebraMap P L (MvPolynomial.X 0 * MvPolynomial.X 1))}
  let qL : L →+* LocalNodeRing k := Ideal.Quotient.mk J_L
  let qR : LocalNodeRing k →+* LocalNodeRing k ⧸ localNodeIdeal k ^ n :=
    Ideal.Quotient.mk (localNodeIdeal k ^ n)
  have hmul_comm : ∀ a b : LocalNodeRing k, a * b = b * a := fun a b ↦
    Quotient.inductionOn₂' a b fun x y ↦ congrArg (Ideal.Quotient.mk J_L) (mul_comm x y)
  have hmap_pow : Ideal.map (qL.comp (algebraMap P L)) (mvVarsIdeal k 2 ^ n) =
      localNodeIdeal k ^ n := by
    rw [ideal_map_pow_of_mul_comm hmul_comm, ← Ideal.map_map, ← localVarsIdeal_eq_map,
      ← localNodeIdeal_def]
  let fwd : (P ⧸ (mvVarsIdeal k 2 ^ n ⊔ J_P)) →+* (LocalNodeRing k ⧸ localNodeIdeal k ^ n) :=
    Ideal.Quotient.lift (mvVarsIdeal k 2 ^ n ⊔ J_P) ((qR.comp qL).comp (algebraMap P L))
      (fun p hp ↦ by
        rcases Submodule.mem_sup.mp hp with ⟨a, ha, b, hb, rfl⟩
        have ha0 : qR (qL (algebraMap P L a)) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, ← hmap_pow]
          exact Ideal.mem_map_of_mem (qL.comp (algebraMap P L)) ha
        have hb0 : qL (algebraMap P L b) = 0 := by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
          have hmem : algebraMap P L (MvPolynomial.X 0 * MvPolynomial.X 1 * c) ∈ J_L := by
            rw [map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        simp [ha0, hb0])
  let eLoc := IsLocalization.AtPrime.equivQuotMaximalIdealPow (mvVarsIdeal k 2) L n
  let ψ : L →+* (P ⧸ (mvVarsIdeal k 2 ^ n ⊔ J_P)) :=
    (Ideal.Quotient.factor (le_sup_left : mvVarsIdeal k 2 ^ n ≤ mvVarsIdeal k 2 ^ n ⊔ J_P)).comp
      (eLoc.symm.toRingHom.comp (Ideal.Quotient.mk (localVarsIdeal k 2 ^ n)))
  have hψ_alg : ∀ p : P, ψ (algebraMap P L p) =
      Ideal.Quotient.mk (mvVarsIdeal k 2 ^ n ⊔ J_P) p := fun p ↦ by
    have he : eLoc (Ideal.Quotient.mk (mvVarsIdeal k 2 ^ n) p) =
        Ideal.Quotient.mk (localVarsIdeal k 2 ^ n) (algebraMap P L p) := rfl
    change Ideal.Quotient.factor le_sup_left
      (eLoc.symm (Ideal.Quotient.mk (localVarsIdeal k 2 ^ n) (algebraMap P L p))) = _
    rw [← he, eLoc.symm_apply_apply]; rfl
  let ψ' : LocalNodeRing k →+* (P ⧸ (mvVarsIdeal k 2 ^ n ⊔ J_P)) :=
    Ideal.Quotient.lift J_L ψ fun z hz ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [map_mul, hψ_alg]
      have h0 : Ideal.Quotient.mk (mvVarsIdeal k 2 ^ n ⊔ J_P)
          (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span rfl))
      rw [h0, zero_mul]
  let bwd : (LocalNodeRing k ⧸ localNodeIdeal k ^ n) →+* (P ⧸ (mvVarsIdeal k 2 ^ n ⊔ J_P)) :=
    Ideal.Quotient.lift (localNodeIdeal k ^ n) ψ' fun y hy ↦ by
      rw [← hmap_pow] at hy
      refine Submodule.span_induction ?_ (map_zero ψ')
        (fun _ _ _ _ hx₁ hx₂ ↦ by rw [map_add, hx₁, hx₂, add_zero])
        (fun c _ _ hx ↦ by change ψ' (c * _) = 0; rw [map_mul, hx, mul_zero]) hy
      rintro _ ⟨p, hp, rfl⟩
      change ψ (algebraMap P L p) = 0
      rw [hψ_alg, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_sup_left hp
  have hbwd_fwd : bwd.comp fwd = RingHom.id _ :=
    RingHom.ext fun x ↦ Quotient.inductionOn' x fun p ↦ hψ_alg p
  have hfwd_surj : Function.Surjective fwd := fun w ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
      (eLoc.symm (Ideal.Quotient.mk (localVarsIdeal k 2 ^ n) z))
    have hz_eq : Ideal.Quotient.mk (localVarsIdeal k 2 ^ n) (algebraMap P L p) =
        Ideal.Quotient.mk (localVarsIdeal k 2 ^ n) z :=
      (congrArg eLoc hp).trans (eLoc.apply_symm_apply _)
    have hsub : algebraMap P L p - z ∈ localVarsIdeal k 2 ^ n :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hz_eq
    refine ⟨Ideal.Quotient.mk _ p, ?_⟩
    change qR (qL (algebraMap P L p)) = qR (qL z)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      localNodeIdeal_def, ← ideal_map_pow_of_mul_comm hmul_comm]
    exact Ideal.mem_map_of_mem qL hsub
  exact RingEquiv.ofRingHom fwd bwd
    (RingHom.ext fun w ↦ by
      obtain ⟨x, rfl⟩ := hfwd_surj w
      exact congrArg fwd (DFunLike.congr_fun hbwd_fwd x))
    hbwd_fwd

private lemma factorPow_localNodeQuotPowEquiv (k : Type u) [Field k] {m n : ℕ} (hmn : m ≤ n)
    (x : MvPolynomial (Fin 2) k ⧸
      (mvVarsIdeal k 2 ^ n ⊔
        Ideal.span {((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k))})) :
    Ideal.Quotient.factorPow (localNodeIdeal k) hmn (localNodeQuotPowEquiv k n x) =
      localNodeQuotPowEquiv k m
        (Ideal.Quotient.factor (sup_le_sup_right (Ideal.pow_le_pow_right hmn) _) x) :=
  Quotient.inductionOn' x fun _ ↦ rfl

/-- Canonical ring isomorphism identifying the `(x, y)`-adic completion of
$k[x, y]_{(x, y)} / (x y)$ with $k\llbracket x, y \rrbracket / (x y)$. -/
noncomputable def adicCompletionLocalNodeEquiv (k : Type u) [Field k] :
    AdicCompletion (localNodeIdeal k) (LocalNodeRing k) ≃+* FormalNodeRing k := by
  let J_P : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span {((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k))}
  let J_S : Ideal (MvPowerSeries (Fin 2) k) :=
    Ideal.span {((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k))}
  let truncNode : ∀ n : ℕ, MvPowerSeries (Fin 2) k →+*
      MvPolynomial (Fin 2) k ⧸ (mvVarsIdeal k 2 ^ n ⊔ J_P) := fun n ↦
    (Ideal.Quotient.factor
      (le_sup_left : mvVarsIdeal k 2 ^ n ≤ mvVarsIdeal k 2 ^ n ⊔ J_P)).comp
      (MvPowerSeries.truncTotalAlgHom (Fin 2) k n).toRingHom
  have htrunc_apply : ∀ (n : ℕ) (f : MvPowerSeries (Fin 2) k),
      truncNode n f =
        Ideal.Quotient.mk (mvVarsIdeal k 2 ^ n ⊔ J_P) (MvPowerSeries.truncTotal n f) :=
    fun _ _ ↦ rfl
  let descNode : ∀ n : ℕ, FormalNodeRing k →+* LocalNodeRing k ⧸ localNodeIdeal k ^ n := fun n ↦
    (localNodeQuotPowEquiv k n).toRingHom.comp <|
      Ideal.Quotient.lift J_S (truncNode n) fun f hf ↦ by
        rw [htrunc_apply, Ideal.Quotient.eq_zero_iff_mem, mem_pow_sup_span_X0_mul_X1_mvPoly_iff]
        intro α hdeg haxis
        rw [MvPowerSeries.coeff_truncTotal _ hdeg]
        exact mem_span_X0_mul_X1_mvPowerSeries_iff.mp hf α haxis
  have hdesc_compat : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow (localNodeIdeal k) hmn).comp (descNode n) = descNode m := by
    intro m n hmn
    refine RingHom.ext fun q ↦ Quotient.inductionOn' q fun f ↦ ?_
    change Ideal.Quotient.factorPow (localNodeIdeal k) hmn
        (localNodeQuotPowEquiv k n (truncNode n f)) =
      localNodeQuotPowEquiv k m (truncNode m f)
    rw [factorPow_localNodeQuotPowEquiv]
    refine congrArg (localNodeQuotPowEquiv k m) ?_
    rw [htrunc_apply, htrunc_apply, Ideal.Quotient.factor_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact Ideal.mem_sup_left
      (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hmn (le_refl m) f)
  let toAdic : FormalNodeRing k →+* AdicCompletion (localNodeIdeal k) (LocalNodeRing k) :=
    AdicCompletion.liftRingHom (localNodeIdeal k) descNode hdesc_compat
  have hbij : Function.Bijective toAdic := by
    refine ⟨?_, ?_⟩
    · rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [RingHom.mem_ker] at hq
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, mem_span_X0_mul_X1_mvPowerSeries_iff]
      intro α haxis
      have hn : AdicCompletion.evalₐ (localNodeIdeal k) (Finsupp.degree α + 1)
          (toAdic (Ideal.Quotient.mk J_S f)) = 0 := by rw [hq, map_zero]
      rw [AdicCompletion.evalₐ_liftRingHom] at hn
      have htr0 : truncNode (Finsupp.degree α + 1) f = 0 :=
        (localNodeQuotPowEquiv k (Finsupp.degree α + 1)).injective (hn.trans (map_zero _).symm)
      rw [htrunc_apply, Ideal.Quotient.eq_zero_iff_mem,
        mem_pow_sup_span_X0_mul_X1_mvPoly_iff] at htr0
      have hc := htr0 α (Nat.lt_succ_self _) haxis
      rwa [MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_self _)] at hc
    · intro y
      let q : ∀ n : ℕ, MvPolynomial (Fin 2) k ⧸ (mvVarsIdeal k 2 ^ n ⊔ J_P) := fun n ↦
        (localNodeQuotPowEquiv k n).symm (AdicCompletion.evalₐ (localNodeIdeal k) n y)
      have hq_compat : ∀ {m n : ℕ} (hmn : m ≤ n),
          Ideal.Quotient.factor (sup_le_sup_right (Ideal.pow_le_pow_right hmn) J_P) (q n) =
            q m := fun {m n} hmn ↦ (localNodeQuotPowEquiv k m).injective <| by
        rw [← factorPow_localNodeQuotPowEquiv k hmn, (localNodeQuotPowEquiv k n).apply_symm_apply,
          (localNodeQuotPowEquiv k m).apply_symm_apply, AdicCompletionHelpers.factorPow_evalₐ]
      let f : MvPowerSeries (Fin 2) k := fun α ↦
        if α 0 = 0 ∨ α 1 = 0 then (Quotient.out (q (Finsupp.degree α + 1))).coeff α else 0
      refine ⟨Ideal.Quotient.mk J_S f, AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
      rw [AdicCompletion.evalₐ_liftRingHom]
      change localNodeQuotPowEquiv k n (truncNode n f) =
        AdicCompletion.evalₐ (localNodeIdeal k) n y
      suffices hqn : truncNode n f = q n by
        rw [hqn]; exact (localNodeQuotPowEquiv k n).apply_symm_apply _
      rw [htrunc_apply, ← Ideal.Quotient.mk_out (q n), Ideal.Quotient.mk_eq_mk_iff_sub_mem,
        mem_pow_sup_span_X0_mul_X1_mvPoly_iff]
      intro α hdeg haxis
      rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal _ hdeg]
      have hfα : MvPowerSeries.coeff α f =
          (Quotient.out (q (Finsupp.degree α + 1))).coeff α := by
        change (if α 0 = 0 ∨ α 1 = 0 then _ else 0) = _
        exact ite_eq_left_iff.mpr fun h ↦ (h haxis).elim
      rw [hfα]
      have hle : Finsupp.degree α + 1 ≤ n := Nat.succ_le_of_lt hdeg
      have hout_eq : Ideal.Quotient.mk (mvVarsIdeal k 2 ^ (Finsupp.degree α + 1) ⊔ J_P)
          (Quotient.out (q n)) =
          Ideal.Quotient.mk (mvVarsIdeal k 2 ^ (Finsupp.degree α + 1) ⊔ J_P)
            (Quotient.out (q (Finsupp.degree α + 1))) := by
        calc Ideal.Quotient.mk _ (Quotient.out (q n)) =
              Ideal.Quotient.factor (sup_le_sup_right (Ideal.pow_le_pow_right hle) J_P)
                (Ideal.Quotient.mk _ (Quotient.out (q n))) := rfl
          _ = Ideal.Quotient.factor (sup_le_sup_right (Ideal.pow_le_pow_right hle) J_P) (q n) := by
              rw [Ideal.Quotient.mk_out]
          _ = q (Finsupp.degree α + 1) := hq_compat hle
          _ = Ideal.Quotient.mk _ (Quotient.out (q (Finsupp.degree α + 1))) :=
              (Ideal.Quotient.mk_out _).symm
      have hmem_out := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hout_eq.symm
      have h0 := (mem_pow_sup_span_X0_mul_X1_mvPoly_iff (Finsupp.degree α + 1)).mp hmem_out α
        (Nat.lt_succ_self _) haxis
      rwa [MvPolynomial.coeff_sub] at h0
  exact (RingEquiv.ofBijective toAdic hbij).symm

/-- Canonical band isomorphism identifying $B^\times(k\llbracket x, y \rrbracket / (x y))$ with the
Krasner completion of $B^\times(k[x, y]_{(x, y)} / (x y))$ with respect to
$(1 + I^n)_{n \ge 1}$. -/
noncomputable def unitBandFormalNodeEquiv (k : Type u) [Field k] :
    UnitBand (FormalNodeRing k) ≃ᵇ
      (unitBandFiltration (localNodeIdeal k)).KrasnerCompletion :=
  (UnitBand.mapEquiv (adicCompletionLocalNodeEquiv k).symm).trans
    (unitBandAdicComparisonEquiv (localNodeIdeal k) (localNodeIdeal_le_jacobson k))

private noncomputable def formalNodeFirstAxisHom (k : Type u) [Field k] :
    FormalNodeRing k →+* PowerSeries k :=
  let π₀ : MvPowerSeries (Fin 2) k →+* PowerSeries k :=
    (PowerSeries.map (MvPowerSeries.constantCoeff : MvPowerSeries (Fin 1) k →+* k)).comp
      (MvPowerSeries.finSuccEquiv k 1).toRingHom
  Ideal.Quotient.lift
    (Ideal.span {((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k))}) π₀
    fun f hf ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
      have hX1 : π₀ (MvPowerSeries.X 1) = 0 := by
        have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
        rw [h1]
        change PowerSeries.map MvPowerSeries.constantCoeff
          (MvPowerSeries.finSuccEquiv k 1 (MvPowerSeries.X (0 : Fin 1).succ)) = 0
        rw [MvPowerSeries.finSuccEquiv_X_succ, PowerSeries.map_C, MvPowerSeries.constantCoeff_X,
          map_zero]
      rw [map_mul, map_mul, hX1, mul_zero, zero_mul]

private lemma formalNodeFirstAxisHom_mk_X0 (k : Type u) [Field k] :
    formalNodeFirstAxisHom k (Ideal.Quotient.mk _ (MvPowerSeries.X 0)) = PowerSeries.X := by
  change PowerSeries.map MvPowerSeries.constantCoeff
    (MvPowerSeries.finSuccEquiv k 1 (MvPowerSeries.X 0)) = PowerSeries.X
  rw [MvPowerSeries.finSuccEquiv_X_zero, PowerSeries.map_X]

/-- For every field `k`, `FormalNodeRing k` is nontrivial. -/
instance nontrivial_formalNodeRing (k : Type u) [Field k] : Nontrivial (FormalNodeRing k) :=
  ⟨⟨0, Ideal.Quotient.mk _ (MvPowerSeries.X 0), fun h ↦ PowerSeries.X_ne_zero (by
    rw [← formalNodeFirstAxisHom_mk_X0 k, ← h, map_zero])⟩⟩

/-- `UnitBand (FormalNodeRing k)` is not isomorphic as a band to `HyperringBand H` for any
commutative Krasner hyperring `H`. -/
theorem unitBandFormalNode_isEmpty_bandEquiv_hyperring (k : Type u) [Field k]
    (H : Type w) [CommKrasnerHyperring H] :
    IsEmpty (UnitBand (FormalNodeRing k) ≃ᵇ HyperringBand H) := by
  let qMap := Ideal.Quotient.mk
    (Ideal.span {((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k))})
  let t : FormalNodeRing k := qMap (MvPowerSeries.X 0)
  have hu_ps : IsUnit (-1 + MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_neg, map_one,
      MvPowerSeries.constantCoeff_X, add_zero]
    exact isUnit_one.neg
  have hu_node : IsUnit (-1 + t) := by
    have hmap : qMap (-1 + MvPowerSeries.X 0) = -1 + t := by simp [t]
    exact hmap ▸ hu_ps.map qMap
  let a : UnitBand (FormalNodeRing k) := 1
  let b : UnitBand (FormalNodeRing k) := UnitBand.ofUnit hu_node.unit
  refine Band.isEmpty_bandEquiv_hyperringBand_of_add_notMem'
    (unitSubband (FormalNodeRing k)) (a := a) (b := b) ?_ H
  have hsum : (a : FormalNodeRing k) + (b : FormalNodeRing k) = t := by
    dsimp only [a, b]
    rw [OneMemClass.coe_one, UnitBand.coe_ofUnit, hu_node.unit_spec, add_neg_cancel_left]
  rw [hsum, mem_unitSubband_iff]
  rintro (ht0 | htu)
  · have hX : (PowerSeries.X : PowerSeries k) = 0 := by
      rw [← formalNodeFirstAxisHom_mk_X0 k]
      change formalNodeFirstAxisHom k t = 0; rw [ht0, map_zero]
    exact PowerSeries.X_ne_zero hX
  · have huX : IsUnit (PowerSeries.X : PowerSeries k) := by
      rw [← formalNodeFirstAxisHom_mk_X0 k]; exact htu.map (formalNodeFirstAxisHom k)
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at huX
    exact not_isUnit_zero huX

/-- `UnitBand (FormalNodeRing k)` does not arise from any Krasner hyperfield `H`. -/
theorem unitBandFormalNode_isEmpty_bandEquiv_hyperfield (k : Type u) [Field k]
    (H : Type w) [KrasnerHyperfield H] :
    IsEmpty (UnitBand (FormalNodeRing k) ≃ᵇ HyperringBand H) :=
  unitBandFormalNode_isEmpty_bandEquiv_hyperring k H

/-- The Krasner completion of `UnitBand (LocalNodeRing k)` with respect to
`unitBandFiltration (localNodeIdeal k)` does not arise from any Krasner hyperfield `H`. -/
theorem krasnerCompletionLocalNode_isEmpty_bandEquiv_hyperfield (k : Type u) [Field k]
    (H : Type w) [KrasnerHyperfield H] :
    IsEmpty ((unitBandFiltration (localNodeIdeal k)).KrasnerCompletion ≃ᵇ HyperringBand H) :=
  ⟨fun e ↦ (unitBandFormalNode_isEmpty_bandEquiv_hyperfield k H).false
    ((unitBandFormalNodeEquiv k).trans e)⟩

end NodalCurveExample

/-! ### Concrete Non-Vacuity Witness over `ℚ` -/

/-- Concrete non-vacuity check over `ℚ`: both `UnitBand (MvPowerSeries (Fin 1) ℚ)` and
`UnitBand (FormalNodeRing ℚ)` are nontrivial idylls isomorphic to the corresponding Krasner
completions, and neither Krasner completion arises from any Krasner hyperfield `H`. -/
theorem exists_concrete_nonHyperfield_adic_krasnerCompletion :
    (Band.IsIdyll (UnitBand (MvPowerSeries (Fin 1) ℚ)) ∧
      Nonempty (UnitBand (MvPowerSeries (Fin 1) ℚ) ≃ᵇ
        (unitBandFiltration (localVarsIdeal ℚ 1)).KrasnerCompletion) ∧
      ∀ (H : Type w) [KrasnerHyperfield H],
        IsEmpty ((unitBandFiltration (localVarsIdeal ℚ 1)).KrasnerCompletion ≃ᵇ
          HyperringBand H)) ∧
    (Band.IsIdyll (UnitBand (FormalNodeRing ℚ)) ∧
      Nonempty (UnitBand (FormalNodeRing ℚ) ≃ᵇ
        (unitBandFiltration (localNodeIdeal ℚ)).KrasnerCompletion) ∧
      ∀ (H : Type w) [KrasnerHyperfield H],
        IsEmpty ((unitBandFiltration (localNodeIdeal ℚ)).KrasnerCompletion ≃ᵇ
          HyperringBand H)) :=
  ⟨⟨inferInstance, ⟨unitBandMvPowerSeriesEquiv ℚ 1⟩,
      fun H _ ↦ krasnerCompletionLocalMvPoly_isEmpty_bandEquiv_hyperfield ℚ le_rfl H⟩,
   ⟨inferInstance, ⟨unitBandFormalNodeEquiv ℚ⟩,
      fun H _ ↦ krasnerCompletionLocalNode_isEmpty_bandEquiv_hyperfield ℚ H⟩⟩

end Papers.arxiv_2609_00820

end
