module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, Byung-Hak Hwang, Hyojae Lim,
   Jihoon Hyun, Ilkyoo Choi, Yeachan Park, Jineon Baek, Hyukpyo Hong, Keewoo Lee, Jaeseong Heo,
   Hyungryul Baik, Chul-hee Lee, Kyu-Hwan Lee, "Lean-GAP: A Dataset of Formalized Graduate
   Algebra Problems", arXiv:2606.02588, https://arxiv.org/abs/2606.02588. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Quotient Powers of the Maximal Ideal in a Discrete Valuation Ring

Formal proof of Dummit–Foote Exercise 16.2.2 (`DF_16_2_2'`) from Appendix A.4 of Lee et al.,
*"Lean-GAP: A Dataset of Formalized Graduate Algebra Problems"* (`arXiv:2606.02588`).

## Main results

- `dvr_ideal_pow_quot_finrank_canonical`: For any discrete valuation ring `R` with maximal ideal
  `M` and residue field `F = R ⧸ M`, and any `n : ℕ`, the quotient `V = M^n / M^{n+1}` carries a
  canonical `F`-vector space structure compatible with `R`-scalar multiplication
  (`IsScalarTower R F V`) of dimension `1`.
- `df_16_2_2`: Exact statement of `DF_16_2_2'` (Appendix A.4, `main.tex:1276-1282`).
- `df_16_2_2_nonvacuity_witness`: Concrete non-degenerate instantiation on the localization
  `ℤ_(2)` at `n = 3`.
-/

namespace Papers.arxiv_2606_02588

public section

/-- Canonical version of Dummit–Foote Exercise 16.2.2 (Appendix A.4, `main.tex:1254`): for any
discrete valuation ring `R` with maximal ideal `M` and residue field `F = R ⧸ M`, and any `n : ℕ`,
`V = M^n / M^{n+1}` admits an `F`-vector space structure compatible with `R`-scalar multiplication
(`IsScalarTower R F V`) and satisfying `Module.finrank F V = 1`. -/
theorem dvr_ideal_pow_quot_finrank_canonical
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (n : ℕ) :
    let M := IsLocalRing.maximalIdeal R
    let F := IsLocalRing.ResidueField R
    let V := (M ^ n : Ideal R) ⧸ (Submodule.comap (M ^ n).subtype (M ^ (n + 1)))
    ∃ inst : Module F V, @IsScalarTower R F V _ inst.toSMul _ ∧
      @Module.finrank F V _ _ inst = 1 := by
  intro M F V
  let action : R →+* AddMonoid.End V := Module.toAddMonoidEnd R V
  have hann : ∀ r : R, r ∈ M → action r = 0 := by
    intro r hr
    ext v
    refine Submodule.Quotient.induction_on _ v fun x ↦ ?_
    change Submodule.Quotient.mk (r • x) = (0 : V)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change r * x.1 ∈ M ^ (n + 1)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hr x.2
  let liftToQuot : (R ⧸ M) →+* AddMonoid.End V := Ideal.Quotient.lift M action hann
  let resEquiv : F ≃+* (R ⧸ M) := RingEquiv.refl (R ⧸ M)
  let liftAction : F →+* AddMonoid.End V := liftToQuot.comp resEquiv.toRingHom
  have hlift_res (r : R) : liftAction (IsLocalRing.residue R r) = action r := by
    change liftToQuot (Ideal.Quotient.mk M r) = action r
    exact Ideal.Quotient.lift_mk M action hann
  let instF : Module F V := Module.compHom V liftAction
  let _ : Module F V := instF
  have hsmul_res (r : R) (v : V) : IsLocalRing.residue R r • v = r • v := by
    change liftAction (IsLocalRing.residue R r) v = action r v
    rw [hlift_res]
  have htower : IsScalarTower R F V := by
    refine IsScalarTower.mk ?_
    intro r c v
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective c
    have hmul_smul : r • IsLocalRing.residue R s = IsLocalRing.residue R (r * s) := by
      rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, map_mul]
    rw [hmul_smul, hsmul_res, hsmul_res, mul_smul]
  refine ⟨instF, htower, ?_⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hM : M = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hMn : M ^ n = Ideal.span {ϖ ^ n} := by
    rw [hM, Ideal.span_singleton_pow]
  have hMn1 : M ^ (n + 1) = Ideal.span {ϖ ^ (n + 1)} := by
    rw [hM, Ideal.span_singleton_pow]
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  have hϖn_mem : ϖ ^ n ∈ M ^ n := by
    rw [hMn]
    exact Ideal.subset_span rfl
  let φ : R →ₗ[R] V :=
    { toFun := fun r ↦ Submodule.Quotient.mk ⟨r * ϖ ^ n, Ideal.mul_mem_left (M ^ n) r hϖn_mem⟩
      map_add' := fun r s ↦ by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1
        ext
        simp [add_mul]
      map_smul' := fun r s ↦ by
        change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        ext
        simp [mul_assoc] }
  have hsurj : Function.Surjective φ := by
    intro v
    refine Submodule.Quotient.induction_on _ v fun x ↦ ?_
    have hx : x.1 ∈ Ideal.span {ϖ ^ n} := hMn ▸ x.2
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk x
    congr 1
    ext
    simp [hr, mul_comm]
  have hker : LinearMap.ker φ = M := by
    ext r
    change Submodule.Quotient.mk (p := Submodule.comap (M ^ n).subtype (M ^ (n + 1)))
      ⟨r * ϖ ^ n, Ideal.mul_mem_left (M ^ n) r hϖn_mem⟩ = 0 ↔ r ∈ M
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change r * ϖ ^ n ∈ M ^ (n + 1) ↔ r ∈ M
    rw [hMn1, hM, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨s, hs⟩
      have hmul : ϖ ^ n * (ϖ * s) = ϖ ^ n * r := by
        calc
          ϖ ^ n * (ϖ * s) = ϖ ^ (n + 1) * s := by rw [pow_succ]; ring
          _ = r * ϖ ^ n := hs.symm
          _ = ϖ ^ n * r := mul_comm _ _
      exact ⟨s, (mul_left_cancel₀ (pow_ne_zero n hϖ_ne) hmul).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s, by rw [pow_succ]; ring⟩
  let eR : (R ⧸ M) ≃ₗ[R] V :=
    (Submodule.quotEquivOfEq M (LinearMap.ker φ) hker.symm).trans
      (φ.quotKerEquivOfSurjective hsurj)
  let eF : F ≃ₗ[F] V :=
    { toFun := fun c ↦ eR (resEquiv c)
      invFun := fun v ↦ resEquiv.symm (eR.symm v)
      left_inv := fun c ↦ by
        dsimp only
        rw [eR.symm_apply_apply, resEquiv.symm_apply_apply]
      right_inv := fun v ↦ by
        dsimp only
        rw [resEquiv.apply_symm_apply, eR.apply_symm_apply]
      map_add' := fun c₁ c₂ ↦ by
        rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        have h1 : resEquiv (IsLocalRing.residue R r * x) = r • resEquiv x := by
          change Ideal.Quotient.mk M r * resEquiv x = r • resEquiv x
          rw [Algebra.smul_def]
          rfl
        change eR (resEquiv (IsLocalRing.residue R r * x)) =
          IsLocalRing.residue R r • eR (resEquiv x)
        rw [h1, hsmul_res, eR.map_smul] }
  rw [← eF.finrank_eq, Module.finrank_self]

/-- Dummit–Foote Exercise 16.2.2 (`DF_16_2_2'`, Appendix A.4, `main.tex:1276-1282`): for any
discrete valuation ring `R` with maximal ideal `M` and residue field `F = R ⧸ M`, and any `n : ℕ`,
`V = M^n / M^{n+1}` is a 1-dimensional vector space over `F`. -/
theorem df_16_2_2
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (n : ℕ) :
    let M := IsLocalRing.maximalIdeal R
    let F := IsLocalRing.ResidueField R
    let V := (M ^ n : Ideal R) ⧸ (Submodule.comap (M ^ n).subtype (M ^ (n + 1)))
    ∃ _ : Module F V, Module.finrank F V = 1 := by
  rcases dvr_ideal_pow_quot_finrank_canonical R n with ⟨instF, _, hdim⟩
  exact ⟨instF, hdim⟩

/-- The principal ideal `(2) ⊂ ℤ` is prime. -/
theorem ideal_span_two_isPrime : (Ideal.span {(2 : ℤ)}).IsPrime := by
  have h2 : Prime (2 : ℤ) := by
    refine ⟨by decide, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases Int.isUnit_iff.mp hu with h | h <;> omega
    · have h2n : (2 : ℕ) ∣ a.natAbs * b.natAbs := by
        have h := Int.natAbs_dvd_natAbs.mpr hab
        simpa [Int.natAbs_mul] using h
      rcases Nat.prime_two.dvd_mul.mp h2n with ha | hb
      · exact Or.inl (Int.natCast_dvd.mpr ha)
      · exact Or.inr (Int.natCast_dvd.mpr hb)
  exact (Ideal.span_singleton_prime h2.ne_zero).mpr h2

/-- Concrete non-degenerate witness instantiating `df_16_2_2` on the discrete valuation ring
`ℤ_(2)` (the localization of `ℤ` at `(2)`) at `n = 3`. -/
theorem df_16_2_2_nonvacuity_witness :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime := ideal_span_two_isPrime
    let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let M := IsLocalRing.maximalIdeal R
    let F := IsLocalRing.ResidueField R
    let V := (M ^ 3 : Ideal R) ⧸ (Submodule.comap (M ^ 3).subtype (M ^ 4))
    ∃ _ : Module F V, Module.finrank F V = 1 := by
  let _ : (Ideal.span {(2 : ℤ)}).IsPrime := ideal_span_two_isPrime
  have hPne : Ideal.span {(2 : ℤ)} ≠ ⊥ := by
    intro hbot
    have h2mem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.subset_span rfl
    simp at h2mem
  have : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hPne
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
  exact df_16_2_2 (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 3

end

end Papers.arxiv_2606_02588
