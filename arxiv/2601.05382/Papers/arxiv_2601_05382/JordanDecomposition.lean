module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Functoriality
public import Papers.arxiv_2601_05382.InfinitesimalAuto

import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Formal Jordan–Chevalley Decomposition of Vector Fields

Formalizes the canonical additive Jordan–Chevalley decomposition `X = X_dia + X_nil` of formal
vector fields preserving the maximal ideal `varsIdeal (Fin d) ℂ`, together with commutation
`[X_dia, X_nil] = 0`, chart invariance under origin-preserving formal automorphisms, and
uniqueness of any diagonalizable-plus-nilpotent decomposition from Section 5.1
of Jacky Cresson and Jordy Palafox, "Variance of vector fields -- Definition and properties"
(`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.PreservesVarsIdeal`, `Papers.arxiv_2601_05382.IsOriginAlgEquiv`:
  maximal-ideal preservation for formal derivations and `ℂ`-algebra automorphisms.
- `Papers.arxiv_2601_05382.JetRing`, `Papers.arxiv_2601_05382.jetMk`,
  `Papers.arxiv_2601_05382.finiteDimensional_jetRing`, `Papers.arxiv_2601_05382.jetCoeff`,
  `Papers.arxiv_2601_05382.jetProj`, `Papers.arxiv_2601_05382.jetDeriv`,
  `Papers.arxiv_2601_05382.jetAlgEquiv`:
  finite-dimensional jet rings `ℂ[[x₁, ..., x_d]] / 𝔪^k` and induced actions.
- `Papers.arxiv_2601_05382.diaPart`, `Papers.arxiv_2601_05382.nilPart`,
  `Papers.arxiv_2601_05382.diaPart_add_nilPart`, `Papers.arxiv_2601_05382.lie_diaPart_nilPart`,
  `Papers.arxiv_2601_05382.diaPart_conjDeriv`, `Papers.arxiv_2601_05382.nilPart_conjDeriv`,
  `Papers.arxiv_2601_05382.eq_diaPart_and_nilPart_of_conj_linearVF`:
  canonical formal Jordan–Chevalley decomposition, commutation, chart invariance, and uniqueness.

## Source correspondence

- `main.tex` (`\label{varnilpo}`, Section 5.1, lines 615–628).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_05382

open MvPowerSeries

/-! ### 1. Maximal-ideal preservation predicates -/

section IdealPreservation

variable {d : ℕ}

private lemma finsupp_degree_eq_zero_iff {e : Fin d →₀ ℕ} : e.degree = 0 ↔ e = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ Finsupp.notMem_support_iff.mp fun hm ↦ ?_,
    by rintro rfl; simp⟩
  exact (Finsupp.mem_support_iff.mp hm)
    (Finset.sum_eq_zero_iff.mp (h : ∑ j ∈ e.support, e j = 0) i hm)

/-- Membership in `varsIdeal (Fin d) ℂ ^ k` is equivalent to vanishing below total degree `k`. -/
theorem mem_varsIdeal_pow_iff (f : FormalSeries d) (k : ℕ) :
    f ∈ varsIdeal (Fin d) ℂ ^ k ↔ ∀ e : Fin d →₀ ℕ, e.degree < k → coeff e f = 0 := by
  refine ⟨fun hf ↦ coeff_eq_zero_of_mem_varsIdeal_pow hf, fun hf ↦ ?_⟩
  have htrunc : f.truncTotal k = 0 := by
    ext e
    rw [coeff_truncTotal_eq_ite]
    split_ifs with he
    · exact hf e he
    · rfl
  have hmem := sub_truncTotal_mem_varsIdeal_pow f k
  rwa [htrunc, MvPolynomial.coe_zero, sub_zero] at hmem

/-- Membership in `varsIdeal (Fin d) ℂ` is equivalent to vanishing of the constant coefficient. -/
theorem mem_varsIdeal_iff (f : FormalSeries d) :
    f ∈ varsIdeal (Fin d) ℂ ↔ constantCoeff f = 0 := by
  rw [← pow_one (varsIdeal (Fin d) ℂ), mem_varsIdeal_pow_iff]
  refine ⟨fun h ↦ by simpa [coeff_zero_eq_constantCoeff] using h 0 (by simp), fun h e he ↦ ?_⟩
  have he0 : e = 0 := finsupp_degree_eq_zero_iff.mp (by omega)
  subst he0; simpa [coeff_zero_eq_constantCoeff] using h

/-- A formal vector field `D` preserves `varsIdeal (Fin d) ℂ` iff every `D (X j)` has zero
constant term. -/
def PreservesVarsIdeal (D : FormalVF d) : Prop :=
  ∀ j : Fin d, constantCoeff (D (X j)) = 0

/-- Logical unfolding of `PreservesVarsIdeal`. -/
@[simp] theorem preservesVarsIdeal_iff {D : FormalVF d} :
    PreservesVarsIdeal D ↔ ∀ j : Fin d, constantCoeff (D (X j)) = 0 := Iff.rfl

/-- If `D` preserves `varsIdeal` and `f` vanishes below degree `k`, so does `D f`. -/
theorem PreservesVarsIdeal.coeff_eq_zero_of_lt {D : FormalVF d} (hD : PreservesVarsIdeal D)
    {k : ℕ} {f : FormalSeries d} (hf : ∀ m : Fin d →₀ ℕ, m.degree < k → coeff m f = 0)
    {e : Fin d →₀ ℕ} (he : e.degree < k) : coeff e (D f) = 0 := by
  classical
  rw [coeff_derivation_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  by_cases hu2 : uv.2 = 0
  · rw [hu2, coeff_zero_eq_constantCoeff, hD j, mul_zero]
  · have hpos : 0 < uv.2.degree :=
      Nat.pos_of_ne_zero fun h ↦ hu2 (finsupp_degree_eq_zero_iff.mp h)
    have hdeg_e : uv.1.degree + uv.2.degree = e.degree := by rw [← map_add, huv]
    have hlt : (uv.1 + Finsupp.single j 1 : Fin d →₀ ℕ).degree < k := by
      rw [map_add, Finsupp.degree_single]; omega
    rw [coeff_pderiv, hf _ hlt, zero_mul, zero_mul]

/-- Any `varsIdeal`-preserving formal vector field preserves every power `varsIdeal ^ k`. -/
theorem PreservesVarsIdeal.map_mem_varsIdeal_pow {D : FormalVF d} (hD : PreservesVarsIdeal D)
    (k : ℕ) {f : FormalSeries d} (hf : f ∈ varsIdeal (Fin d) ℂ ^ k) :
    D f ∈ varsIdeal (Fin d) ℂ ^ k :=
  (mem_varsIdeal_pow_iff _ k).mpr fun _ he ↦
    hD.coeff_eq_zero_of_lt ((mem_varsIdeal_pow_iff f k).mp hf) he

/-- Any `varsIdeal`-preserving formal vector field maps `varsIdeal` into itself. -/
theorem PreservesVarsIdeal.map_mem_varsIdeal {D : FormalVF d} (hD : PreservesVarsIdeal D)
    {f : FormalSeries d} (hf : f ∈ varsIdeal (Fin d) ℂ) : D f ∈ varsIdeal (Fin d) ℂ := by
  simpa using hD.map_mem_varsIdeal_pow 1 (by simpa using hf)

/-- `PreservesVarsIdeal D` is equivalent to mapping `varsIdeal (Fin d) ℂ` into itself. -/
theorem preservesVarsIdeal_iff_maps_varsIdeal {D : FormalVF d} :
    PreservesVarsIdeal D ↔ ∀ f ∈ varsIdeal (Fin d) ℂ, D f ∈ varsIdeal (Fin d) ℂ :=
  ⟨fun h _ hf ↦ h.map_mem_varsIdeal hf,
    fun h j ↦ (mem_varsIdeal_iff _).mp (h (X j) (X_mem_varsIdeal j))⟩

theorem preservesVarsIdeal_zero : PreservesVarsIdeal (0 : FormalVF d) := fun _ ↦ by simp
theorem preservesVarsIdeal_linearVF (lam : Fin d → ℂ) : PreservesVarsIdeal (linearVF lam) :=
  fun _ ↦ by simp

theorem RaisesDeg.preservesVarsIdeal {B : FormalVF d} (hB : RaisesDeg B) :
    PreservesVarsIdeal B := fun j ↦ by
  rw [← coeff_zero_eq_constantCoeff]
  exact raisesDeg_iff.mp hB 0 (X j) (fun _ hm ↦ absurd hm (Nat.not_lt_zero _)) 0 (by simp)

theorem PreservesVarsIdeal.add {D₁ D₂ : FormalVF d} (h₁ : PreservesVarsIdeal D₁)
    (h₂ : PreservesVarsIdeal D₂) : PreservesVarsIdeal (D₁ + D₂) := fun j ↦ by simp [h₁ j, h₂ j]
theorem PreservesVarsIdeal.neg {D : FormalVF d} (h : PreservesVarsIdeal D) :
    PreservesVarsIdeal (-D) := fun j ↦ by simp [h j]
theorem PreservesVarsIdeal.sub {D₁ D₂ : FormalVF d} (h₁ : PreservesVarsIdeal D₁)
    (h₂ : PreservesVarsIdeal D₂) : PreservesVarsIdeal (D₁ - D₂) := fun j ↦ by simp [h₁ j, h₂ j]
theorem PreservesVarsIdeal.smul (c : ℂ) {D : FormalVF d} (h : PreservesVarsIdeal D) :
    PreservesVarsIdeal (c • D) := fun j ↦ by simp [h j]

theorem PreservesVarsIdeal.lie {D₁ D₂ : FormalVF d} (h₁ : PreservesVarsIdeal D₁)
    (h₂ : PreservesVarsIdeal D₂) : PreservesVarsIdeal ⁅D₁, D₂⁆ := fun j ↦ by
  rw [Derivation.commutator_apply, map_sub,
    (mem_varsIdeal_iff _).mp (h₁.map_mem_varsIdeal (h₂.map_mem_varsIdeal (X_mem_varsIdeal j))),
    (mem_varsIdeal_iff _).mp (h₂.map_mem_varsIdeal (h₁.map_mem_varsIdeal (X_mem_varsIdeal j))),
    sub_zero]

theorem PreparedVF.preservesVarsIdeal_totalOp (X : PreparedVF d) :
    PreservesVarsIdeal X.totalOp := by
  rw [PreparedVF.totalOp_def]
  exact (preservesVarsIdeal_linearVF X.eig).add X.raisesDeg_nonlinOp.preservesVarsIdeal

/-- An automorphism `Φ` of `FormalSeries d` is origin-preserving iff both `Φ` and `Φ.symm` send
every coordinate `X j` into `varsIdeal (Fin d) ℂ`. -/
def IsOriginAlgEquiv (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d) : Prop :=
  ∀ j : Fin d, constantCoeff (Φ (X j)) = 0 ∧ constantCoeff (Φ.symm (X j)) = 0

/-- Logical unfolding of `IsOriginAlgEquiv`. -/
@[simp] theorem isOriginAlgEquiv_iff {Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d} :
    IsOriginAlgEquiv Φ ↔
      ∀ j : Fin d, constantCoeff (Φ (X j)) = 0 ∧ constantCoeff (Φ.symm (X j)) = 0 := Iff.rfl

private lemma algHom_map_varsIdeal_pow {φ : FormalSeries d →ₐ[ℂ] FormalSeries d}
    (hφ : ∀ j : Fin d, constantCoeff (φ (X j)) = 0) (k : ℕ) {f : FormalSeries d}
    (hf : f ∈ varsIdeal (Fin d) ℂ ^ k) : φ f ∈ varsIdeal (Fin d) ℂ ^ k := by
  have hmap : Ideal.map φ.toRingHom (varsIdeal (Fin d) ℂ) ≤ varsIdeal (Fin d) ℂ := by
    rw [varsIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact (mem_varsIdeal_iff _).mpr (hφ j)
  have hpow : ∀ n, Ideal.map φ.toRingHom (varsIdeal (Fin d) ℂ) ^ n ≤ varsIdeal (Fin d) ℂ ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hmap
  have hmem := Ideal.mem_map_of_mem φ.toRingHom hf
  rw [Ideal.map_pow] at hmem; exact hpow k hmem

/-- An origin-preserving automorphism maps `varsIdeal ^ k` into `varsIdeal ^ k`. -/
theorem IsOriginAlgEquiv.map_mem_varsIdeal_pow {Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d}
    (hΦ : IsOriginAlgEquiv Φ) (k : ℕ) {f : FormalSeries d} (hf : f ∈ varsIdeal (Fin d) ℂ ^ k) :
    Φ f ∈ varsIdeal (Fin d) ℂ ^ k :=
  algHom_map_varsIdeal_pow (φ := Φ.toAlgHom) (fun j ↦ (hΦ j).1) k hf

/-- The inverse of an origin-preserving automorphism maps `varsIdeal ^ k` into `varsIdeal ^ k`. -/
theorem IsOriginAlgEquiv.symm_map_mem_varsIdeal_pow {Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d}
    (hΦ : IsOriginAlgEquiv Φ) (k : ℕ) {f : FormalSeries d} (hf : f ∈ varsIdeal (Fin d) ℂ ^ k) :
    Φ.symm f ∈ varsIdeal (Fin d) ℂ ^ k :=
  algHom_map_varsIdeal_pow (φ := Φ.symm.toAlgHom) (fun j ↦ (hΦ j).2) k hf

theorem IsOriginAlgEquiv.map_mem_varsIdeal {Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d}
    (hΦ : IsOriginAlgEquiv Φ) {f : FormalSeries d} (hf : f ∈ varsIdeal (Fin d) ℂ) :
    Φ f ∈ varsIdeal (Fin d) ℂ := by simpa using hΦ.map_mem_varsIdeal_pow 1 (by simpa using hf)

theorem IsOriginAlgEquiv.symm_map_mem_varsIdeal {Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d}
    (hΦ : IsOriginAlgEquiv Φ) {f : FormalSeries d} (hf : f ∈ varsIdeal (Fin d) ℂ) :
    Φ.symm f ∈ varsIdeal (Fin d) ℂ := by
  simpa using hΦ.symm_map_mem_varsIdeal_pow 1 (by simpa using hf)

theorem isOriginAlgEquiv_refl :
    IsOriginAlgEquiv (AlgEquiv.refl : FormalSeries d ≃ₐ[ℂ] FormalSeries d) := fun _ ↦ by simp
theorem IsOriginAlgEquiv.symm {Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d}
    (hΦ : IsOriginAlgEquiv Φ) : IsOriginAlgEquiv Φ.symm := fun j ↦ ⟨(hΦ j).2, (hΦ j).1⟩

theorem IsOriginAlgEquiv.trans {Φ Ψ : FormalSeries d ≃ₐ[ℂ] FormalSeries d}
    (hΦ : IsOriginAlgEquiv Φ) (hΨ : IsOriginAlgEquiv Ψ) : IsOriginAlgEquiv (Φ.trans Ψ) := fun j ↦
  ⟨(mem_varsIdeal_iff _).mp (hΨ.map_mem_varsIdeal (hΦ.map_mem_varsIdeal (X_mem_varsIdeal j))),
    (mem_varsIdeal_iff _).mp
      (hΦ.symm_map_mem_varsIdeal (hΨ.symm_map_mem_varsIdeal (X_mem_varsIdeal j)))⟩

theorem isOriginAlgEquiv_expDeriv (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) :
    IsOriginAlgEquiv (expDeriv t B hB) := by
  have hconst : ∀ s : ℂ, ∀ j : Fin d, constantCoeff (expDeriv s B hB (X j)) = 0 := fun s j ↦ by
    rw [← coeff_zero_eq_constantCoeff, coeff_expDeriv]; simp
  exact fun j ↦ ⟨hconst t j, by rw [expDeriv_symm]; exact hconst (-t) j⟩

/-- Conjugating a `varsIdeal`-preserving derivation by an origin-preserving automorphism preserves
`varsIdeal`. -/
theorem PreservesVarsIdeal.conjDeriv {Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d} {D : FormalVF d}
    (hD : PreservesVarsIdeal D) (hΦ : IsOriginAlgEquiv Φ) :
    PreservesVarsIdeal (conjDeriv Φ D) := fun j ↦ by
  rw [conjDeriv_apply, ← mem_varsIdeal_iff]
  exact hΦ.map_mem_varsIdeal (hD.map_mem_varsIdeal (hΦ.symm_map_mem_varsIdeal (X_mem_varsIdeal j)))

private lemma infConj_eq_conjDeriv (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (D : FormalVF d) :
    infConj t B hB D = conjDeriv (expDeriv (-t) B hB) D := Derivation.ext fun _ ↦ by simp

theorem PreservesVarsIdeal.infConj {D B : FormalVF d} (hD : PreservesVarsIdeal D) (t : ℂ)
    (hB : RaisesDeg B) : PreservesVarsIdeal (infConj t B hB D) := by
  rw [infConj_eq_conjDeriv]; exact hD.conjDeriv (isOriginAlgEquiv_expDeriv (-t) B hB)

end IdealPreservation

/-! ### 2. Finite-dimensional jet rings `JetRing d k` -/

section JetRings

variable {d : ℕ}

/-- The `k`-th truncated jet algebra `ℂ[[x₁, ..., x_d]] / 𝔪^k`. -/
abbrev JetRing (d k : ℕ) : Type := FormalSeries d ⧸ (varsIdeal (Fin d) ℂ ^ k)

/-- The canonical quotient `ℂ`-algebra surjection `ℂ[[x₁, ..., x_d]] →ₐ[ℂ] JetRing d k`. -/
noncomputable def jetMk (d k : ℕ) : FormalSeries d →ₐ[ℂ] JetRing d k :=
  Ideal.Quotient.mkₐ ℂ (varsIdeal (Fin d) ℂ ^ k)

/-- Defining formula for `jetMk`. -/
theorem jetMk_def (d k : ℕ) :
    jetMk d k = Ideal.Quotient.mkₐ ℂ (varsIdeal (Fin d) ℂ ^ k) := by rfl

/-- Vanishing in `JetRing d k` is equivalent to vanishing of all coefficients of degree `< k`. -/
theorem jetMk_eq_zero_iff (k : ℕ) (f : FormalSeries d) :
    jetMk d k f = 0 ↔ ∀ e : Fin d →₀ ℕ, e.degree < k → coeff e f = 0 := by
  rw [jetMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_varsIdeal_pow_iff]

/-- Equality in `JetRing d k` is equivalent to equality of all coefficients of degree `< k`. -/
theorem jetMk_eq_iff (k : ℕ) (f g : FormalSeries d) :
    jetMk d k f = jetMk d k g ↔ ∀ e : Fin d →₀ ℕ, e.degree < k → coeff e f = coeff e g := by
  rw [← sub_eq_zero, ← map_sub, jetMk_eq_zero_iff]; simp [sub_eq_zero]

private noncomputable def degLtFinset (d k : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Finset.univ : Finset (Fin d → Fin k)).image
    (fun g ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (g i : ℕ)))).filter fun e ↦ e.degree < k

private lemma mem_degLtFinset_iff {k : ℕ} {e : Fin d →₀ ℕ} :
    e ∈ degLtFinset d k ↔ e.degree < k := by
  rw [degLtFinset, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun he ↦ ⟨?_, he⟩⟩
  have hi : ∀ i : Fin d, e i < k := fun i ↦ by
    have hle : e i ≤ e.degree := by
      by_cases h0 : e i = 0
      · omega
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
    omega
  exact ⟨fun i ↦ ⟨e i, hi i⟩, Finset.mem_univ _, by ext i; simp⟩

private lemma jetMk_eq_truncTotal (k : ℕ) (f : FormalSeries d) :
    jetMk d k f = jetMk d k (f.truncTotal k : FormalSeries d) := by
  rw [← sub_eq_zero, ← map_sub, jetMk_def, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact sub_truncTotal_mem_varsIdeal_pow f k

private lemma span_jetMk_monomial_eq_top (d k : ℕ) :
    Submodule.span ℂ ((fun e ↦ jetMk d k (monomial e 1)) ''
        (degLtFinset d k : Set (Fin d →₀ ℕ))) = ⊤ := by
  classical
  rw [eq_top_iff]; intro q _
  refine Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ ?_
  have hsum : (f.truncTotal k : FormalSeries d) =
      ∑ e ∈ degLtFinset d k, coeff e f • monomial e (1 : ℂ) := by
    ext m
    rw [MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite, map_sum]
    simp_rw [coeff_smul, coeff_monomial, mul_ite, mul_one, mul_zero]
    split_ifs with hm
    · rw [Finset.sum_eq_single m]
      · simp
      · intro e _ hem; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hem
      · intro hnot; exact absurd (mem_degLtFinset_iff.mpr hm) hnot
    · refine (Finset.sum_eq_zero fun e he ↦ ?_).symm
      split_ifs with hme
      · subst hme; exact absurd (mem_degLtFinset_iff.mp he) hm
      · rfl
  change jetMk d k f ∈ _
  rw [jetMk_eq_truncTotal k f, hsum, map_sum]
  refine Submodule.sum_mem _ fun e he ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, Finset.mem_coe.mpr he, rfl⟩)

/-- Every jet ring `JetRing d k = ℂ[[x₁, ..., x_d]] / 𝔪^k` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_jetRing (d k : ℕ) : FiniteDimensional ℂ (JetRing d k) := by
  refine Module.Finite.of_fg_top ?_
  rw [← span_jetMk_monomial_eq_top d k]; exact Submodule.fg_span ((Finset.finite_toSet _).image _)

scoped instance instFiniteDimensionalJetRing (d k : ℕ) : FiniteDimensional ℂ (JetRing d k) :=
  finiteDimensional_jetRing d k

/-- Linear coefficient extraction `jetCoeff k e he : JetRing d k →ₗ[ℂ] ℂ` for `e.degree < k`. -/
noncomputable def jetCoeff (k : ℕ) (e : Fin d →₀ ℕ) (he : e.degree < k) : JetRing d k →ₗ[ℂ] ℂ where
  toFun q := Quotient.liftOn' q (fun f ↦ coeff e f) fun f g h ↦
    (jetMk_eq_iff k f g).mp (Quotient.sound' h) e he
  map_add' q₁ q₂ := Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q₁ fun f₁ ↦
    Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q₂ fun f₂ ↦ map_add (coeff e) f₁ f₂
  map_smul' c q := Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦
    map_smul (coeff e) c f

@[simp] theorem jetCoeff_jetMk (k : ℕ) (e : Fin d →₀ ℕ) (he : e.degree < k) (f : FormalSeries d) :
    jetCoeff k e he (jetMk d k f) = coeff e f := by rfl

/-- Extensionality in `JetRing d k` via all coefficient functionals of degree `< k`. -/
theorem jetRing_ext {k : ℕ} {q₁ q₂ : JetRing d k}
    (h : ∀ e : Fin d →₀ ℕ, ∀ he : e.degree < k, jetCoeff k e he q₁ = jetCoeff k e he q₂) :
    q₁ = q₂ := by
  revert h
  refine Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q₁ fun f₁ ↦
    Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q₂ fun f₂ h ↦
      (jetMk_eq_iff k f₁ f₂).mpr fun e he ↦ h e he

/-- Canonical transition `ℂ`-algebra homomorphism `JetRing d l →ₐ[ℂ] JetRing d k` for `k ≤ l`. -/
noncomputable def jetProj {k l : ℕ} (hkl : k ≤ l) : JetRing d l →ₐ[ℂ] JetRing d k :=
  Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_pow_right hkl)

@[simp] theorem jetProj_jetMk {k l : ℕ} (hkl : k ≤ l) (f : FormalSeries d) :
    jetProj hkl (jetMk d l f) = jetMk d k f := by rfl

@[simp] theorem jetCoeff_jetProj {k l : ℕ} (hkl : k ≤ l) (e : Fin d →₀ ℕ) (he : e.degree < k)
    (q : JetRing d l) :
    jetCoeff k e he (jetProj hkl q) = jetCoeff l e (lt_of_lt_of_le he hkl) q :=
  Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ l) q fun _ ↦ rfl

end JetRings

/-! ### 3. Induced derivations and automorphisms on `JetRing d k` -/

section JetActions

variable {d : ℕ}

/-- The `ℂ`-derivation induced on `JetRing d k` by a `varsIdeal`-preserving formal vector field. -/
noncomputable def jetDeriv (k : ℕ) (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    Derivation ℂ (JetRing d k) (JetRing d k) where
  toLinearMap :=
    { toFun := fun q ↦ Quotient.liftOn' q (fun f ↦ jetMk d k (D f)) fun f g h ↦ by
        have hfg : f - g ∈ varsIdeal (Fin d) ℂ ^ k := by
          have heq : jetMk d k f = jetMk d k g := Quotient.sound' h
          rwa [← sub_eq_zero, ← map_sub, jetMk_def, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem] at heq
        rw [← sub_eq_zero, ← map_sub, jetMk_def, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem, ← map_sub]
        exact hD.map_mem_varsIdeal_pow k hfg
      map_add' := fun q₁ q₂ ↦
        Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q₁ fun f₁ ↦
          Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q₂ fun f₂ ↦ by
            change jetMk d k (D (f₁ + f₂)) = jetMk d k (D f₁) + jetMk d k (D f₂)
            rw [map_add, map_add]
      map_smul' := fun c q ↦
        Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ by
          change jetMk d k (D (c • f)) = c • jetMk d k (D f); rw [D.map_smul, map_smul] }
  map_one_eq_zero' := by change jetMk d k (D 1) = 0; rw [Derivation.map_one_eq_zero, map_zero]
  leibniz' q₁ q₂ :=
    Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q₁ fun f₁ ↦
      Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q₂ fun f₂ ↦ by
        change jetMk d k (D (f₁ * f₂)) =
          jetMk d k f₁ • jetMk d k (D f₂) + jetMk d k f₂ • jetMk d k (D f₁)
        rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, smul_eq_mul,
          smul_eq_mul]

@[simp] theorem jetDeriv_jetMk (k : ℕ) (D : FormalVF d) (hD : PreservesVarsIdeal D)
    (f : FormalSeries d) : jetDeriv k D hD (jetMk d k f) = jetMk d k (D f) := by rfl

/-- Two derivations on `JetRing d k` agree if they agree on every coordinate image `jetMk (X j)`. -/
theorem jetDeriv_ext {k : ℕ} {δ₁ δ₂ : Derivation ℂ (JetRing d k) (JetRing d k)}
    (h : ∀ j : Fin d, δ₁ (jetMk d k (X j)) = δ₂ (jetMk d k (X j))) : δ₁ = δ₂ := by
  ext q
  refine Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ ?_
  change δ₁ (jetMk d k f) = δ₂ (jetMk d k f); rw [jetMk_eq_truncTotal k f]
  refine MvPolynomial.induction_on
    (motive := fun P ↦ δ₁ (jetMk d k (P : FormalSeries d)) = δ₂ (jetMk d k (P : FormalSeries d)))
    (f.truncTotal k) ?_ ?_ ?_
  · intro c
    have hc : jetMk d k ((MvPolynomial.C c : MvPolynomial (Fin d) ℂ) : FormalSeries d) =
        algebraMap ℂ (JetRing d k) c := by rw [MvPolynomial.coe_C]; exact AlgHom.commutes _ c
    rw [hc, Derivation.map_algebraMap, Derivation.map_algebraMap]
  · intro p q hp hq; rw [MvPolynomial.coe_add, map_add, map_add, map_add, hp, hq]
  · intro p j hp
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, Derivation.leibniz, Derivation.leibniz,
      hp, h j]

/-- `jetDeriv` intertwines with the transition projection `jetProj`. -/
theorem jetDeriv_comm_jetProj {k l : ℕ} (hkl : k ≤ l) (D : FormalVF d)
    (hD : PreservesVarsIdeal D) :
    (jetProj hkl).toLinearMap ∘ₗ (jetDeriv l D hD).toLinearMap =
      (jetDeriv k D hD).toLinearMap ∘ₗ (jetProj hkl).toLinearMap :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ l) q fun _ ↦ rfl

theorem jetDeriv_add (k : ℕ) {D₁ D₂ : FormalVF d} (h₁ : PreservesVarsIdeal D₁)
    (h₂ : PreservesVarsIdeal D₂) :
    jetDeriv k (D₁ + D₂) (h₁.add h₂) = jetDeriv k D₁ h₁ + jetDeriv k D₂ h₂ :=
  Derivation.ext fun q ↦ Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ by
    change jetMk d k ((D₁ + D₂) f) = jetMk d k (D₁ f) + jetMk d k (D₂ f); rw [add_apply, map_add]

theorem jetDeriv_zero (k : ℕ) : jetDeriv k (0 : FormalVF d) preservesVarsIdeal_zero = 0 :=
  Derivation.ext fun q ↦ Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ by
    change jetMk d k ((0 : FormalVF d) f) = 0; simp

theorem jetDeriv_lie (k : ℕ) {D₁ D₂ : FormalVF d} (h₁ : PreservesVarsIdeal D₁)
    (h₂ : PreservesVarsIdeal D₂) :
    jetDeriv k ⁅D₁, D₂⁆ (h₁.lie h₂) = ⁅jetDeriv k D₁ h₁, jetDeriv k D₂ h₂⁆ :=
  Derivation.ext fun q ↦ Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ by
    change jetMk d k (⁅D₁, D₂⁆ f) =
      jetDeriv k D₁ h₁ (jetMk d k (D₂ f)) - jetDeriv k D₂ h₂ (jetMk d k (D₁ f))
    rw [Derivation.commutator_apply, map_sub, jetDeriv_jetMk, jetDeriv_jetMk]

/-- The `ℂ`-algebra automorphism of `JetRing d k` induced by an origin-preserving automorphism. -/
noncomputable def jetAlgEquiv (k : ℕ) (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d)
    (hΦ : IsOriginAlgEquiv Φ) : JetRing d k ≃ₐ[ℂ] JetRing d k :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (varsIdeal (Fin d) ℂ ^ k) ((jetMk d k).comp Φ.toAlgHom) fun f hf ↦ by
      rw [AlgHom.comp_apply, jetMk_def, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hΦ.map_mem_varsIdeal_pow k hf)
    (Ideal.Quotient.liftₐ (varsIdeal (Fin d) ℂ ^ k) ((jetMk d k).comp Φ.symm.toAlgHom) fun f hf ↦ by
      rw [AlgHom.comp_apply, jetMk_def, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hΦ.symm_map_mem_varsIdeal_pow k hf)
    (AlgHom.ext fun q ↦ Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ by
      change jetMk d k (Φ (Φ.symm f)) = jetMk d k f; rw [AlgEquiv.apply_symm_apply])
    (AlgHom.ext fun q ↦ Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ by
      change jetMk d k (Φ.symm (Φ f)) = jetMk d k f; rw [AlgEquiv.symm_apply_apply])

@[simp] theorem jetAlgEquiv_jetMk (k : ℕ) (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d)
    (hΦ : IsOriginAlgEquiv Φ) (f : FormalSeries d) :
    jetAlgEquiv k Φ hΦ (jetMk d k f) = jetMk d k (Φ f) := by rfl

@[simp] theorem jetAlgEquiv_symm_jetMk (k : ℕ) (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d)
    (hΦ : IsOriginAlgEquiv Φ) (f : FormalSeries d) :
    (jetAlgEquiv k Φ hΦ).symm (jetMk d k f) = jetMk d k (Φ.symm f) := by rfl

/-- Conjugation of derivations descends to `LinearEquiv.conjAlgEquiv` on every jet ring. -/
theorem jetDeriv_conjDeriv (k : ℕ) (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d)
    (hΦ : IsOriginAlgEquiv Φ) (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    (jetDeriv k (conjDeriv Φ D) (hD.conjDeriv hΦ)).toLinearMap =
      (jetAlgEquiv k Φ hΦ).toLinearEquiv.conjAlgEquiv ℂ (jetDeriv k D hD).toLinearMap :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ by
    rw [LinearEquiv.conjAlgEquiv_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      AlgEquiv.toLinearEquiv_apply, Derivation.coeFn_coe]
    have hsymm : (jetAlgEquiv k Φ hΦ).toLinearEquiv.symm (jetMk d k f) = jetMk d k (Φ.symm f) :=
      (jetAlgEquiv k Φ hΦ).toLinearEquiv.symm_apply_eq.mpr (by
        change jetMk d k f = jetMk d k (Φ (Φ.symm f)); rw [AlgEquiv.apply_symm_apply])
    change jetDeriv k (conjDeriv Φ D) (hD.conjDeriv hΦ) (jetMk d k f) =
      jetAlgEquiv k Φ hΦ (jetDeriv k D hD ((jetAlgEquiv k Φ hΦ).toLinearEquiv.symm (jetMk d k f)))
    rw [jetDeriv_jetMk, conjDeriv_apply, hsymm, jetDeriv_jetMk, jetAlgEquiv_jetMk]

end JetActions

/-! ### 4. Canonical formal Jordan–Chevalley decomposition (`diaPart`, `nilPart`) -/

section DerivationJordan

private lemma deriv_leibniz_mul {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (x y : A) :
    δ.toLinearMap (x * y) = δ.toLinearMap x * y + x * δ.toLinearMap y := by
  change δ (x * y) = δ x * y + x * δ y
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm y (δ x)]

/-- The semisimple part of a derivation on a finite-dimensional `K`-algebra. -/
noncomputable def _root_.Derivation.semisimplePart {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] (δ : Derivation K A A) :
    Derivation K A A where
  toLinearMap := PaperLib.Module.End.semisimplePart δ.toLinearMap
  map_one_eq_zero' := by
    have h := PaperLib.Module.End.semisimplePart_map_mul_of_leibniz (deriv_leibniz_mul δ) 1 1
    simp only [mul_one, one_mul] at h
    exact add_left_cancel (by rw [add_zero]; exact h.symm)
  leibniz' x y := by
    rw [PaperLib.Module.End.semisimplePart_map_mul_of_leibniz (deriv_leibniz_mul δ) x y,
      smul_eq_mul, smul_eq_mul, add_comm, mul_comm y _]

/-- The nilpotent part of a derivation on a finite-dimensional `K`-algebra. -/
noncomputable def _root_.Derivation.nilpotentPart {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] (δ : Derivation K A A) :
    Derivation K A A where
  toLinearMap := PaperLib.Module.End.nilpotentPart δ.toLinearMap
  map_one_eq_zero' := by
    have h := PaperLib.Module.End.nilpotentPart_map_mul_of_leibniz (deriv_leibniz_mul δ) 1 1
    simp only [mul_one, one_mul] at h
    exact add_left_cancel (by rw [add_zero]; exact h.symm)
  leibniz' x y := by
    rw [PaperLib.Module.End.nilpotentPart_map_mul_of_leibniz (deriv_leibniz_mul δ) x y,
      smul_eq_mul, smul_eq_mul, add_comm, mul_comm y _]

private lemma _root_.Derivation.semisimplePart_apply {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] (δ : Derivation K A A) (x : A) :
    δ.semisimplePart x = PaperLib.Module.End.semisimplePart δ.toLinearMap x := rfl

private lemma _root_.Derivation.nilpotentPart_apply {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] (δ : Derivation K A A) (x : A) :
    δ.nilpotentPart x = PaperLib.Module.End.nilpotentPart δ.toLinearMap x := rfl

private lemma deriv_nilpotentPart_add_semisimplePart {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] (δ : Derivation K A A) :
    δ.nilpotentPart + δ.semisimplePart = δ :=
  Derivation.ext fun x ↦ by
    change PaperLib.Module.End.nilpotentPart δ.toLinearMap x +
      PaperLib.Module.End.semisimplePart δ.toLinearMap x = δ.toLinearMap x
    rw [← LinearMap.add_apply, PaperLib.Module.End.nilpotentPart_add_semisimplePart]

end DerivationJordan

section FormalJordanDecomposition

variable {d : ℕ}

/-- Coordinate component series of the canonical diagonalizable (semisimple) part `X_dia`. -/
noncomputable def diaPartComp (D : FormalVF d) (hD : PreservesVarsIdeal D) (j : Fin d) :
    FormalSeries d :=
  ofCoeff fun e ↦ jetCoeff (e.degree + 1) e (Nat.lt_succ_self _)
    ((jetDeriv (e.degree + 1) D hD).semisimplePart (jetMk d (e.degree + 1) (X j)))

/-- Coordinate component series of the canonical nilpotent part `X_nil`. -/
noncomputable def nilPartComp (D : FormalVF d) (hD : PreservesVarsIdeal D) (j : Fin d) :
    FormalSeries d :=
  ofCoeff fun e ↦ jetCoeff (e.degree + 1) e (Nat.lt_succ_self _)
    ((jetDeriv (e.degree + 1) D hD).nilpotentPart (jetMk d (e.degree + 1) (X j)))

/-- The canonical diagonalizable (semisimple) part `X_dia` of `D`. -/
noncomputable def diaPart (D : FormalVF d) (hD : PreservesVarsIdeal D) : FormalVF d :=
  MvPowerSeries.mkDerivation ℂ (Fin d) (diaPartComp D hD)

/-- Defining formula for `diaPart`. -/
theorem diaPart_def (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    diaPart D hD = MvPowerSeries.mkDerivation ℂ (Fin d) (diaPartComp D hD) := by rfl

/-- The canonical nilpotent part `X_nil` of `D`. -/
noncomputable def nilPart (D : FormalVF d) (hD : PreservesVarsIdeal D) : FormalVF d :=
  MvPowerSeries.mkDerivation ℂ (Fin d) (nilPartComp D hD)

/-- Defining formula for `nilPart`. -/
theorem nilPart_def (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    nilPart D hD = MvPowerSeries.mkDerivation ℂ (Fin d) (nilPartComp D hD) := by rfl

@[simp] theorem coeff_diaPart_X (D : FormalVF d) (hD : PreservesVarsIdeal D) (j : Fin d)
    (e : Fin d →₀ ℕ) :
    coeff e (diaPart D hD (X j)) = jetCoeff (e.degree + 1) e (Nat.lt_succ_self _)
      ((jetDeriv (e.degree + 1) D hD).semisimplePart (jetMk d (e.degree + 1) (X j))) := by
  rw [diaPart_def, mkDerivation_X, diaPartComp, coeff_ofCoeff]

@[simp] theorem coeff_nilPart_X (D : FormalVF d) (hD : PreservesVarsIdeal D) (j : Fin d)
    (e : Fin d →₀ ℕ) :
    coeff e (nilPart D hD (X j)) = jetCoeff (e.degree + 1) e (Nat.lt_succ_self _)
      ((jetDeriv (e.degree + 1) D hD).nilpotentPart (jetMk d (e.degree + 1) (X j))) := by
  rw [nilPart_def, mkDerivation_X, nilPartComp, coeff_ofCoeff]

private lemma jetMk_zero_deg_X (j : Fin d) : jetMk d ((0 : Fin d →₀ ℕ).degree + 1) (X j) = 0 :=
  (jetMk_eq_zero_iff _ (X j)).mpr fun e he ↦ by
    have hdeg0 : (0 : Fin d →₀ ℕ).degree = 0 := by simp
    have he0 : e = 0 := finsupp_degree_eq_zero_iff.mp (by omega)
    subst he0; simp [coeff_zero_eq_constantCoeff]

/-- The diagonalizable part `diaPart D hD` preserves `varsIdeal (Fin d) ℂ`. -/
theorem preservesVarsIdeal_diaPart (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    PreservesVarsIdeal (diaPart D hD) := fun j ↦ by
  rw [← coeff_zero_eq_constantCoeff, coeff_diaPart_X, jetMk_zero_deg_X,
    Derivation.semisimplePart_apply, LinearMap.map_zero, LinearMap.map_zero]

/-- The nilpotent part `nilPart D hD` preserves `varsIdeal (Fin d) ℂ`. -/
theorem preservesVarsIdeal_nilPart (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    PreservesVarsIdeal (nilPart D hD) := fun j ↦ by
  rw [← coeff_zero_eq_constantCoeff, coeff_nilPart_X, jetMk_zero_deg_X,
    Derivation.nilpotentPart_apply, LinearMap.map_zero, LinearMap.map_zero]

/-- On every jet ring `JetRing d k`, `diaPart D hD` induces `(jetDeriv k D hD).semisimplePart`. -/
theorem jetDeriv_diaPart (k : ℕ) (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    jetDeriv k (diaPart D hD) (preservesVarsIdeal_diaPart D hD) =
      (jetDeriv k D hD).semisimplePart := by
  refine jetDeriv_ext fun j ↦ jetRing_ext fun e he ↦ ?_
  rw [jetDeriv_jetMk, jetCoeff_jetMk, coeff_diaPart_X]
  have happ := LinearMap.congr_fun
    (PaperLib.Module.End.comp_semisimplePart_eq_of_comp_eq
      (jetDeriv_comm_jetProj (Nat.succ_le_of_lt he) D hD))
    (jetMk d k (X j))
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, jetProj_jetMk,
    ← Derivation.semisimplePart_apply] at happ
  rw [← happ, jetCoeff_jetProj]

/-- On every jet ring `JetRing d k`, `nilPart D hD` induces `(jetDeriv k D hD).nilpotentPart`. -/
theorem jetDeriv_nilPart (k : ℕ) (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    jetDeriv k (nilPart D hD) (preservesVarsIdeal_nilPart D hD) =
      (jetDeriv k D hD).nilpotentPart := by
  refine jetDeriv_ext fun j ↦ jetRing_ext fun e he ↦ ?_
  rw [jetDeriv_jetMk, jetCoeff_jetMk, coeff_nilPart_X]
  have happ := LinearMap.congr_fun
    (PaperLib.Module.End.comp_nilpotentPart_eq_of_comp_eq
      (jetDeriv_comm_jetProj (Nat.succ_le_of_lt he) D hD))
    (jetMk d k (X j))
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, jetProj_jetMk,
    ← Derivation.nilpotentPart_apply] at happ
  rw [← happ, jetCoeff_jetProj]

/-- Compatibility of `diaPart` with the jet projection `jetMk d k` on all formal series `f`. -/
theorem jetMk_diaPart (k : ℕ) (D : FormalVF d) (hD : PreservesVarsIdeal D) (f : FormalSeries d) :
    jetMk d k (diaPart D hD f) = (jetDeriv k D hD).semisimplePart (jetMk d k f) := by
  rw [← jetDeriv_diaPart k D hD, jetDeriv_jetMk]

/-- Compatibility of `nilPart` with the jet projection `jetMk d k` on all formal series `f`. -/
theorem jetMk_nilPart (k : ℕ) (D : FormalVF d) (hD : PreservesVarsIdeal D) (f : FormalSeries d) :
    jetMk d k (nilPart D hD f) = (jetDeriv k D hD).nilpotentPart (jetMk d k f) := by
  rw [← jetDeriv_nilPart k D hD, jetDeriv_jetMk]

private lemma deriv_eq_of_toLinearMap_eq {k : ℕ}
    {δ₁ δ₂ : Derivation ℂ (JetRing d k) (JetRing d k)} (h : δ₁.toLinearMap = δ₂.toLinearMap) :
    δ₁ = δ₂ := Derivation.ext fun q ↦ LinearMap.congr_fun h q

private lemma toLinearMap_semisimplePart {k : ℕ}
    (δ : Derivation ℂ (JetRing d k) (JetRing d k)) :
    δ.semisimplePart.toLinearMap = PaperLib.Module.End.semisimplePart δ.toLinearMap :=
  LinearMap.ext fun q ↦ by simp [Derivation.semisimplePart_apply]

private lemma toLinearMap_nilpotentPart {k : ℕ}
    (δ : Derivation ℂ (JetRing d k) (JetRing d k)) :
    δ.nilpotentPart.toLinearMap = PaperLib.Module.End.nilpotentPart δ.toLinearMap :=
  LinearMap.ext fun q ↦ by simp [Derivation.nilpotentPart_apply]

private lemma semisimplePart_conjAlgEquiv {k : ℕ} (e : JetRing d k ≃ₗ[ℂ] JetRing d k)
    (f : Module.End ℂ (JetRing d k)) :
    PaperLib.Module.End.semisimplePart (e.conjAlgEquiv ℂ f) =
      e.conjAlgEquiv ℂ (PaperLib.Module.End.semisimplePart f) := by
  have hcomp : e.toLinearMap ∘ₗ f = (e.conjAlgEquiv ℂ f) ∘ₗ e.toLinearMap := by
    ext q; simp [LinearEquiv.conjAlgEquiv_apply]
  have hss := PaperLib.Module.End.comp_semisimplePart_eq_of_comp_eq hcomp
  ext q
  have h := LinearMap.congr_fun hss (e.symm q)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply] at h ⊢
  exact h.symm

private lemma nilpotentPart_conjAlgEquiv {k : ℕ} (e : JetRing d k ≃ₗ[ℂ] JetRing d k)
    (f : Module.End ℂ (JetRing d k)) :
    PaperLib.Module.End.nilpotentPart (e.conjAlgEquiv ℂ f) =
      e.conjAlgEquiv ℂ (PaperLib.Module.End.nilpotentPart f) := by
  have hcomp : e.toLinearMap ∘ₗ f = (e.conjAlgEquiv ℂ f) ∘ₗ e.toLinearMap := by
    ext q; simp [LinearEquiv.conjAlgEquiv_apply]
  have hnil := PaperLib.Module.End.comp_nilpotentPart_eq_of_comp_eq hcomp
  ext q
  have h := LinearMap.congr_fun hnil (e.symm q)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply] at h ⊢
  exact h.symm

private lemma formalVF_eq_of_jetDeriv_eq {D₁ D₂ : FormalVF d}
    (h₁ : PreservesVarsIdeal D₁) (h₂ : PreservesVarsIdeal D₂)
    (h : ∀ k : ℕ, jetDeriv k D₁ h₁ = jetDeriv k D₂ h₂) : D₁ = D₂ := by
  refine derivation_ext fun j ↦ MvPowerSeries.ext fun e ↦ ?_
  have hk := DFunLike.congr_fun (h (e.degree + 1)) (jetMk d (e.degree + 1) (X j))
  rw [jetDeriv_jetMk, jetDeriv_jetMk] at hk
  exact (jetMk_eq_iff (e.degree + 1) (D₁ (X j)) (D₂ (X j))).mp hk e (Nat.lt_succ_self _)

/-- **Additive decomposition** (`X = X_dia + X_nil`): `diaPart D hD + nilPart D hD = D`. -/
theorem diaPart_add_nilPart (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    diaPart D hD + nilPart D hD = D := by
  refine formalVF_eq_of_jetDeriv_eq
    ((preservesVarsIdeal_diaPart D hD).add (preservesVarsIdeal_nilPart D hD)) hD fun k ↦ ?_
  rw [jetDeriv_add k (preservesVarsIdeal_diaPart D hD) (preservesVarsIdeal_nilPart D hD),
    jetDeriv_diaPart, jetDeriv_nilPart, add_comm, deriv_nilpotentPart_add_semisimplePart]

/-- **Commutation** (`[X_dia, X_nil] = 0`): `diaPart D hD` and `nilPart D hD` commute. -/
theorem lie_diaPart_nilPart (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    ⁅diaPart D hD, nilPart D hD⁆ = 0 := by
  refine formalVF_eq_of_jetDeriv_eq
    ((preservesVarsIdeal_diaPart D hD).lie (preservesVarsIdeal_nilPart D hD))
    preservesVarsIdeal_zero fun k ↦ ?_
  rw [jetDeriv_lie k (preservesVarsIdeal_diaPart D hD) (preservesVarsIdeal_nilPart D hD),
    jetDeriv_diaPart, jetDeriv_nilPart, jetDeriv_zero]
  ext q
  have hq := LinearMap.congr_fun
    (PaperLib.Module.End.commute_nilpotentPart_semisimplePart_of_commute
      (Commute.refl (jetDeriv k D hD).toLinearMap)).symm.eq q
  simp only [mul_apply_eq_comp] at hq
  change (jetDeriv k D hD).semisimplePart ((jetDeriv k D hD).nilpotentPart q) -
    (jetDeriv k D hD).nilpotentPart ((jetDeriv k D hD).semisimplePart q) = 0
  simp only [Derivation.semisimplePart_apply, Derivation.nilpotentPart_apply]
  exact sub_eq_zero.mpr hq

/-- **Chart invariance of the diagonalizable part**: `(Φ X Φ⁻¹)_dia = Φ X_dia Φ⁻¹`. -/
theorem diaPart_conjDeriv (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d) (hΦ : IsOriginAlgEquiv Φ)
    (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    diaPart (conjDeriv Φ D) (hD.conjDeriv hΦ) = conjDeriv Φ (diaPart D hD) := by
  refine formalVF_eq_of_jetDeriv_eq
    (preservesVarsIdeal_diaPart _ _) ((preservesVarsIdeal_diaPart D hD).conjDeriv hΦ) fun k ↦
      deriv_eq_of_toLinearMap_eq ?_
  rw [jetDeriv_diaPart, toLinearMap_semisimplePart, jetDeriv_conjDeriv k Φ hΦ D hD,
    semisimplePart_conjAlgEquiv,
    jetDeriv_conjDeriv k Φ hΦ (diaPart D hD) (preservesVarsIdeal_diaPart D hD),
    jetDeriv_diaPart, toLinearMap_semisimplePart]

/-- **Chart invariance of the nilpotent part**: `(Φ X Φ⁻¹)_nil = Φ X_nil Φ⁻¹`. -/
theorem nilPart_conjDeriv (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d) (hΦ : IsOriginAlgEquiv Φ)
    (D : FormalVF d) (hD : PreservesVarsIdeal D) :
    nilPart (conjDeriv Φ D) (hD.conjDeriv hΦ) = conjDeriv Φ (nilPart D hD) := by
  refine formalVF_eq_of_jetDeriv_eq
    (preservesVarsIdeal_nilPart _ _) ((preservesVarsIdeal_nilPart D hD).conjDeriv hΦ) fun k ↦
      deriv_eq_of_toLinearMap_eq ?_
  rw [jetDeriv_nilPart, toLinearMap_nilpotentPart, jetDeriv_conjDeriv k Φ hΦ D hD,
    nilpotentPart_conjAlgEquiv,
    jetDeriv_conjDeriv k Φ hΦ (nilPart D hD) (preservesVarsIdeal_nilPart D hD),
    jetDeriv_nilPart, toLinearMap_nilpotentPart]

/-- Chart invariance of `diaPart` under infinitesimal conjugation `infConj t B hB`. -/
theorem diaPart_infConj (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (D : FormalVF d)
    (hD : PreservesVarsIdeal D) :
    diaPart (infConj t B hB D) (hD.infConj t hB) = infConj t B hB (diaPart D hD) := by
  simp_rw [infConj_eq_conjDeriv]
  exact diaPart_conjDeriv (expDeriv (-t) B hB) (isOriginAlgEquiv_expDeriv (-t) B hB) D hD

/-- Chart invariance of `nilPart` under infinitesimal conjugation `infConj t B hB`. -/
theorem nilPart_infConj (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (D : FormalVF d)
    (hD : PreservesVarsIdeal D) :
    nilPart (infConj t B hB D) (hD.infConj t hB) = infConj t B hB (nilPart D hD) := by
  simp_rw [infConj_eq_conjDeriv]
  exact nilPart_conjDeriv (expDeriv (-t) B hB) (isOriginAlgEquiv_expDeriv (-t) B hB) D hD

private lemma linearVF_monomial (lam : Fin d → ℂ) (e : Fin d →₀ ℕ) :
    linearVF lam (monomial e (1 : ℂ)) = (∑ i : Fin d, (e i : ℂ) * lam i) • monomial e (1 : ℂ) := by
  classical
  ext m
  rw [coeff_linearVF, coeff_smul, coeff_monomial]
  split_ifs with hm
  · subst hm; simp
  · simp

private lemma isSemisimple_jetDeriv_linearVF (k : ℕ) (lam : Fin d → ℂ) :
    Module.End.IsSemisimple
      (jetDeriv k (linearVF lam) (preservesVarsIdeal_linearVF lam)).toLinearMap := by
  refine TauCeti.isSemisimple_of_iSup_eigenspace_eq_top ?_
  rw [eq_top_iff, ← span_jetMk_monomial_eq_top d k, Submodule.span_le]
  rintro _ ⟨e, _, rfl⟩
  refine Submodule.mem_iSup_of_mem (∑ i : Fin d, (e i : ℂ) * lam i) ?_
  rw [Module.End.mem_eigenspace_iff]
  change jetDeriv k (linearVF lam) (preservesVarsIdeal_linearVF lam) (jetMk d k (monomial e 1)) =
    (∑ i : Fin d, (e i : ℂ) * lam i) • jetMk d k (monomial e 1)
  rw [jetDeriv_jetMk, linearVF_monomial, map_smul]

private lemma jetDeriv_pow_jetMk (k : ℕ) (D : FormalVF d) (hD : PreservesVarsIdeal D)
    (r : ℕ) (f : FormalSeries d) :
    ((jetDeriv k D hD).toLinearMap ^ r) (jetMk d k f) = jetMk d k (D^[r] f) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']; rfl

private lemma raisesDeg_iterate_eq_zero {N : FormalVF d} (hN : RaisesDeg N) (r : ℕ)
    (f : FormalSeries d) {e : Fin d →₀ ℕ} (he : e.degree < r) : coeff e (N^[r] f) = 0 := by
  have haux : ∀ m k (g : FormalSeries d),
      (∀ u : Fin d →₀ ℕ, u.degree < k → coeff u g = 0) →
        ∀ u : Fin d →₀ ℕ, u.degree < k + m → coeff u (N^[m] g) = 0 := by
    intro m; induction m with
    | zero => intro _ _ hg u hu; exact hg u hu
    | succ m ih =>
      intro k g hg u hu; rw [Function.iterate_succ_apply']
      exact raisesDeg_iff.mp hN (k + m) (N^[m] g) (fun v hv ↦ ih k g hg v hv) u (by omega)
  exact haux r 0 f (fun _ hm ↦ absurd hm (Nat.not_lt_zero _)) e (by omega)

private lemma isNilpotent_jetDeriv_of_raisesDeg (k : ℕ) {N : FormalVF d} (hN : RaisesDeg N) :
    IsNilpotent (jetDeriv k N hN.preservesVarsIdeal).toLinearMap :=
  ⟨k, LinearMap.ext fun q ↦ Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ by
    change ((jetDeriv k N hN.preservesVarsIdeal).toLinearMap ^ k) (jetMk d k f) = 0
    rw [jetDeriv_pow_jetMk, jetMk_eq_zero_iff]
    exact fun e he ↦ raisesDeg_iterate_eq_zero hN k f he⟩

private lemma isSemisimple_conjAlgEquiv_jetDeriv_linearVF (k : ℕ)
    (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d) (hΦ : IsOriginAlgEquiv Φ) (lam : Fin d → ℂ) :
    Module.End.IsSemisimple ((jetAlgEquiv k Φ hΦ).toLinearEquiv.conjAlgEquiv ℂ
      (jetDeriv k (linearVF lam) (preservesVarsIdeal_linearVF lam)).toLinearMap) := by
  let e := (jetAlgEquiv k Φ hΦ).toLinearEquiv
  let f := (jetDeriv k (linearVF lam) (preservesVarsIdeal_linearVF lam)).toLinearMap
  refine TauCeti.isSemisimple_of_iSup_eigenspace_eq_top ?_
  have hmain : ∀ x ∈ Submodule.span ℂ ((fun m ↦ jetMk d k (monomial m 1)) ''
      (degLtFinset d k : Set (Fin d →₀ ℕ))),
      e x ∈ ⨆ μ, Module.End.eigenspace (e.conjAlgEquiv ℂ f) μ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨m, _, rfl⟩
      refine Submodule.mem_iSup_of_mem (∑ i : Fin d, (m i : ℂ) * lam i) ?_
      rw [Module.End.mem_eigenspace_iff, LinearEquiv.conjAlgEquiv_apply]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      have heig : f (jetMk d k (monomial m 1)) =
          (∑ i : Fin d, (m i : ℂ) * lam i) • jetMk d k (monomial m 1) := by
        change jetDeriv k (linearVF lam) (preservesVarsIdeal_linearVF lam)
          (jetMk d k (monomial m 1)) = _
        rw [jetDeriv_jetMk, linearVF_monomial, map_smul]
      rw [heig, map_smul]
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx
  rw [eq_top_iff]
  intro q _
  rw [← e.apply_symm_apply q]
  exact hmain (e.symm q) (by rw [span_jetMk_monomial_eq_top]; exact Submodule.mem_top)

/-- **Uniqueness of the formal Jordan–Chevalley decomposition**: if `D = S + N` with `[S, N] = 0`,
`S = conjDeriv Φ (linearVF lam)` for an origin-preserving automorphism `Φ`, and `RaisesDeg N`,
then `diaPart D hD = S` and `nilPart D hD = N`. -/
theorem eq_diaPart_and_nilPart_of_conj_linearVF {D S N : FormalVF d} (hD : PreservesVarsIdeal D)
    {Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d} (hΦ : IsOriginAlgEquiv Φ) (lam : Fin d → ℂ)
    (hsum : D = S + N) (hcomm : ⁅S, N⁆ = 0) (hS_eq : S = conjDeriv Φ (linearVF lam))
    (hN_deg : RaisesDeg N) : diaPart D hD = S ∧ nilPart D hD = N := by
  have hS : PreservesVarsIdeal S := hS_eq ▸ (preservesVarsIdeal_linearVF lam).conjDeriv hΦ
  have hN : PreservesVarsIdeal N := hN_deg.preservesVarsIdeal
  have hjordan : ∀ k : ℕ,
      PaperLib.Module.End.IsAdditiveJordanDecomposition
        (jetDeriv k D hD).toLinearMap (jetDeriv k N hN).toLinearMap
        (jetDeriv k S hS).toLinearMap := fun k ↦
    (PaperLib.Module.End.isAdditiveJordanDecomposition_def _ _ _).mpr ⟨
      isNilpotent_jetDeriv_of_raisesDeg k hN_deg,
      by
        have hconj : (jetDeriv k S hS).toLinearMap =
            (jetAlgEquiv k Φ hΦ).toLinearEquiv.conjAlgEquiv ℂ
              (jetDeriv k (linearVF lam) (preservesVarsIdeal_linearVF lam)).toLinearMap := by
          subst hS_eq
          exact jetDeriv_conjDeriv k Φ hΦ (linearVF lam) (preservesVarsIdeal_linearVF lam)
        rw [hconj]
        exact isSemisimple_conjAlgEquiv_jetDeriv_linearVF k Φ hΦ lam,
      LinearMap.ext fun q ↦ Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ by
        have h0 : jetMk d k (⁅S, N⁆ f) = 0 := by rw [hcomm, zero_apply, map_zero]
        rw [Derivation.commutator_apply, map_sub, sub_eq_zero] at h0; exact h0.symm,
      LinearMap.ext fun q ↦ Submodule.Quotient.induction_on (varsIdeal (Fin d) ℂ ^ k) q fun f ↦ by
        change jetMk d k (D f) = jetMk d k (N f) + jetMk d k (S f)
        rw [hsum, add_apply, map_add, add_comm]⟩
  refine ⟨formalVF_eq_of_jetDeriv_eq (preservesVarsIdeal_diaPart D hD) hS fun k ↦
      deriv_eq_of_toLinearMap_eq ?_,
    formalVF_eq_of_jetDeriv_eq (preservesVarsIdeal_nilPart D hD) hN fun k ↦
      deriv_eq_of_toLinearMap_eq ?_⟩
  · rw [jetDeriv_diaPart, toLinearMap_semisimplePart, (hjordan k).semisimplePart_eq]
  · rw [jetDeriv_nilPart, toLinearMap_nilpotentPart, (hjordan k).nilpotentPart_eq]

/-- The diagonalizable and nilpotent parts of `linearVF lam` are `linearVF lam` and `0`. -/
theorem diaPart_linearVF (lam : Fin d → ℂ) :
    diaPart (linearVF lam) (preservesVarsIdeal_linearVF lam) = linearVF lam :=
  (eq_diaPart_and_nilPart_of_conj_linearVF (preservesVarsIdeal_linearVF lam) isOriginAlgEquiv_refl
    lam (add_zero _).symm (by ext f; simp)
    (conjDeriv_refl _).symm raisesDeg_zero).1

theorem nilPart_linearVF (lam : Fin d → ℂ) :
    nilPart (linearVF lam) (preservesVarsIdeal_linearVF lam) = 0 :=
  (eq_diaPart_and_nilPart_of_conj_linearVF (preservesVarsIdeal_linearVF lam) isOriginAlgEquiv_refl
    lam (add_zero _).symm (by ext f; simp)
    (conjDeriv_refl _).symm raisesDeg_zero).2

/-- Any degree-raising derivation has zero diagonalizable part and equals its nilpotent part. -/
theorem diaPart_of_raisesDeg {N : FormalVF d} (hN : RaisesDeg N) :
    diaPart N hN.preservesVarsIdeal = 0 := by
  have hlin0 : (0 : FormalVF d) = linearVF (fun _ ↦ 0) := derivation_ext fun j ↦ by simp
  exact (eq_diaPart_and_nilPart_of_conj_linearVF hN.preservesVarsIdeal isOriginAlgEquiv_refl
    (fun _ ↦ 0) (zero_add N).symm (by ext f; simp)
    (by rw [conjDeriv_refl, ← hlin0]) hN).1

theorem nilPart_of_raisesDeg {N : FormalVF d} (hN : RaisesDeg N) :
    nilPart N hN.preservesVarsIdeal = N := by
  have hlin0 : (0 : FormalVF d) = linearVF (fun _ ↦ 0) := derivation_ext fun j ↦ by simp
  exact (eq_diaPart_and_nilPart_of_conj_linearVF hN.preservesVarsIdeal isOriginAlgEquiv_refl
    (fun _ ↦ 0) (zero_add N).symm (by ext f; simp)
    (by rw [conjDeriv_refl, ← hlin0]) hN).2

end FormalJordanDecomposition

end Papers.arxiv_2601_05382
