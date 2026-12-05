module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Donn, Lance Edward Miller, William
   D. Taylor, "Arithmetic partial differential operators on ramified extensions of $\ZZ_p$",
   arXiv:2608.19612, https://arxiv.org/abs/2608.19612v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2608_19612.NormedIntegers
public import Papers.arxiv_2608_19612.WordMonoid
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.TotallyRamified

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# $\pi$-Frobenius Lifts, $\pi$-Derivations, and Level-$r$ Analytic Functions

This module formalizes Section 2 and the word-equivalence quotient homomorphism $\mathcal{E}$ from
Section 4 of `arXiv:2608.19612` (*Arithmetic partial differential operators on ramified extensions
of $\mathbf{Z}_p$*, Donn–Miller–Taylor).

## Main definitions

* `PiFrobeniusLift`, `piDelta`: $\pi$-lifts of Frobenius
  $\phi : \mathcal{O}_L \simeq+* \mathcal{O}_L$ ($\phi(x) \equiv x^p \pmod{\pi}$) and
  $\pi$-derivations $\delta(x) = (\phi(x) - x^p)/\pi$.
* `PiDeltaStructure`, `wordPhi`, `wordDelta`: tuples $(\phi_1, \ldots, \phi_n)$ and word
  compositions $\phi_\mu$, $\delta_\mu$.
* `deltaEval` ($\Delta_E$), `phiEval` ($\Phi_E$), `IsPartialDiffOp`, `IsAnalyticAt`,
  `IsAnalyticLevel`, `IsBallCover`, `phiBallEval` ($\Phi_E^{\oplus \mathcal{A}}$).
* `padicLegendre`, `commutatorSeries`, `commutatorFn`: Section 2 examples.
* `wordEquiv`, `IsWordRepSet`, `cE` ($\mathcal{E}$): Section 4 word equivalence and quotient map.

## Source correspondence

* Section 2 (`\phi`, `\delta`, `(\delta_1, \dots, \delta_n)`, `\phi_\mu`, `\delta_\mu`,
  `\Gamma_E`, `\Delta_E`, `\Phi_E`, Definition `dff1`, ball-center invariance,
  `\Phi_E^{\oplus \mathcal{A}}`, Remark `rmk:basicob` (1)–(3), Legendre and commutator examples,
  Remark `rmk:expansion`).
* Section 4 (word equivalence `\sim`, representative set `E`, and `\mathcal{E}`).
-/

public section

namespace Papers.arxiv_2608_19612

open Filter IsLocalRing IsNonarchimedeanLocalField ValuativeRel

section LocalFieldHelpers

/-- The polynomial carry sum `∑ k ∈ [1, p), (p.choose k / p) * x^k * y^(p - k)`, satisfying
`p * deltaCarry p x y = (x + y)^p - x^p - y^p` whenever `p` is prime. -/
@[expose]
def deltaCarry (p : ℕ) {R : Type*} [CommRing R] (x y : R) : R :=
  ∑ k ∈ Finset.Ico 1 p, (p.choose k / p : ℕ) * x ^ k * y ^ (p - k)

theorem natCast_mul_deltaCarry {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] (x y : R) :
    (p : R) * deltaCarry p x y = (x + y) ^ p - x ^ p - y ^ p := by
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_one, mul_one]
  have hp0 : 0 < p := hp.out.pos
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, deltaCarry, Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.Ico 1 p, (p : R) * ((p.choose k / p : ℕ) * x ^ k * y ^ (p - k)) =
      ∑ k ∈ Finset.Ico 1 p, x ^ k * y ^ (p - k) * (p.choose k : ℕ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hdvd : p ∣ p.choose k := hp.out.dvd_choose_self (by omega) hk.2
    have hmul : (p : R) * ((p.choose k / p : ℕ) : R) = (p.choose k : ℕ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    calc (p : R) * ((p.choose k / p : ℕ) * x ^ k * y ^ (p - k))
        = ((p : R) * (p.choose k / p : ℕ)) * (x ^ k * y ^ (p - k)) := by ring
      _ = x ^ k * y ^ (p - k) * (p.choose k : ℕ) := by rw [hmul]; ring
  rw [hsum]; ring

theorem irreducible_dvd_prime (L : Type*) (p : ℕ) [Fact p.Prime] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L]
    [ValuativeExtension ℚ_[p] L] {π : 𝒪[L]} (hπ : Irreducible π) : π ∣ (p : 𝒪[L]) := by
  have : Module.Finite ℚ_[p] L := TauCeti.finite_of_valuativeExtension ℚ_[p] L
  rw [← hπ.residue_eq_zero_iff_dvd, IsLocalRing.residue_eq_zero_iff]
  exact TauCeti.residuePrime_mem_maximalIdeal L p

section TotRamHelpers

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]

theorem natCard_residueField_eq_of_isTotallyRamified (htot : TauCeti.IsTotallyRamified ℚ_[p] L) :
    Nat.card 𝓀[L] = p := by
  rw [TauCeti.natCard_residueField ℚ_[p] L, htot.inertiaDegree_eq_one, pow_one,
    Padic.natCard_residueField]

theorem residue_pow_eq_self_of_isTotallyRamified (htot : TauCeti.IsTotallyRamified ℚ_[p] L)
    (z : 𝓀[L]) : z ^ p = z := by
  let ft : Fintype 𝓀[L] := Fintype.ofFinite 𝓀[L]
  have hc : @Fintype.card 𝓀[L] ft = p := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_residueField_eq_of_isTotallyRamified htot
  simpa [hc] using @FiniteField.pow_card 𝓀[L] _ ft z

theorem dvd_pow_sub_self_of_isTotallyRamified (htot : TauCeti.IsTotallyRamified ℚ_[p] L)
    {π : 𝒪[L]} (hπ : Irreducible π) (x : 𝒪[L]) : π ∣ x ^ p - x := by
  rw [← hπ.residue_eq_zero_iff_dvd, map_sub, map_pow,
    residue_pow_eq_self_of_isTotallyRamified htot, sub_self]

end TotRamHelpers

theorem isTotallyRamified_padic_self (p : ℕ) [Fact p.Prime] :
    TauCeti.IsTotallyRamified ℚ_[p] ℚ_[p] := by
  rw [TauCeti.isTotallyRamified_iff_inertiaDegree_eq_one, TauCeti.inertiaDegree_def]
  exact Module.finrank_self 𝓀[ℚ_[p]]

end LocalFieldHelpers

section PiFrobenius

/-- A `π`-lift of Frobenius on `𝒪[L]`: a ring automorphism `φ : 𝒪[L] ≃+* 𝒪[L]` inducing the
`p`-power map modulo `π`. -/
structure PiFrobeniusLift (p : ℕ) {L : Type*} [Field L] [ValuativeRel L] (π : 𝒪[L]) where
  /-- The underlying ring automorphism of `𝒪[L]`. -/
  toRingEquiv : 𝒪[L] ≃+* 𝒪[L]
  /-- The Frobenius congruence `φ(x) ≡ x^p (mod π)`. -/
  sub_pow_dvd : ∀ x : 𝒪[L], π ∣ toRingEquiv x - x ^ p

namespace PiFrobeniusLift

variable {p : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}

noncomputable instance : EquivLike (PiFrobeniusLift p π) 𝒪[L] 𝒪[L] where
  coe φ := φ.toRingEquiv
  inv φ := φ.toRingEquiv.symm
  coe_injective' φ ψ h₁ _ := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h₁
  left_inv φ := φ.toRingEquiv.left_inv
  right_inv φ := φ.toRingEquiv.right_inv

noncomputable instance : RingEquivClass (PiFrobeniusLift p π) 𝒪[L] 𝒪[L] where
  map_mul φ := φ.toRingEquiv.map_mul
  map_add φ := φ.toRingEquiv.map_add

@[ext] theorem ext {φ ψ : PiFrobeniusLift p π} (h : ∀ x : 𝒪[L], φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

theorem coe_toRingEquiv (φ : PiFrobeniusLift p π) (x : 𝒪[L]) : φ.toRingEquiv x = φ x := rfl
theorem apply_sub_pow_dvd (φ : PiFrobeniusLift p π) (x : 𝒪[L]) : π ∣ φ x - x ^ p :=
  φ.sub_pow_dvd x

@[simp] theorem integerNorm_apply [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (φ : PiFrobeniusLift p π) (x : 𝒪[L]) : integerNorm (φ x) = integerNorm x :=
  integerNorm_ringEquiv_eq φ.toRingEquiv x

@[simp] theorem pow_dvd_apply_iff [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (hπ : Irreducible π) (φ : PiFrobeniusLift p π) {x : 𝒪[L]} {k : ℕ} :
    π ^ k ∣ φ x ↔ π ^ k ∣ x := pow_dvd_ringEquiv_iff φ.toRingEquiv hπ

theorem irreducible_apply (hπ : Irreducible π) (φ : PiFrobeniusLift p π) : Irreducible (φ π) :=
  (irreducible_ringEquiv_iff φ.toRingEquiv).2 hπ

section TotRam

variable [Fact p.Prime] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]

/-- The identity `π`-lift of Frobenius on `𝒪[L]` in a totally ramified extension of `ℚ_[p]`. -/
@[expose]
noncomputable def id (htot : TauCeti.IsTotallyRamified ℚ_[p] L) (hπ : Irreducible π) :
    PiFrobeniusLift p π where
  toRingEquiv := RingEquiv.refl 𝒪[L]
  sub_pow_dvd x := by
    rw [RingEquiv.refl_apply, ← dvd_neg, neg_sub]
    exact dvd_pow_sub_self_of_isTotallyRamified htot hπ x

@[simp] theorem id_apply (htot : TauCeti.IsTotallyRamified ℚ_[p] L) (hπ : Irreducible π)
    (x : 𝒪[L]) : id htot hπ x = x := rfl

/-- The `π`-lift of Frobenius induced by a `ℚ_[p]`-automorphism of a totally ramified extension
`L / ℚ_[p]`. -/
@[expose]
noncomputable def ofAlgEquiv (htot : TauCeti.IsTotallyRamified ℚ_[p] L) (hπ : Irreducible π)
    (σ : L ≃ₐ[ℚ_[p]] L) : PiFrobeniusLift p π where
  toRingEquiv :=
    have : Module.Finite ℚ_[p] L := TauCeti.finite_of_valuativeExtension ℚ_[p] L
    σ.integerRingEquiv
  sub_pow_dvd x := by
    have : Module.Finite ℚ_[p] L := TauCeti.finite_of_valuativeExtension ℚ_[p] L
    rw [← hπ.residue_eq_zero_iff_dvd, map_sub, map_pow,
      residue_pow_eq_self_of_isTotallyRamified htot]
    obtain ⟨y, hy⟩ :=
      (TauCeti.isTotallyRamified_iff_surjective_algebraMap_residueField ℚ_[p] L).1 htot
        (IsLocalRing.residue 𝒪[L] x)
    have hres : IsLocalRing.residue 𝒪[L] (σ.integerRingEquiv x) = IsLocalRing.residue 𝒪[L] x := by
      rw [AlgEquiv.integerRingEquiv_apply, IsLocalRing.ResidueField.residue_smul,
        ← AlgEquiv.residueFieldEquiv_apply, ← hy, AlgEquiv.commutes]
    change IsLocalRing.residue 𝒪[L] (σ.integerRingEquiv x) - IsLocalRing.residue 𝒪[L] x = 0
    rw [hres, sub_self]

theorem ofAlgEquiv_apply (htot : TauCeti.IsTotallyRamified ℚ_[p] L) (hπ : Irreducible π)
    (σ : L ≃ₐ[ℚ_[p]] L) (x : 𝒪[L]) :
    have : Module.Finite ℚ_[p] L := TauCeti.finite_of_valuativeExtension ℚ_[p] L
    ofAlgEquiv htot hπ σ x = σ.integerRingEquiv x := rfl

theorem ofAlgEquiv_one (htot : TauCeti.IsTotallyRamified ℚ_[p] L) (hπ : Irreducible π) :
    ofAlgEquiv htot hπ 1 = id htot hπ := by
  ext x
  have : Module.Finite ℚ_[p] L := TauCeti.finite_of_valuativeExtension ℚ_[p] L
  rw [ofAlgEquiv_apply, id_apply, AlgEquiv.integerRingEquiv_apply, one_smul]

end TotRam

end PiFrobeniusLift

/-- On `𝒪[ℚ_[p]]`, every `π`-lift of Frobenius has underlying automorphism equal to the identity. -/
theorem piFrobeniusLift_padic_toRingEquiv_eq_refl {p : ℕ} [Fact p.Prime] (π : 𝒪[ℚ_[p]])
    (φ : PiFrobeniusLift p π) : φ.toRingEquiv = RingEquiv.refl 𝒪[ℚ_[p]] := by
  let e := Padic.integerRingEquiv p
  let ψ : ℤ_[p] →+* ℤ_[p] := e.toRingHom.comp (φ.toRingEquiv.toRingHom.comp e.symm.toRingHom)
  have hψ : ψ = RingHom.id ℤ_[p] := PadicInt.ringHom_eq_id ψ
  apply RingEquiv.ext; intro x
  have hx := DFunLike.congr_fun hψ (e x)
  change e (φ.toRingEquiv (e.symm (e x))) = e x at hx
  rw [RingEquiv.symm_apply_apply] at hx
  exact e.injective hx

theorem subsingleton_piFrobeniusLift_padic {p : ℕ} [Fact p.Prime] (π : 𝒪[ℚ_[p]]) :
    Subsingleton (PiFrobeniusLift p π) :=
  ⟨fun φ ψ ↦ PiFrobeniusLift.ext fun x ↦ by
    change φ.toRingEquiv x = ψ.toRingEquiv x
    rw [piFrobeniusLift_padic_toRingEquiv_eq_refl π φ,
      piFrobeniusLift_padic_toRingEquiv_eq_refl π ψ]⟩

theorem piFrobeniusLift_padic_eq_id {p : ℕ} [Fact p.Prime]
    (φ : PiFrobeniusLift p (p : 𝒪[ℚ_[p]])) :
    φ = PiFrobeniusLift.id (isTotallyRamified_padic_self p)
      (TauCeti.Padic.irreducible_natCast_self p) :=
  (subsingleton_piFrobeniusLift_padic (p : 𝒪[ℚ_[p]])).elim φ _

end PiFrobenius

section PiDeltaSection

variable {p : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}

/-- The `π`-derivation `δ(x) = (φ(x) - x^p) / π` attached to a `π`-lift of Frobenius `φ`. -/
@[expose]
noncomputable def piDelta (φ : PiFrobeniusLift p π) (x : 𝒪[L]) : 𝒪[L] :=
  Classical.choose (φ.sub_pow_dvd x)

theorem mul_piDelta (φ : PiFrobeniusLift p π) (x : 𝒪[L]) : π * piDelta φ x = φ x - x ^ p :=
  (Classical.choose_spec (φ.sub_pow_dvd x)).symm
theorem phi_eq_pow_add_mul_piDelta (φ : PiFrobeniusLift p π) (x : 𝒪[L]) :
    φ x = x ^ p + π * piDelta φ x := by rw [mul_piDelta, add_sub_cancel]
theorem eq_piDelta_of_mul_eq (hπ : Irreducible π) (φ : PiFrobeniusLift p π) {x d : 𝒪[L]}
    (hd : π * d = φ x - x ^ p) : d = piDelta φ x :=
  mul_left_cancel₀ hπ.ne_zero (hd.trans (mul_piDelta φ x).symm)
@[simp] theorem piDelta_one (hπ : Irreducible π) (φ : PiFrobeniusLift p π) : piDelta φ 1 = 0 :=
  (eq_piDelta_of_mul_eq hπ φ (by simp)).symm
@[simp] theorem piDelta_zero [hp : Fact p.Prime] (hπ : Irreducible π) (φ : PiFrobeniusLift p π) :
    piDelta φ 0 = 0 := (eq_piDelta_of_mul_eq hπ φ (by simp [hp.out.ne_zero])).symm

theorem piDelta_mul (hπ : Irreducible π) (φ : PiFrobeniusLift p π) (x y : 𝒪[L]) :
    piDelta φ (x * y) =
      x ^ p * piDelta φ y + y ^ p * piDelta φ x + π * piDelta φ x * piDelta φ y := by
  symm; refine eq_piDelta_of_mul_eq hπ φ ?_
  calc π * (x ^ p * piDelta φ y + y ^ p * piDelta φ x + π * piDelta φ x * piDelta φ y)
      = (φ x - x ^ p) * (φ y - y ^ p) + x ^ p * (φ y - y ^ p) + y ^ p * (φ x - x ^ p) := by
          rw [← mul_piDelta, ← mul_piDelta]; ring
    _ = φ (x * y) - (x * y) ^ p := by rw [map_mul, mul_pow]; ring

theorem mul_piDelta_add (φ : PiFrobeniusLift p π) (x y : 𝒪[L]) :
    π * piDelta φ (x + y) =
      π * piDelta φ x + π * piDelta φ y + (x ^ p + y ^ p - (x + y) ^ p) := by
  rw [mul_piDelta, mul_piDelta, mul_piDelta, map_add]; ring

theorem piDelta_add_of_mul_eq [Fact p.Prime] (hπ : Irreducible π) (φ : PiFrobeniusLift p π)
    {q : 𝒪[L]} (hq : π * q = (p : 𝒪[L])) (x y : 𝒪[L]) :
    piDelta φ (x + y) = piDelta φ x + piDelta φ y - q * deltaCarry p x y := by
  symm; refine eq_piDelta_of_mul_eq hπ φ ?_
  have hc := natCast_mul_deltaCarry (p := p) x y
  calc π * (piDelta φ x + piDelta φ y - q * deltaCarry p x y)
      = π * piDelta φ x + π * piDelta φ y - (π * q) * deltaCarry p x y := by ring
    _ = φ (x + y) - (x + y) ^ p := by rw [mul_piDelta, mul_piDelta, hq, hc, map_add]; ring

theorem piDelta_add [Fact p.Prime] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] (hπ : Irreducible π)
    (φ : PiFrobeniusLift p π) (x y : 𝒪[L]) :
    ∃ q : 𝒪[L], π * q = (p : 𝒪[L]) ∧
      piDelta φ (x + y) = piDelta φ x + piDelta φ y - q * deltaCarry p x y := by
  obtain ⟨q, hq⟩ := irreducible_dvd_prime L p hπ
  exact ⟨q, hq.symm, piDelta_add_of_mul_eq hπ φ hq.symm x y⟩

theorem mul_piDelta_neg (φ : PiFrobeniusLift p π) (x : 𝒪[L]) :
    π * piDelta φ (-x) = -φ x - (-x) ^ p := by rw [mul_piDelta, map_neg]

theorem piDelta_neg_of_ne_two [hp : Fact p.Prime] (hp2 : p ≠ 2) (hπ : Irreducible π)
    (φ : PiFrobeniusLift p π) (x : 𝒪[L]) : piDelta φ (-x) = -piDelta φ x := by
  symm; refine eq_piDelta_of_mul_eq hπ φ ?_
  rw [mul_neg, mul_piDelta, map_neg, (hp.out.odd_of_ne_two hp2).neg_pow]; ring

theorem pow_sub_one_dvd_piDelta_mul [hp : Fact p.Prime] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (hπ : Irreducible π) (φ : PiFrobeniusLift p π)
    {r : ℕ} (hr : 1 ≤ r) (u : 𝒪[L]) : π ^ (r - 1) ∣ piDelta φ (π ^ r * u) := by
  have h1 : π ^ r ∣ φ (π ^ r * u) := (φ.pow_dvd_apply_iff hπ).2 (dvd_mul_right _ _)
  have h2 : π ^ r ∣ (π ^ r * u) ^ p := by
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow π (Nat.le_mul_of_pos_right r hp.out.pos)) _
  have hsub := dvd_sub h1 h2; rw [← mul_piDelta] at hsub
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  nth_rw 1 [pow_succ'] at hsub; simpa using (mul_dvd_mul_iff_left hπ.ne_zero).1 hsub

theorem phi_comp_phi_congr_mod_pi_sq [hp : Fact p.Prime] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (htot : TauCeti.IsTotallyRamified ℚ_[p] L) (hπ : Irreducible π)
    (φ₁ φ₂ : PiFrobeniusLift p π) (x : 𝒪[L]) :
    π ^ 2 ∣ φ₁ (φ₂ x) - (x ^ (p ^ 2) + π * piDelta φ₁ π * piDelta φ₂ x ^ (p ^ 2)) := by
  have h2le : 2 ≤ p := hp.out.two_le; have hp_dvd : π ∣ (p : 𝒪[L]) := irreducible_dvd_prime L p hπ
  have hA : π ^ 2 ∣ φ₁ x ^ p - x ^ (p ^ 2) := by
    have hexp : φ₁ x ^ p - x ^ (p ^ 2) =
        ∑ k ∈ Finset.range p, (x ^ p) ^ k * (π * piDelta φ₁ x) ^ (p - k) * (p.choose k : ℕ) := by
      rw [phi_eq_pow_add_mul_piDelta φ₁ x, add_pow, Finset.sum_range_succ, Nat.choose_self,
        Nat.sub_self, pow_zero, mul_one, Nat.cast_one, mul_one, ← pow_mul, sq p]; ring
    rw [hexp]; refine Finset.dvd_sum fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        mul_pow]; exact dvd_mul_of_dvd_left (pow_dvd_pow π h2le) _
    · have hd1 : π ∣ (π * piDelta φ₁ x) ^ (p - k) := by
        rw [mul_pow]; exact dvd_mul_of_dvd_left (dvd_pow_self π (Nat.sub_ne_zero_of_lt hk)) _
      have hd2 : π ∣ ((p.choose k : ℕ) : 𝒪[L]) := by
        obtain ⟨m, hm⟩ := hp.out.dvd_choose_self hk0 hk
        rw [hm, Nat.cast_mul]; exact dvd_mul_of_dvd_left hp_dvd _
      have hmul : π ^ 2 ∣ (π * piDelta φ₁ x) ^ (p - k) * ((p.choose k : ℕ) : 𝒪[L]) := by
        rw [sq]; exact mul_dvd_mul hd1 hd2
      calc π ^ 2 ∣ (π * piDelta φ₁ x) ^ (p - k) * ((p.choose k : ℕ) : 𝒪[L]) := hmul
        _ ∣ (x ^ p) ^ k * ((π * piDelta φ₁ x) ^ (p - k) * ((p.choose k : ℕ) : 𝒪[L])) :=
            dvd_mul_left _ _
        _ = (x ^ p) ^ k * (π * piDelta φ₁ x) ^ (p - k) * ((p.choose k : ℕ) : 𝒪[L]) := by ring
  have hB : π ^ 2 ∣ φ₁ π - π * piDelta φ₁ π := by
    rw [show φ₁ π - π * piDelta φ₁ π = π ^ p by rw [mul_piDelta]; ring]
    exact pow_dvd_pow π h2le
  have hC : π ∣ φ₁ (piDelta φ₂ x) - piDelta φ₂ x ^ (p ^ 2) := by
    have h1 : π ∣ φ₁ (piDelta φ₂ x) - piDelta φ₂ x ^ p := φ₁.sub_pow_dvd _
    have h2 : π ∣ piDelta φ₂ x ^ p - piDelta φ₂ x ^ (p ^ 2) := by
      rw [← dvd_neg, neg_sub, sq, pow_mul]
      exact dvd_pow_sub_self_of_isTotallyRamified htot hπ (piDelta φ₂ x ^ p)
    simpa using dvd_add h1 h2
  have hBC : π ^ 2 ∣ φ₁ π * φ₁ (piDelta φ₂ x) - π * piDelta φ₁ π * piDelta φ₂ x ^ (p ^ 2) := by
    rw [show φ₁ π * φ₁ (piDelta φ₂ x) - π * piDelta φ₁ π * piDelta φ₂ x ^ (p ^ 2) =
        (φ₁ π - π * piDelta φ₁ π) * φ₁ (piDelta φ₂ x) +
          (π * piDelta φ₁ π) * (φ₁ (piDelta φ₂ x) - piDelta φ₂ x ^ (p ^ 2)) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hB _) ?_
    rw [sq]; exact mul_dvd_mul (dvd_mul_right _ _) hC
  rw [show φ₁ (φ₂ x) - (x ^ (p ^ 2) + π * piDelta φ₁ π * piDelta φ₂ x ^ (p ^ 2)) =
      (φ₁ x ^ p - x ^ (p ^ 2)) +
        (φ₁ π * φ₁ (piDelta φ₂ x) - π * piDelta φ₁ π * piDelta φ₂ x ^ (p ^ 2)) by
    rw [phi_eq_pow_add_mul_piDelta φ₂ x, map_add, map_pow, map_mul]; ring]
  exact dvd_add hA hBC

end PiDeltaSection

section WordOperators

/-- A partial `δ_π`-structure on `𝒪[L]`: an `n`-tuple `(φ₁, ..., φₙ)` of `π`-lifts of Frobenius,
with associated `π`-derivations `δ_i = piDelta (phi i)`. -/
structure PiDeltaStructure (p : ℕ) (L : Type*) [Field L] [ValuativeRel L]
    (π : 𝒪[L]) (n : ℕ) where
  /-- The underlying indexed family of `π`-lifts of Frobenius. -/
  phi : Fin n → PiFrobeniusLift p π

variable {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}

/-- The word-indexed composition `φ_μ := φ_{i_1} ∘ ... ∘ φ_{i_s}` on `𝒪[L]`. -/
@[expose]
noncomputable def wordPhi (S : PiDeltaStructure p L π n) : Word n → 𝒪[L] ≃+* 𝒪[L]
  | [] => RingEquiv.refl 𝒪[L]
  | i :: μ => (wordPhi S μ).trans (S.phi i).toRingEquiv

@[simp] theorem wordPhi_nil (S : PiDeltaStructure p L π n) :
    wordPhi S [] = RingEquiv.refl 𝒪[L] := rfl
theorem wordPhi_cons (S : PiDeltaStructure p L π n) (i : Fin n) (μ : Word n) :
    wordPhi S (i :: μ) = (wordPhi S μ).trans (S.phi i).toRingEquiv := rfl
@[simp] theorem wordPhi_cons_apply (S : PiDeltaStructure p L π n) (i : Fin n) (μ : Word n)
    (x : 𝒪[L]) : wordPhi S (i :: μ) x = S.phi i (wordPhi S μ x) := rfl
theorem wordPhi_singleton_apply (S : PiDeltaStructure p L π n) (i : Fin n) (x : 𝒪[L]) :
    wordPhi S [i] x = S.phi i x := rfl

theorem wordPhi_append (S : PiDeltaStructure p L π n) (μ ν : Word n) :
    wordPhi S (μ ++ ν) = (wordPhi S ν).trans (wordPhi S μ) := by
  induction μ with | nil => ext x; simp | cons i μ ih => ext x; simp [ih]

theorem wordPhi_append_apply (S : PiDeltaStructure p L π n) (μ ν : Word n) (x : 𝒪[L]) :
    wordPhi S (μ ++ ν) x = wordPhi S μ (wordPhi S ν x) := by
  rw [wordPhi_append, RingEquiv.trans_apply]

theorem integerNorm_wordPhi [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (S : PiDeltaStructure p L π n) (μ : Word n) (x : 𝒪[L]) :
    integerNorm (wordPhi S μ x) = integerNorm x := integerNorm_ringEquiv_eq (wordPhi S μ) x

theorem pow_dvd_wordPhi_iff [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (μ : Word n) {x : 𝒪[L]} {k : ℕ} :
    π ^ k ∣ wordPhi S μ x ↔ π ^ k ∣ x := pow_dvd_ringEquiv_iff (wordPhi S μ) hπ

/-- The word-indexed composition `δ_μ := δ_{i_1} ∘ ... ∘ δ_{i_s}` on `𝒪[L]`. -/
@[expose]
noncomputable def wordDelta (S : PiDeltaStructure p L π n) : Word n → 𝒪[L] → 𝒪[L]
  | [] => id
  | i :: μ => fun x ↦ piDelta (S.phi i) (wordDelta S μ x)

@[simp] theorem wordDelta_nil (S : PiDeltaStructure p L π n) (x : 𝒪[L]) :
    wordDelta S [] x = x := rfl
@[simp] theorem wordDelta_cons (S : PiDeltaStructure p L π n) (i : Fin n) (μ : Word n) (x : 𝒪[L]) :
    wordDelta S (i :: μ) x = piDelta (S.phi i) (wordDelta S μ x) := rfl
theorem wordDelta_singleton (S : PiDeltaStructure p L π n) (i : Fin n) (x : 𝒪[L]) :
    wordDelta S [i] x = piDelta (S.phi i) x := rfl

theorem wordDelta_append (S : PiDeltaStructure p L π n) (μ ν : Word n) (x : 𝒪[L]) :
    wordDelta S (μ ++ ν) x = wordDelta S μ (wordDelta S ν x) := by
  induction μ with | nil => rfl | cons i μ ih => simp [ih]

theorem wordDelta_zero [Fact p.Prime] (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (μ : Word n) : wordDelta S μ 0 = 0 := by
  induction μ with | nil => rfl | cons i μ ih => simp [ih, piDelta_zero hπ]

theorem wordDelta_one_of_ne_nil [Fact p.Prime] (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) {μ : Word n} (hμ : μ ≠ []) : wordDelta S μ 1 = 0 := by
  induction μ with
  | nil => exact absurd rfl hμ
  | cons i μ ih =>
    cases μ with
    | nil => simp [piDelta_one hπ]
    | cons j μ' => simp [ih (List.cons_ne_nil j μ'), piDelta_zero hπ]

theorem wordPhi_pair_congr_mod_pi_sq [Fact p.Prime] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (htot : TauCeti.IsTotallyRamified ℚ_[p] L) (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (i₁ i₂ : Fin n) (x : 𝒪[L]) :
    π ^ 2 ∣ wordPhi S [i₁, i₂] x -
      (x ^ (p ^ 2) + π * wordDelta S [i₁] π * wordDelta S [i₂] x ^ (p ^ 2)) :=
  phi_comp_phi_congr_mod_pi_sq htot hπ (S.phi i₁) (S.phi i₂) x

/-- Each iterated `π`-derivation `δ_μ(x)` is a polynomial expression over `L` in the subword
Frobenius evaluations `(φ_ν(x))_{ν ≤ μ}`. -/
theorem exists_mvPolynomial_wordDelta (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (μ : Word n) :
    ∃ P : MvPolynomial ↥(subwords μ) L, ∀ x : 𝒪[L],
      (wordDelta S μ x : L) =
        MvPolynomial.eval (fun ν : ↥(subwords μ) ↦ (wordPhi S ν.1 x : L)) P := by
  induction μ with
  | nil =>
    refine ⟨MvPolynomial.X ⟨[], self_mem_subwords []⟩, fun x ↦ by simp⟩
  | cons i μ ih =>
    rcases ih with ⟨P, hP⟩
    let φL : L ≃+* L :=
      IsFractionRing.ringEquivOfRingEquiv (K := L) (L := L) (S.phi i).toRingEquiv
    have hφL (y : 𝒪[L]) : φL (y : L) = (S.phi i y : L) :=
      IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) (L := L) (S.phi i).toRingEquiv y
    let P₁ : MvPolynomial ↥(subwords (i :: μ)) L :=
      MvPolynomial.rename (consSub i μ) (MvPolynomial.map φL.toRingHom P)
    let P₂ : MvPolynomial ↥(subwords (i :: μ)) L :=
      MvPolynomial.rename (inclConsSub i μ) P ^ p
    refine ⟨MvPolynomial.C ((π : L)⁻¹) * (P₁ - P₂), fun x ↦ ?_⟩
    have hmul : (π : L) * (wordDelta S (i :: μ) x : L) =
        (S.phi i (wordDelta S μ x) : L) - (wordDelta S μ x : L) ^ p := by
      have h := congrArg ((↑) : 𝒪[L] → L) (mul_piDelta (S.phi i) (wordDelta S μ x))
      simpa [wordDelta_cons] using h
    have hπL : (π : L) ≠ 0 := Subtype.coe_ne_coe.mpr hπ.ne_zero
    have h1 : MvPolynomial.eval (fun ν : ↥(subwords (i :: μ)) ↦ (wordPhi S ν.1 x : L)) P₁ =
        (S.phi i (wordDelta S μ x) : L) := by
      have he := (MvPolynomial.hom_eval₂ P (RingHom.id L) φL.toRingHom
        (fun ν : ↥(subwords μ) ↦ (wordPhi S ν.1 x : L))).symm
      rw [RingHom.comp_id] at he
      have hval : (fun ν : ↥(subwords μ) ↦ (wordPhi S (consSub i μ ν).1 x : L)) =
          fun ν : ↥(subwords μ) ↦ φL (wordPhi S ν.1 x : L) := by
        funext ν; simp [wordPhi_cons_apply, hφL]
      rw [show P₁ = MvPolynomial.rename (consSub i μ) (MvPolynomial.map φL.toRingHom P) from rfl,
        MvPolynomial.eval_rename, Function.comp_def, hval, MvPolynomial.eval_map]
      exact he.trans ((congrArg φL.toRingHom (hP x).symm).trans (hφL _))
    have h2 : MvPolynomial.eval (fun ν : ↥(subwords (i :: μ)) ↦ (wordPhi S ν.1 x : L)) P₂ =
        (wordDelta S μ x : L) ^ p := by
      simp [P₂, MvPolynomial.eval_rename, Function.comp_def, hP x]
    rw [map_mul, map_sub, MvPolynomial.eval_C, h1, h2, ← hmul, inv_mul_cancel_left₀ hπL]

end WordOperators

section EvaluationAndAnalytic

variable {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {π : 𝒪[L]}

section EvalMaps

variable (S : PiDeltaStructure p L π n) (E : Finset (Word n))

/-- The differential evaluation homomorphism `Δ_E : Γ_E →ₐ[𝒪[L]] (𝒪[L] → 𝒪[L])` sending `x_μ`
to `v ↦ δ_μ(v)`. -/
@[expose]
noncomputable def deltaEval : RestrictedIntSeries ↥E L →ₐ[𝒪[L]] (𝒪[L] → 𝒪[L]) where
  toFun G v := evalRestrictedIntSeries (fun μ : ↥E ↦ wordDelta S μ.1 v) G
  map_one' := by ext v; simp
  map_mul' G H := by ext v; simp
  map_zero' := by ext v; simp
  map_add' G H := by ext v; simp
  commutes' c := by ext v; simp

theorem deltaEval_apply (G : RestrictedIntSeries ↥E L) (v : 𝒪[L]) :
    deltaEval S E G v = evalRestrictedIntSeries (fun μ : ↥E ↦ wordDelta S μ.1 v) G := rfl
@[simp] theorem deltaEval_X_apply (μ : ↥E) (v : 𝒪[L]) :
    deltaEval S E (RestrictedIntSeries.X μ) v = wordDelta S μ.1 v := evalRestrictedIntSeries_X _ μ
@[simp] theorem deltaEval_C_apply (c v : 𝒪[L]) :
    deltaEval S E (RestrictedIntSeries.C c) v = c := evalRestrictedIntSeries_C _ c
@[simp] theorem deltaEval_monomial_apply (t : ↥E →₀ ℕ) (c v : 𝒪[L]) :
    deltaEval S E (RestrictedIntSeries.monomial t c) v =
      c * t.prod fun μ k ↦ wordDelta S μ.1 v ^ k := evalRestrictedIntSeries_monomial _ t c
@[simp] theorem deltaEval_polynomial_apply (P : MvPolynomial ↥E 𝒪[L]) (v : 𝒪[L]) :
    deltaEval S E (RestrictedIntSeries.polynomial P) v =
      MvPolynomial.eval (fun μ : ↥E ↦ wordDelta S μ.1 v) P := evalRestrictedIntSeries_polynomial _ P
theorem deltaEval_tsum (G : RestrictedIntSeries ↥E L) (v : 𝒪[L]) :
    deltaEval S E G v = ∑' t : ↥E →₀ ℕ, MvPowerSeries.coeff t (G : MvPowerSeries ↥E 𝒪[L]) *
      t.prod fun μ k ↦ wordDelta S μ.1 v ^ k := tsum_evalRestrictedIntSeries _ G

/-- The Frobenius evaluation homomorphism `Φ_E : Γ_E →ₐ[𝒪[L]] (𝒪[L] → 𝒪[L])` sending `x_μ`
to `v ↦ φ_μ(v)`. -/
@[expose]
noncomputable def phiEval : RestrictedIntSeries ↥E L →ₐ[𝒪[L]] (𝒪[L] → 𝒪[L]) where
  toFun G v := evalRestrictedIntSeries (fun μ : ↥E ↦ wordPhi S μ.1 v) G
  map_one' := by ext v; simp
  map_mul' G H := by ext v; simp
  map_zero' := by ext v; simp
  map_add' G H := by ext v; simp
  commutes' c := by ext v; simp

theorem phiEval_apply (G : RestrictedIntSeries ↥E L) (v : 𝒪[L]) :
    phiEval S E G v = evalRestrictedIntSeries (fun μ : ↥E ↦ wordPhi S μ.1 v) G := rfl
@[simp] theorem phiEval_X_apply (μ : ↥E) (v : 𝒪[L]) :
    phiEval S E (RestrictedIntSeries.X μ) v = wordPhi S μ.1 v := evalRestrictedIntSeries_X _ μ
@[simp] theorem phiEval_C_apply (c v : 𝒪[L]) :
    phiEval S E (RestrictedIntSeries.C c) v = c := evalRestrictedIntSeries_C _ c
@[simp] theorem phiEval_monomial_apply (t : ↥E →₀ ℕ) (c v : 𝒪[L]) :
    phiEval S E (RestrictedIntSeries.monomial t c) v =
      c * t.prod fun μ k ↦ wordPhi S μ.1 v ^ k := evalRestrictedIntSeries_monomial _ t c
@[simp] theorem phiEval_polynomial_apply (P : MvPolynomial ↥E 𝒪[L]) (v : 𝒪[L]) :
    phiEval S E (RestrictedIntSeries.polynomial P) v =
      MvPolynomial.eval (fun μ : ↥E ↦ wordPhi S μ.1 v) P := evalRestrictedIntSeries_polynomial _ P
theorem phiEval_tsum (G : RestrictedIntSeries ↥E L) (v : 𝒪[L]) :
    phiEval S E G v = ∑' t : ↥E →₀ ℕ, MvPowerSeries.coeff t (G : MvPowerSeries ↥E 𝒪[L]) *
      t.prod fun μ k ↦ wordPhi S μ.1 v ^ k := tsum_evalRestrictedIntSeries _ G
theorem integerNorm_phiEval_le (G : RestrictedIntSeries ↥E L) (v : 𝒪[L]) :
    integerNorm (phiEval S E G v) ≤ ‖G‖ := integerNorm_evalRestrictedIntSeries_le _ G

@[simp] theorem phiEval_translateRestrictedIntSeries (F : RestrictedIntSeries ↥E L)
    (u u' : 𝒪[L]) :
    phiEval S E (translateRestrictedIntSeries (fun μ : ↥E ↦ wordPhi S μ.1 u') F) u =
      phiEval S E F (u + u') := by
  rw [phiEval_apply, phiEval_apply, evalRestrictedIntSeries_translateRestrictedIntSeries]
  exact congrArg (fun a ↦ evalRestrictedIntSeries a F)
    (funext fun μ ↦ (map_add (wordPhi S μ.1) u u').symm)

end EvalMaps

/-- A function `f : 𝒪[L] → 𝒪[L]` is an arithmetic partial differential operator of order at most
`r` if it equals `Δ(G)` for some `G ∈ Γ_{wordsLe n r}`. -/
def IsPartialDiffOp (S : PiDeltaStructure p L π n) (r : ℕ) (f : 𝒪[L] → 𝒪[L]) : Prop :=
  ∃ G : RestrictedIntSeries ↥(wordsLe n r) L, deltaEval S (wordsLe n r) G = f

theorem isPartialDiffOp_iff (S : PiDeltaStructure p L π n) (r : ℕ) (f : 𝒪[L] → 𝒪[L]) :
    IsPartialDiffOp S r f ↔
      ∃ G : RestrictedIntSeries ↥(wordsLe n r) L, deltaEval S (wordsLe n r) G = f := Iff.rfl

/-- The `𝒪[L]`-subalgebra of arithmetic partial differential operators of order at most `r`. -/
@[expose]
noncomputable def partialDiffOpSubalgebra (S : PiDeltaStructure p L π n) (r : ℕ) :
    Subalgebra 𝒪[L] (𝒪[L] → 𝒪[L]) := (deltaEval S (wordsLe n r)).range

theorem isPartialDiffOp_iff_mem_subalgebra (S : PiDeltaStructure p L π n) (r : ℕ)
    (f : 𝒪[L] → 𝒪[L]) : IsPartialDiffOp S r f ↔ f ∈ partialDiffOpSubalgebra S r := Iff.rfl
theorem IsPartialDiffOp.zero (S : PiDeltaStructure p L π n) (r : ℕ) : IsPartialDiffOp S r 0 :=
  (partialDiffOpSubalgebra S r).zero_mem
theorem IsPartialDiffOp.one (S : PiDeltaStructure p L π n) (r : ℕ) : IsPartialDiffOp S r 1 :=
  (partialDiffOpSubalgebra S r).one_mem
theorem IsPartialDiffOp.const (S : PiDeltaStructure p L π n) (r : ℕ) (c : 𝒪[L]) :
    IsPartialDiffOp S r (fun _ ↦ c) := ⟨RestrictedIntSeries.C c, by ext v; simp⟩

section DiffClosure

variable {S : PiDeltaStructure p L π n} {r : ℕ} {f g : 𝒪[L] → 𝒪[L]}

theorem IsPartialDiffOp.add (hf : IsPartialDiffOp S r f) (hg : IsPartialDiffOp S r g) :
    IsPartialDiffOp S r (f + g) := (partialDiffOpSubalgebra S r).add_mem hf hg
theorem IsPartialDiffOp.sub (hf : IsPartialDiffOp S r f) (hg : IsPartialDiffOp S r g) :
    IsPartialDiffOp S r (f - g) := (partialDiffOpSubalgebra S r).sub_mem hf hg
theorem IsPartialDiffOp.mul (hf : IsPartialDiffOp S r f) (hg : IsPartialDiffOp S r g) :
    IsPartialDiffOp S r (f * g) := (partialDiffOpSubalgebra S r).mul_mem hf hg
theorem IsPartialDiffOp.smul (c : 𝒪[L]) (hf : IsPartialDiffOp S r f) :
    IsPartialDiffOp S r (c • f) := (partialDiffOpSubalgebra S r).smul_mem hf c

end DiffClosure

/-- A function `f : 𝒪[L] → 𝒪[L]` is analytic at `a` of level `r` if `f(a + π^r u) = Φ(F)(u)`
for some `F ∈ Γ_{wordsLe n r}`. -/
def IsAnalyticAt (S : PiDeltaStructure p L π n) (r : ℕ) (a : 𝒪[L]) (f : 𝒪[L] → 𝒪[L]) : Prop :=
  ∃ F : RestrictedIntSeries ↥(wordsLe n r) L,
    ∀ u : 𝒪[L], f (a + π ^ r * u) = phiEval S (wordsLe n r) F u

theorem isAnalyticAt_iff (S : PiDeltaStructure p L π n) (r : ℕ) (a : 𝒪[L]) (f : 𝒪[L] → 𝒪[L]) :
    IsAnalyticAt S r a f ↔
      ∃ F : RestrictedIntSeries ↥(wordsLe n r) L,
        ∀ u : 𝒪[L], f (a + π ^ r * u) = phiEval S (wordsLe n r) F u := Iff.rfl

/-- Ball-center invariance: analyticity of level `r` at `a` implies analyticity of level `r` at
every point `a' = a + π^r u'` in the same ball. -/
theorem IsAnalyticAt.of_mem_ball {S : PiDeltaStructure p L π n} {r : ℕ} {a a' u' : 𝒪[L]}
    {f : 𝒪[L] → 𝒪[L]} (hf : IsAnalyticAt S r a f) (ha' : a' = a + π ^ r * u') :
    IsAnalyticAt S r a' f := by
  rcases hf with ⟨F, hF⟩
  refine ⟨translateRestrictedIntSeries (fun μ : ↥(wordsLe n r) ↦ wordPhi S μ.1 u') F, fun u ↦ ?_⟩
  rw [ha', phiEval_translateRestrictedIntSeries, ← hF (u + u')]; congr 1; ring

theorem IsAnalyticAt.of_pow_dvd {S : PiDeltaStructure p L π n} {r : ℕ} {a a' : 𝒪[L]}
    {f : 𝒪[L] → 𝒪[L]} (hf : IsAnalyticAt S r a f) (hdvd : π ^ r ∣ a' - a) :
    IsAnalyticAt S r a' f := by
  obtain ⟨u', hu'⟩ := hdvd; exact hf.of_mem_ball (eq_add_of_sub_eq' hu')

theorem IsAnalyticAt.iff_of_sub_eq_mul {S : PiDeltaStructure p L π n} {r : ℕ} {a a' u' : 𝒪[L]}
    {f : 𝒪[L] → 𝒪[L]} (h : a' - a = π ^ r * u') :
    IsAnalyticAt S r a f ↔ IsAnalyticAt S r a' f :=
  ⟨fun hf ↦ hf.of_mem_ball (eq_add_of_sub_eq' h),
   fun hf ↦ hf.of_mem_ball (u' := -u') (by rw [mul_neg, ← h]; ring)⟩

/-- Monotonicity of local analyticity with respect to the level `r ≤ r'`. -/
theorem IsAnalyticAt.mono {S : PiDeltaStructure p L π n} {r r' : ℕ} (hrr' : r ≤ r')
    {a : 𝒪[L]} {f : 𝒪[L] → 𝒪[L]} (hf : IsAnalyticAt S r a f) : IsAnalyticAt S r' a f := by
  rcases hf with ⟨F, hF⟩
  let g : ↥(wordsLe n r) → RestrictedIntSeries ↥(wordsLe n r') L :=
    fun μ ↦ wordPhi S μ.1 (π ^ (r' - r)) • RestrictedIntSeries.X ⟨μ.1, wordsLe_mono hrr' μ.2⟩
  refine ⟨substRestrictedIntSeries g F, fun u ↦ ?_⟩
  have hmul : π ^ r' * u = π ^ r * (π ^ (r' - r) * u) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hrr']
  rw [hmul, hF (π ^ (r' - r) * u), phiEval_apply, phiEval_apply,
    evalRestrictedIntSeries_substRestrictedIntSeries]
  refine congrArg (fun a ↦ evalRestrictedIntSeries a F) (funext fun μ ↦ ?_)
  simp only [g, map_smul, evalRestrictedIntSeries_X, smul_eq_mul, ← map_mul (wordPhi S μ.1)]

/-- A function `f : 𝒪[L] → 𝒪[L]` is analytic of level `r` if it is analytic of level `r` at
every point of `𝒪[L]`. -/
def IsAnalyticLevel (S : PiDeltaStructure p L π n) (r : ℕ) (f : 𝒪[L] → 𝒪[L]) : Prop :=
  ∀ a : 𝒪[L], IsAnalyticAt S r a f

theorem isAnalyticLevel_iff (S : PiDeltaStructure p L π n) (r : ℕ) (f : 𝒪[L] → 𝒪[L]) :
    IsAnalyticLevel S r f ↔ ∀ a : 𝒪[L], IsAnalyticAt S r a f := Iff.rfl
theorem IsAnalyticLevel.mono {S : PiDeltaStructure p L π n} {r r' : ℕ} (hrr' : r ≤ r')
    {f : 𝒪[L] → 𝒪[L]} (hf : IsAnalyticLevel S r f) : IsAnalyticLevel S r' f :=
  fun a ↦ (hf a).mono hrr'
theorem IsAnalyticLevel.zero (S : PiDeltaStructure p L π n) (r : ℕ) : IsAnalyticLevel S r 0 :=
  fun _ ↦ ⟨0, fun _ ↦ by simp⟩
theorem IsAnalyticLevel.one (S : PiDeltaStructure p L π n) (r : ℕ) : IsAnalyticLevel S r 1 :=
  fun _ ↦ ⟨1, fun _ ↦ by simp⟩
theorem IsAnalyticLevel.const (S : PiDeltaStructure p L π n) (r : ℕ) (c : 𝒪[L]) :
    IsAnalyticLevel S r (fun _ ↦ c) := fun _ ↦ ⟨RestrictedIntSeries.C c, fun _ ↦ by simp⟩

section AnalyticClosure

variable {S : PiDeltaStructure p L π n} {r : ℕ} {f g : 𝒪[L] → 𝒪[L]}

theorem IsAnalyticLevel.add (hf : IsAnalyticLevel S r f) (hg : IsAnalyticLevel S r g) :
    IsAnalyticLevel S r (f + g) := fun a ↦ by
  obtain ⟨F, hF⟩ := hf a; obtain ⟨G, hG⟩ := hg a; exact ⟨F + G, fun u ↦ by simp [hF u, hG u]⟩
theorem IsAnalyticLevel.mul (hf : IsAnalyticLevel S r f) (hg : IsAnalyticLevel S r g) :
    IsAnalyticLevel S r (f * g) := fun a ↦ by
  obtain ⟨F, hF⟩ := hf a; obtain ⟨G, hG⟩ := hg a; exact ⟨F * G, fun u ↦ by simp [hF u, hG u]⟩
theorem IsAnalyticLevel.smul (c : 𝒪[L]) (hf : IsAnalyticLevel S r f) :
    IsAnalyticLevel S r (c • f) := fun a ↦ by
  obtain ⟨F, hF⟩ := hf a; exact ⟨c • F, fun u ↦ by simp [hF u]⟩

end AnalyticClosure

/-- A collection of centers `𝒜 ⊆ 𝒪[L]` covers `𝒪[L]` by disjoint balls of radius `|π|^r` when
every `v : 𝒪[L]` has a unique decomposition `v = a + π^r u` with `a ∈ 𝒜` and `u : 𝒪[L]`. -/
def IsBallCover (π : 𝒪[L]) (r : ℕ) (𝒜 : Set 𝒪[L]) : Prop :=
  ∀ v : 𝒪[L], ∃! dec : ↥𝒜 × 𝒪[L], v = dec.1.1 + π ^ r * dec.2

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
theorem IsBallCover.exists {r : ℕ} {𝒜 : Set 𝒪[L]} (h𝒜 : IsBallCover π r 𝒜) (v : 𝒪[L]) :
    ∃ dec : ↥𝒜 × 𝒪[L], v = dec.1.1 + π ^ r * dec.2 := (h𝒜 v).exists
omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
theorem IsBallCover.unique {r : ℕ} {𝒜 : Set 𝒪[L]} (h𝒜 : IsBallCover π r 𝒜) {v : 𝒪[L]}
    {d₁ d₂ : ↥𝒜 × 𝒪[L]} (h₁ : v = d₁.1.1 + π ^ r * d₁.2) (h₂ : v = d₂.1.1 + π ^ r * d₂.2) :
    d₁ = d₂ := (h𝒜 v).unique h₁ h₂
omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
theorem exists_isBallCover (hπ : Irreducible π) (r : ℕ) :
    ∃ 𝒜 : Set 𝒪[L], IsBallCover π r 𝒜 := by
  let I : Ideal 𝒪[L] := Ideal.span {π ^ r}
  let 𝒜 : Set 𝒪[L] := Set.range (Quotient.out : (𝒪[L] ⧸ I) → 𝒪[L])
  refine ⟨𝒜, fun v ↦ ?_⟩
  let q : 𝒪[L] ⧸ I := Ideal.Quotient.mk I v
  have hdiff : v - q.out ∈ I := by
    have hqout : Ideal.Quotient.mk I q.out = q := Quotient.out_eq q
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hqout, sub_self]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hdiff
  refine ⟨⟨⟨q.out, Set.mem_range_self q⟩, u⟩, eq_add_of_sub_eq' hu, ?_⟩
  rintro ⟨⟨_, ha'⟩, u'⟩ hEq; obtain ⟨q', rfl⟩ := ha'
  have hsub : v - q'.out = π ^ r * u' := sub_eq_iff_eq_add'.mpr hEq
  have hq : q' = q := by
    have hqout' : Ideal.Quotient.mk I q'.out = q' := Quotient.out_eq q'
    have h0 : Ideal.Quotient.mk I (v - q'.out) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨u', hsub⟩)
    rw [map_sub, sub_eq_zero, hqout'] at h0; exact h0.symm
  subst hq
  exact Prod.ext (Subtype.ext rfl)
    (mul_left_cancel₀ (pow_ne_zero r hπ.ne_zero) (by rw [← hsub, ← hu]))

section BallEval
variable (S : PiDeltaStructure p L π n) {r : ℕ} {𝒜 : Set 𝒪[L]} (h𝒜 : IsBallCover π r 𝒜)
include h𝒜

/-- The piecewise evaluation map `Φ_E^{⊕ 𝒜} : (↥𝒜 → Γ_E) →ₐ[𝒪[L]] (𝒪[L] → 𝒪[L])` relative to a
ball cover `𝒜`. -/
@[expose] noncomputable def phiBallEval (E : Finset (Word n)) :
    (↥𝒜 → RestrictedIntSeries ↥E L) →ₐ[𝒪[L]] (𝒪[L] → 𝒪[L]) where
  toFun F v := let dec := Classical.choose (h𝒜.exists v); phiEval S E (F dec.1) dec.2
  map_one' := by ext v; simp
  map_mul' F G := by ext v; simp
  map_zero' := by ext v; simp
  map_add' F G := by ext v; simp
  commutes' c := by ext v; simp

theorem phiBallEval_apply (E : Finset (Word n)) (F : ↥𝒜 → RestrictedIntSeries ↥E L)
    (v : 𝒪[L]) : phiBallEval S h𝒜 E F v =
      phiEval S E (F (Classical.choose (h𝒜.exists v)).1) (Classical.choose (h𝒜.exists v)).2 := rfl

theorem phiBallEval_apply_add (E : Finset (Word n)) (F : ↥𝒜 → RestrictedIntSeries ↥E L)
    (a : ↥𝒜) (u : 𝒪[L]) : phiBallEval S h𝒜 E F (a.1 + π ^ r * u) = phiEval S E (F a) u := by
  rw [phiBallEval_apply]
  have hdec : Classical.choose (h𝒜.exists (a.1 + π ^ r * u)) = (a, u) :=
    h𝒜.unique (Classical.choose_spec (h𝒜.exists (a.1 + π ^ r * u))) rfl
  rw [hdec]

theorem isAnalyticLevel_iff_forall_mem_cover (f : 𝒪[L] → 𝒪[L]) :
    IsAnalyticLevel S r f ↔ ∀ a ∈ 𝒜, IsAnalyticAt S r a f := by
  refine ⟨fun hf a _ ↦ hf a, fun hf b ↦ ?_⟩
  obtain ⟨⟨a, u'⟩, hb⟩ := h𝒜.exists b; exact (hf a.1 a.2).of_mem_ball hb

theorem isAnalyticLevel_iff_mem_range_phiBallEval (f : 𝒪[L] → 𝒪[L]) :
    IsAnalyticLevel S r f ↔ f ∈ Set.range (phiBallEval S h𝒜 (wordsLe n r)) := by
  classical
  constructor
  · intro hf; choose F hF using fun a : ↥𝒜 ↦ hf a.1
    refine ⟨F, funext fun v ↦ ?_⟩; obtain ⟨⟨a, u⟩, hv⟩ := h𝒜.exists v
    rw [hv, phiBallEval_apply_add, hF a u]
  · rintro ⟨F, rfl⟩; rw [isAnalyticLevel_iff_forall_mem_cover S h𝒜]
    exact fun a ha ↦ ⟨F ⟨a, ha⟩, fun u ↦ phiBallEval_apply_add S h𝒜 (wordsLe n r) F ⟨a, ha⟩ u⟩
end BallEval

end EvaluationAndAnalytic

section Examples

section PadicLegendre

variable (p : ℕ) [hp : Fact p.Prime]

/-- Canonical residue reduction `𝒪[ℚ_[p]] →+* ZMod p`. -/
@[expose]
noncomputable def padicResidue : 𝒪[ℚ_[p]] →+* ZMod p :=
  PadicInt.toZMod.comp (Padic.integerRingEquiv p).toRingHom

theorem padicResidue_apply (a : 𝒪[ℚ_[p]]) :
    padicResidue p a = PadicInt.toZMod (Padic.integerRingEquiv p a) := rfl

theorem padicResidue_prime : padicResidue p (p : 𝒪[ℚ_[p]]) = 0 := by
  simp [padicResidue, map_natCast]

theorem padicResidue_eq_zero_iff_dvd (a : 𝒪[ℚ_[p]]) :
    padicResidue p a = 0 ↔ (p : 𝒪[ℚ_[p]]) ∣ a := by
  rw [padicResidue, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    PadicInt.toZMod_eq_zero_iff_dvd]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨(Padic.integerRingEquiv p).symm c, ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨Padic.integerRingEquiv p c, ?_⟩⟩
  · apply (Padic.integerRingEquiv p).injective; simpa [map_mul, map_natCast] using hc
  · simpa [map_mul, map_natCast] using congrArg (Padic.integerRingEquiv p) hc

/-- The Legendre symbol of `a ∈ 𝒪[ℚ_[p]]`, lifted to `𝒪[ℚ_[p]]`. -/
@[expose]
noncomputable def padicLegendre (a : 𝒪[ℚ_[p]]) : 𝒪[ℚ_[p]] :=
  (legendreSym p ((padicResidue p a).val : ℤ) : 𝒪[ℚ_[p]])

theorem padicLegendre_def (a : 𝒪[ℚ_[p]]) :
    padicLegendre p a = (legendreSym p ((padicResidue p a).val : ℤ) : 𝒪[ℚ_[p]]) := rfl

theorem prime_dvd_padicLegendre_sub_pow (a : 𝒪[ℚ_[p]]) :
    (p : 𝒪[ℚ_[p]]) ∣ padicLegendre p a - a ^ (p / 2) := by
  rw [← padicResidue_eq_zero_iff_dvd, map_sub, sub_eq_zero, padicLegendre, map_intCast,
    legendreSym.eq_pow, Int.cast_natCast, ZMod.natCast_zmod_val, map_pow]

theorem padicLegendre_add_prime_mul (a u : 𝒪[ℚ_[p]]) :
    padicLegendre p (a + (p : 𝒪[ℚ_[p]]) * u) = padicLegendre p a := by
  have hres : padicResidue p (a + (p : 𝒪[ℚ_[p]]) * u) = padicResidue p a := by
    rw [map_add, map_mul, padicResidue_prime, zero_mul, add_zero]
  simp only [padicLegendre, hres]

theorem padicLegendre_mul (a b : 𝒪[ℚ_[p]]) :
    padicLegendre p (a * b) = padicLegendre p a * padicLegendre p b := by
  simp only [padicLegendre, ← Int.cast_mul]; congr 1
  rw [← legendreSym.mul, legendreSym.mod p ((padicResidue p (a * b)).val : ℤ),
    legendreSym.mod p (((padicResidue p a).val : ℤ) * ((padicResidue p b).val : ℤ))]
  have hmod : ((padicResidue p (a * b)).val : ℤ) % p =
      (((padicResidue p a).val : ℤ) * ((padicResidue p b).val : ℤ)) % p := by
    rw [← ZMod.intCast_eq_intCast_iff']; push_cast; simp [map_mul]
  rw [hmod]

theorem padicLegendre_range (a : 𝒪[ℚ_[p]]) :
    padicLegendre p a = 0 ∨ padicLegendre p a = 1 ∨ padicLegendre p a = -1 := by
  by_cases ha : padicResidue p a = 0
  · left; simp [padicLegendre, ha]
  · right
    have ha' : (((padicResidue p a).val : ℤ) : ZMod p) ≠ 0 := by
      simpa [ZMod.natCast_zmod_val] using ha
    rcases legendreSym.eq_one_or_neg_one p ha' with h | h
    · left; rw [padicLegendre, h, Int.cast_one]
    · right; rw [padicLegendre, h, Int.cast_neg, Int.cast_one]

end PadicLegendre

theorem prime_dvd_padicLegendre_sub_pow_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (a : 𝒪[ℚ_[p]]) : (p : 𝒪[ℚ_[p]]) ∣ padicLegendre p a - a ^ ((p - 1) / 2) := by
  have hdiv : (p - 1) / 2 = p / 2 := by obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2; omega
  rw [hdiv]; exact prime_dvd_padicLegendre_sub_pow p a

/-- For any `π`-derivation structure on `𝒪[ℚ_[p]]` with `π = p`, the Legendre symbol is analytic
of level `1`. -/
theorem padicLegendre_isAnalyticLevel_one {p n : ℕ} [Fact p.Prime]
    (S : PiDeltaStructure p ℚ_[p] (p : 𝒪[ℚ_[p]]) n) :
    IsAnalyticLevel S 1 (padicLegendre p) := fun a ↦
  ⟨RestrictedIntSeries.C (padicLegendre p a), fun u ↦ by
    rw [pow_one, padicLegendre_add_prime_mul, phiEval_C_apply]⟩

section CommutatorExample

variable {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {π : 𝒪[L]}

/-- The restricted power series `F_0 = ∑_{k ≥ 0} π^k (x_{i₁i₂} - x_{i₂i₁})^k` for `r ≥ 2`. -/
@[expose]
noncomputable def commutatorSeries (π : 𝒪[L]) {n r : ℕ} (hr : 2 ≤ r) (i₁ i₂ : Fin n) :
    RestrictedIntSeries ↥(wordsLe n r) L :=
  let w₁₂ : ↥(wordsLe n r) := ⟨[i₁, i₂], mem_wordsLe.mpr (by simpa using hr)⟩
  let w₂₁ : ↥(wordsLe n r) := ⟨[i₂, i₁], mem_wordsLe.mpr (by simpa using hr)⟩
  ∑' k : ℕ, RestrictedIntSeries.C (π ^ k) *
    (RestrictedIntSeries.X w₁₂ - RestrictedIntSeries.X w₂₁) ^ k

theorem summable_commutatorSeries (hπ : Irreducible π) {n r : ℕ} (hr : 2 ≤ r) (i₁ i₂ : Fin n) :
    Summable fun k : ℕ ↦ RestrictedIntSeries.C (π ^ k) *
      (RestrictedIntSeries.X (⟨[i₁, i₂], mem_wordsLe.mpr (by simpa using hr)⟩ :
          ↥(wordsLe n r)) -
        RestrictedIntSeries.X ⟨[i₂, i₁], mem_wordsLe.mpr (by simpa using hr)⟩) ^ k := by
  refine summable_restrictedIntSeries_of_tendsto_pow_dvd hπ tendsto_id fun k t ↦ ?_
  rw [Subring.coe_mul, RestrictedIntSeries.val_C, MvPowerSeries.coeff_C_mul]
  exact dvd_mul_right _ _

theorem phiEval_commutatorSeries (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    {r : ℕ} (hr : 2 ≤ r) (i₁ i₂ : Fin n) (u : 𝒪[L]) :
    phiEval S (wordsLe n r) (commutatorSeries π hr i₁ i₂) u =
      ∑' k : ℕ, π ^ k * (S.phi i₁ (S.phi i₂ u) - S.phi i₂ (S.phi i₁ u)) ^ k := by
  have hs := summable_commutatorSeries hπ hr i₁ i₂
  let f : RestrictedIntSeries ↥(wordsLe n r) L →+ 𝒪[L] :=
    (evalRestrictedIntSeries (fun μ : ↥(wordsLe n r) ↦ wordPhi S μ.1 u)).toAddMonoidHom
  have hsum := hs.hasSum.map f (continuous_evalRestrictedIntSeries _)
  have hterm : (⇑f ∘ fun k : ℕ ↦ RestrictedIntSeries.C (π ^ k) *
      (RestrictedIntSeries.X (⟨[i₁, i₂], mem_wordsLe.mpr (by simpa using hr)⟩ :
          ↥(wordsLe n r)) -
        RestrictedIntSeries.X ⟨[i₂, i₁], mem_wordsLe.mpr (by simpa using hr)⟩) ^ k) =
      (fun k : ℕ ↦ π ^ k * (S.phi i₁ (S.phi i₂ u) - S.phi i₂ (S.phi i₁ u)) ^ k) := by
    funext k; change phiEval S (wordsLe n r) _ u = _; simp [wordPhi_cons_apply]
  rw [hterm] at hsum; exact hsum.tsum_eq.symm

/-- Extension by zero to balls disjoint from `π^r 𝒪[L]` of the commutator series evaluation
`π^r u ↦ ∑_{k ≥ 0} π^k (φ_{i₁}(φ_{i₂}(u)) - φ_{i₂}(φ_{i₁}(u)))^k`. -/
@[expose]
noncomputable def commutatorFn (S : PiDeltaStructure p L π n) (r : ℕ) (i₁ i₂ : Fin n)
    (v : 𝒪[L]) : 𝒪[L] := by
  classical
  exact if hv : π ^ r ∣ v then
    ∑' k : ℕ, π ^ k * (S.phi i₁ (S.phi i₂ (Classical.choose hv)) -
      S.phi i₂ (S.phi i₁ (Classical.choose hv))) ^ k
  else 0

omit [IsNonarchimedeanLocalField L] in
theorem commutatorFn_apply_mul (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (r : ℕ) (i₁ i₂ : Fin n) (u : 𝒪[L]) :
    commutatorFn S r i₁ i₂ (π ^ r * u) =
      ∑' k : ℕ, π ^ k * (S.phi i₁ (S.phi i₂ u) - S.phi i₂ (S.phi i₁ u)) ^ k := by
  classical
  rw [commutatorFn]; split_ifs with hv
  · have hu : Classical.choose hv = u :=
      mul_left_cancel₀ (pow_ne_zero r hπ.ne_zero) (Classical.choose_spec hv).symm
    rw [hu]
  · exact absurd ⟨u, rfl⟩ hv

omit [IsNonarchimedeanLocalField L] in
theorem commutatorFn_apply_of_not_dvd (S : PiDeltaStructure p L π n) {r : ℕ}
    (i₁ i₂ : Fin n) {v : 𝒪[L]} (hv : ¬ π ^ r ∣ v) : commutatorFn S r i₁ i₂ v = 0 := by
  classical
  rw [commutatorFn]; split_ifs with h
  · exact absurd h hv
  · rfl

theorem commutatorFn_isAnalyticAt_zero (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    {r : ℕ} (hr : 2 ≤ r) (i₁ i₂ : Fin n) :
    IsAnalyticAt S r 0 (commutatorFn S r i₁ i₂) := by
  refine ⟨commutatorSeries π hr i₁ i₂, fun u ↦ ?_⟩
  rw [zero_add, commutatorFn_apply_mul hπ, phiEval_commutatorSeries hπ S hr]

theorem commutatorFn_isAnalyticLevel (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    {r : ℕ} (hr : 2 ≤ r) (i₁ i₂ : Fin n) :
    IsAnalyticLevel S r (commutatorFn S r i₁ i₂) := by
  have h0 := commutatorFn_isAnalyticAt_zero hπ S hr i₁ i₂
  intro a; by_cases ha : π ^ r ∣ a
  · exact h0.of_pow_dvd (by simpa using ha)
  · refine ⟨0, fun u ↦ ?_⟩
    have hnot : ¬ π ^ r ∣ a + π ^ r * u := fun h ↦
      ha (by simpa using dvd_sub h (dvd_mul_right (π ^ r) u))
    rw [commutatorFn_apply_of_not_dvd S i₁ i₂ hnot, map_zero]; rfl

end CommutatorExample

end Examples

section QuotientAlgebraMap

variable {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] {π : 𝒪[L]}

/-- Two words `μ, ν` are equivalent with respect to `S` when `φ_μ = φ_ν`. -/
def wordEquiv (S : PiDeltaStructure p L π n) (μ ν : Word n) : Prop := wordPhi S μ = wordPhi S ν

theorem wordEquiv_iff (S : PiDeltaStructure p L π n) (μ ν : Word n) :
    wordEquiv S μ ν ↔ wordPhi S μ = wordPhi S ν := Iff.rfl

theorem wordEquiv_refl (S : PiDeltaStructure p L π n) (μ : Word n) : wordEquiv S μ μ := by rfl
theorem wordEquiv_symm {S : PiDeltaStructure p L π n} {μ ν : Word n} (h : wordEquiv S μ ν) :
    wordEquiv S ν μ := h.symm
theorem wordEquiv_trans {S : PiDeltaStructure p L π n} {μ ν σ : Word n}
    (h₁ : wordEquiv S μ ν) (h₂ : wordEquiv S ν σ) : wordEquiv S μ σ := h₁.trans h₂

/-- A finite set `E ⊆ wordsLe n r` is a complete set of representatives for `wordEquiv S` on
`wordsLe n r` when every `μ ∈ wordsLe n r` is equivalent to a unique `η ∈ E`. -/
def IsWordRepSet (S : PiDeltaStructure p L π n) (r : ℕ) (E : Finset (Word n)) : Prop :=
  E ⊆ wordsLe n r ∧ ∀ μ ∈ wordsLe n r, ∃! η ∈ E, wordEquiv S μ η

theorem isWordRepSet_iff (S : PiDeltaStructure p L π n) (r : ℕ) (E : Finset (Word n)) :
    IsWordRepSet S r E ↔ E ⊆ wordsLe n r ∧ ∀ μ ∈ wordsLe n r, ∃! η ∈ E, wordEquiv S μ η := Iff.rfl

theorem IsWordRepSet.subset {S : PiDeltaStructure p L π n} {r : ℕ} {E : Finset (Word n)}
    (hE : IsWordRepSet S r E) : E ⊆ wordsLe n r := hE.1
theorem IsWordRepSet.existsUnique {S : PiDeltaStructure p L π n} {r : ℕ} {E : Finset (Word n)}
    (hE : IsWordRepSet S r E) {μ : Word n} (hμ : μ ∈ wordsLe n r) :
    ∃! η ∈ E, wordEquiv S μ η := hE.2 μ hμ

theorem exists_isWordRepSet (S : PiDeltaStructure p L π n) (r : ℕ) :
    ∃ E : Finset (Word n), IsWordRepSet S r E := by
  classical
  let s : Setoid ↥(wordsLe n r) := Setoid.ker fun μ : ↥(wordsLe n r) ↦ wordPhi S μ.1
  have : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
  let E : Finset (Word n) := Finset.univ.image fun q : Quotient s ↦ q.out.1
  refine ⟨E, fun w hw ↦ ?_, fun μ hμ ↦ ?_⟩
  · rcases Finset.mem_image.mp hw with ⟨q, _, rfl⟩; exact q.out.2
  · let q : Quotient s := Quotient.mk s ⟨μ, hμ⟩
    refine ⟨q.out.1, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩, ?_⟩
    · exact (Quotient.exact (Quotient.out_eq q).symm : wordEquiv S μ q.out.1)
    · rintro η ⟨hηE, hEq⟩
      rcases Finset.mem_image.mp hηE with ⟨q', _, rfl⟩
      have hrel : s.r q.out q'.out :=
        (Quotient.exact (Quotient.out_eq q).symm : wordPhi S μ = wordPhi S q.out.1).symm.trans hEq
      have hq : q = q' := by
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']; exact Quotient.sound hrel
      rw [hq]

section RepOps
variable {S : PiDeltaStructure p L π n} {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E)

/-- The unique representative `η ∈ E` equivalent to `μ ∈ wordsLe n r`. -/
@[expose] noncomputable def wordRep (μ : ↥(wordsLe n r)) : ↥E :=
  ⟨Classical.choose (hE.existsUnique μ.2).exists,
    (Classical.choose_spec (hE.existsUnique μ.2).exists).1⟩
theorem wordRep_spec (μ : ↥(wordsLe n r)) : wordEquiv S μ.1 (wordRep hE μ).1 :=
  (Classical.choose_spec (hE.existsUnique μ.2).exists).2
theorem wordRep_eq_iff {μ : ↥(wordsLe n r)} {η : ↥E} :
    wordRep hE μ = η ↔ wordEquiv S μ.1 η.1 := by
  refine ⟨fun h ↦ h ▸ wordRep_spec hE μ, fun h ↦ Subtype.ext ?_⟩
  exact (hE.existsUnique μ.2).unique ⟨(wordRep hE μ).2, wordRep_spec hE μ⟩ ⟨η.2, h⟩
@[simp] theorem wordRep_incl (η : ↥E) : wordRep hE ⟨η.1, hE.subset η.2⟩ = η :=
  (wordRep_eq_iff hE).mpr (wordEquiv_refl S η.1)
end RepOps

section CE
variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]
variable (S : PiDeltaStructure p L π n) {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E)

/-- The surjective `𝒪[L]`-algebra homomorphism `ℰ : Γ_{wordsLe n r} →ₐ[𝒪[L]] Γ_E` sending
`x_μ` to `x_η` for the unique representative `η ∈ E` with `φ_μ = φ_η`. -/
@[expose] noncomputable def cE :
    RestrictedIntSeries ↥(wordsLe n r) L →ₐ[𝒪[L]] RestrictedIntSeries ↥E L :=
  restrictedIntSeriesRename (wordRep hE)
@[simp] theorem cE_X (μ : ↥(wordsLe n r)) :
    cE S hE (RestrictedIntSeries.X μ) = RestrictedIntSeries.X (wordRep hE μ) :=
  restrictedIntSeriesRename_X (wordRep hE) μ
theorem cE_C (c : 𝒪[L]) : cE S hE (RestrictedIntSeries.C c) = RestrictedIntSeries.C c :=
  restrictedIntSeriesRename_algebraMap (wordRep hE) c
@[simp] theorem cE_monomial (t : ↥(wordsLe n r) →₀ ℕ) (c : 𝒪[L]) :
    cE S hE (RestrictedIntSeries.monomial t c) =
      RestrictedIntSeries.monomial (t.mapDomain (wordRep hE)) c :=
  restrictedIntSeriesRename_monomial (wordRep hE) t c
theorem norm_cE_le (G : RestrictedIntSeries ↥(wordsLe n r) L) : ‖cE S hE G‖ ≤ ‖G‖ :=
  norm_restrictedIntSeriesRename_le (wordRep hE) G
@[continuity] theorem continuous_cE : Continuous (cE S hE) :=
  continuous_restrictedIntSeriesRename (wordRep hE)

/-- `Φ_E ∘ ℰ = Φ`: quotienting words with identical Frobenius actions preserves `Phi`-evaluation. -/
theorem phiEval_comp_cE (G : RestrictedIntSeries ↥(wordsLe n r) L) (v : 𝒪[L]) :
    phiEval S E (cE S hE G) v = phiEval S (wordsLe n r) G v := by
  rw [phiEval_apply, phiEval_apply, cE, evalRestrictedIntSeries_restrictedIntSeriesRename]
  refine congrArg (fun a ↦ evalRestrictedIntSeries a G) (funext fun μ ↦ ?_)
  exact congrArg (fun φ : 𝒪[L] ≃+* 𝒪[L] ↦ φ v) (wordRep_spec hE μ).symm

theorem cE_comp_incl (F : RestrictedIntSeries ↥E L) :
    cE S hE (restrictedIntSeriesRename (fun η : ↥E ↦ ⟨η.1, hE.subset η.2⟩) F) = F := by
  have hcomp :
      (cE S hE).comp (restrictedIntSeriesRename (fun η : ↥E ↦ ⟨η.1, hE.subset η.2⟩)) =
        AlgHom.id 𝒪[L] (RestrictedIntSeries ↥E L) := by
    rw [← substRestrictedIntSeries_self (σ := ↥E) (L := L)]
    exact eq_substRestrictedIntSeries _ _
      ((continuous_cE S hE).comp (continuous_restrictedIntSeriesRename _))
      fun η ↦ by simp [restrictedIntSeriesRename_X, cE_X, wordRep_incl]
  exact DFunLike.congr_fun hcomp F

theorem cE_surjective : Function.Surjective (cE S hE) := fun F ↦ ⟨_, cE_comp_incl S hE F⟩
end CE

theorem phiBallEval_comp_cE [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (S : PiDeltaStructure p L π n) {r : ℕ} {𝒜 : Set 𝒪[L]} (h𝒜 : IsBallCover π r 𝒜)
    {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (F : ↥𝒜 → RestrictedIntSeries ↥(wordsLe n r) L) (v : 𝒪[L]) :
    phiBallEval S h𝒜 E (fun a ↦ cE S hE (F a)) v = phiBallEval S h𝒜 (wordsLe n r) F v := by
  rw [phiBallEval_apply, phiBallEval_apply]; exact phiEval_comp_cE S hE _ _

end QuotientAlgebraMap

end Papers.arxiv_2608_19612
