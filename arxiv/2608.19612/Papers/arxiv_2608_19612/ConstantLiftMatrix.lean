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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2608_19612.PiDerivation

import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.NumberTheory.LocalField.Henselian
import all Papers.arxiv_2608_19612.PiDerivation

/-!
# Constant-Lift Ball Covers, Iterated Residues, and the Full-Rank Matrix $W$

This module formalizes the ball-cover cardinality estimates, constant-lift cover construction,
surjectivity of the iterated residue map $\overline{\nabla}_i^r$, full-rank property of the
interpolation matrix $W$, and full-rank ultrametric linear solving in Section 4 of
`arXiv:2608.19612` (*Arithmetic partial differential operators on ramified extensions of
$\mathbf{Z}_p$*, Donn–Miller–Taylor).

## Main definitions

* `nablaIter`: the truncated residue-valued jet map
  $v \mapsto (\overline{v}, \overline{\delta(v)}, \ldots, \overline{\delta^{r-1}(v)})$.
* `HasUnitMaximalMinor`: existence of a maximal square submatrix with unit determinant over
  $\mathcal{O}_L$.
* `WMatrix`: the matrix $W = (w_{a,\beta})_{a \in \mathcal{A}, \beta \in \mathfrak{B}}$ with
  entries $\prod_{|\mu| < r} \delta_\mu(a)^{\beta(\mu)}$.
* `unitMinorSolve`: right inverse vector obtained by inverting a unit maximal minor and padding
  remaining coordinates by `0`.

## Main results

* `IsBallCover.finite`, `IsBallCover.natCard_eq`, `IsBallCover.natCard_eq_pow`: any ball cover of
  level $r$ is in bijection with $\mathcal{O}_L / (\pi^r)$ and hence has cardinality $q^r$ (and
  $p^r$ when $L / \mathbf{Q}_p$ is totally ramified).
* `pow_sub_dvd_iterate_piDelta_sub`, `nablaIter_surjective`, `nablaIter_ballCover_surjective`:
  congruence propagation along iterated $\pi$-derivations and surjectivity of
  $\overline{\nabla}_\phi^r$ on $\mathcal{O}_L$ and on any ball cover of level $r$.
* `exists_isBallCover_iterate_piDelta_eq_zero`: Hensel-lifted constant-lift ball cover
  $\mathcal{A}$ of cardinality $p^r$ satisfying $\delta^r(a) = 0$ for all $a \in \mathcal{A}$.
* `hasUnitMaximalMinor_WMatrix`, `hasUnitMaximalMinor_WMatrix_zero`: $W$ admits a unit maximal
  minor.
* `mulVec_unitMinorSolve`, `pow_dvd_mulVec`, `pow_dvd_unitMinorSolve_iff`,
  `integerNorm_unitMinorSolve_le`, `HasUnitMaximalMinor.exists_mulVec_eq_and_norm_le`: solving
  $M \mathbf{x} = \mathbf{y}$ via a unit maximal minor preserves $\pi^k$-divisibility and
  supremum ultrametric norm.
* `exists_hasUnitMaximalMinor_mulVec_eq_zero_ne_zero`, `exists_nonzero_ker_WMatrix_of_card_lt`:
  nonzero kernel counterexamples showing why ultrametric norm equality fails for arbitrary
  solutions of non-square full-rank systems.
-/

public section

namespace Papers.arxiv_2608_19612

open IsLocalRing IsNonarchimedeanLocalField ValuativeRel
open scoped NNReal Matrix

section BallCoverCard

variable {L : Type*} [Field L] [ValuativeRel L]

/-- Canonical bijection between a level-`r` ball cover `𝒜` and the quotient
`𝒪[L] ⧸ Ideal.span {π ^ r}`. -/
@[expose]
noncomputable def IsBallCover.equivQuotient {π : 𝒪[L]} {r : ℕ} {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π r 𝒜) : ↥𝒜 ≃ (𝒪[L] ⧸ Ideal.span {π ^ r}) := by
  let I : Ideal 𝒪[L] := Ideal.span {π ^ r}
  let f : ↥𝒜 → 𝒪[L] ⧸ I := fun a ↦ Ideal.Quotient.mk I a.1
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ hEq
    have hmem : a₁.1 - a₂.1 ∈ I := Ideal.Quotient.eq.mp hEq
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    have h1 : a₁.1 = (a₁, (0 : 𝒪[L])).1.1 + π ^ r * (a₁, (0 : 𝒪[L])).2 := by ring
    have h2 : a₁.1 = (a₂, u).1.1 + π ^ r * (a₂, u).2 := eq_add_of_sub_eq' hu
    exact congrArg Prod.fst (h𝒜.unique h1 h2)
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨⟨a, u⟩, hv⟩ := h𝒜.exists v
    refine ⟨a, ?_⟩
    rw [Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr ⟨-u, by rw [hv]; ring⟩
  exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

@[simp]
theorem IsBallCover.equivQuotient_apply {π : 𝒪[L]} {r : ℕ} {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π r 𝒜) (a : ↥𝒜) :
    h𝒜.equivQuotient a = Ideal.Quotient.mk (Ideal.span {π ^ r}) a.1 := rfl

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- A level-`r` ball cover has cardinality `#𝓀[L] ^ r`. -/
theorem IsBallCover.natCard_eq {π : 𝒪[L]} (hπ : Irreducible π) {r : ℕ} {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π r 𝒜) : Nat.card ↥𝒜 = Nat.card 𝓀[L] ^ r := by
  rw [Nat.card_congr h𝒜.equivQuotient, ← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
  exact TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow r

/-- Any level-`r` ball cover for a uniformizer `π` is finite. -/
theorem IsBallCover.finite {π : 𝒪[L]} (hπ : Irreducible π) {r : ℕ} {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π r 𝒜) : 𝒜.Finite := by
  have hpos : 0 < Nat.card ↥𝒜 := by
    rw [h𝒜.natCard_eq hπ]
    exact pow_pos Nat.card_pos r
  have : Finite ↥𝒜 := Nat.finite_of_card_ne_zero hpos.ne'
  exact Set.toFinite 𝒜

/-- When `L / ℚ_[p]` is totally ramified, a level-`r` ball cover has cardinality `p ^ r`. -/
theorem IsBallCover.natCard_eq_pow {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] L]
    [ValuativeExtension ℚ_[p] L] (htot : TauCeti.IsTotallyRamified ℚ_[p] L) {π : 𝒪[L]}
    (hπ : Irreducible π) {r : ℕ} {𝒜 : Set 𝒪[L]} (h𝒜 : IsBallCover π r 𝒜) :
    Nat.card ↥𝒜 = p ^ r := by
  rw [h𝒜.natCard_eq hπ, natCard_residueField_eq_of_isTotallyRamified htot]

/-- `Fintype.card` version of `IsBallCover.natCard_eq_pow`. -/
theorem IsBallCover.card_eq_pow {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] L]
    [ValuativeExtension ℚ_[p] L] (htot : TauCeti.IsTotallyRamified ℚ_[p] L) {π : 𝒪[L]}
    (hπ : Irreducible π) {r : ℕ} {𝒜 : Set 𝒪[L]} [Fintype ↥𝒜] (h𝒜 : IsBallCover π r 𝒜) :
    Fintype.card ↥𝒜 = p ^ r := by
  rw [← Nat.card_eq_fintype_card]
  exact h𝒜.natCard_eq_pow htot hπ

end BallCoverCard

section NablaIterSection

section NablaDefs

variable {p : ℕ} {L : Type*} [Field L] [ValuativeRel L]

/-- The truncated residue-valued jet map `v ↦ (res(v), res(δ v), ..., res(δ^(r-1) v))`. -/
@[expose]
noncomputable def nablaIter {π : 𝒪[L]} (φ : PiFrobeniusLift p π) (r : ℕ) (v : 𝒪[L]) :
    Fin r → 𝓀[L] :=
  fun k ↦ IsLocalRing.residue 𝒪[L] ((piDelta φ)^[k] v)

@[simp]
theorem nablaIter_apply {π : 𝒪[L]} (φ : PiFrobeniusLift p π) (r : ℕ) (v : 𝒪[L]) (k : Fin r) :
    nablaIter φ r v k = IsLocalRing.residue 𝒪[L] ((piDelta φ)^[k] v) := rfl

private theorem pow_dvd_deltaCarry (p : ℕ) {π : 𝒪[L]} {m : ℕ} {x y : 𝒪[L]} (hy : π ^ m ∣ y) :
    π ^ m ∣ deltaCarry p x y := by
  refine Finset.dvd_sum fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hpow : π ^ m ∣ y ^ (p - k) :=
    dvd_trans hy (dvd_pow_self y (Nat.sub_ne_zero_of_lt hk.2))
  exact dvd_mul_of_dvd_right hpow _

end NablaDefs

variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]

private theorem pow_dvd_piDelta_sub_of_pow_succ_dvd {π : 𝒪[L]} (hπ : Irreducible π)
    (φ : PiFrobeniusLift p π) {m : ℕ} {x y : 𝒪[L]} (h : π ^ (m + 1) ∣ x - y) :
    π ^ m ∣ piDelta φ x - piDelta φ y := by
  obtain ⟨u, hu⟩ := h
  have hxy : x = y + π ^ (m + 1) * u := eq_add_of_sub_eq' hu
  obtain ⟨q, _, hadd⟩ := piDelta_add hπ φ y (π ^ (m + 1) * u)
  rw [hxy, hadd, show piDelta φ y + piDelta φ (π ^ (m + 1) * u) -
      q * deltaCarry p y (π ^ (m + 1) * u) - piDelta φ y =
    piDelta φ (π ^ (m + 1) * u) - q * deltaCarry p y (π ^ (m + 1) * u) by ring]
  refine dvd_sub ?_ ?_
  · simpa using pow_sub_one_dvd_piDelta_mul hπ φ (r := m + 1) (Nat.succ_pos m) u
  · exact dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow π (Nat.le_succ m)) (pow_dvd_deltaCarry p (dvd_mul_right _ _))) q

/-- A congruence modulo `π ^ r` propagates to congruences modulo `π ^ (r - k)` under `k ≤ r`
iterates of `piDelta φ`. -/
theorem pow_sub_dvd_iterate_piDelta_sub {π : 𝒪[L]} (hπ : Irreducible π)
    (φ : PiFrobeniusLift p π) {k r : ℕ} (hk : k ≤ r) {x y : 𝒪[L]} (h : π ^ r ∣ x - y) :
    π ^ (r - k) ∣ (piDelta φ)^[k] x - (piDelta φ)^[k] y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hkr : k ≤ r := Nat.le_of_succ_le hk
    have hprev := ih hkr
    have hsub : r - k = (r - (k + 1)) + 1 := by omega
    rw [hsub] at hprev
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact pow_dvd_piDelta_sub_of_pow_succ_dvd hπ φ hprev

/-- Shifting an argument by a multiple of `π ^ r` does not change `nablaIter φ r`. -/
theorem nablaIter_add_pow_mul {π : 𝒪[L]} (hπ : Irreducible π) (φ : PiFrobeniusLift p π)
    (r : ℕ) (a u : 𝒪[L]) : nablaIter φ r (a + π ^ r * u) = nablaIter φ r a := by
  ext k
  simp only [nablaIter_apply]
  have hdvd : π ^ (r - k) ∣ (piDelta φ)^[k] (a + π ^ r * u) - (piDelta φ)^[k] a :=
    pow_sub_dvd_iterate_piDelta_sub hπ φ k.isLt.le ⟨u, by ring⟩
  have hpi : π ∣ (piDelta φ)^[k] (a + π ^ r * u) - (piDelta φ)^[k] a :=
    dvd_trans (by simpa using pow_dvd_pow π (Nat.sub_pos_of_lt k.isLt)) hdvd
  have hres := (hπ.residue_eq_zero_iff_dvd _).2 hpi
  rw [map_sub, sub_eq_zero] at hres
  exact hres

private theorem pow_succ_dvd_piDelta_add_pow_mul {π : 𝒪[L]} (hπ : Irreducible π)
    (φ : PiFrobeniusLift p π) {s : ℕ} (hs : 1 ≤ s) {c : 𝒪[L]} (hc : φ π = π * c)
    (w y : 𝒪[L]) :
    π ^ s ∣ piDelta φ (w + π ^ s * y) - (piDelta φ w + π ^ (s - 1) * (c ^ s * φ y)) := by
  have hm : π * (piDelta φ (w + π ^ s * y) - (piDelta φ w + π ^ (s - 1) * (c ^ s * φ y))) =
      -((π ^ s * y) ^ p) - (p : 𝒪[L]) * deltaCarry p w (π ^ s * y) := by
    have hs1 : π * π ^ (s - 1) = π ^ s := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hs)
      simp [pow_succ']
    calc π * (piDelta φ (w + π ^ s * y) - (piDelta φ w + π ^ (s - 1) * (c ^ s * φ y)))
        = π * piDelta φ (w + π ^ s * y) - π * piDelta φ w -
            (π * π ^ (s - 1)) * (c ^ s * φ y) := by ring
      _ = (φ (w + π ^ s * y) - (w + π ^ s * y) ^ p) - (φ w - w ^ p) -
            π ^ s * (c ^ s * φ y) := by rw [mul_piDelta, mul_piDelta, hs1]
      _ = (φ π ^ s * φ y - π ^ s * (c ^ s * φ y)) +
            (w ^ p + (π ^ s * y) ^ p - (w + π ^ s * y) ^ p) - (π ^ s * y) ^ p := by
          rw [map_add, map_mul, map_pow]; ring
      _ = -((π ^ s * y) ^ p) - (p : 𝒪[L]) * deltaCarry p w (π ^ s * y) := by
          rw [hc, mul_pow, natCast_mul_deltaCarry]; ring
  have hdvd : π ^ (s + 1) ∣
      π * (piDelta φ (w + π ^ s * y) - (piDelta φ w + π ^ (s - 1) * (c ^ s * φ y))) := by
    rw [hm]
    refine dvd_sub ?_ ?_
    · rw [dvd_neg, mul_pow, ← pow_mul]
      have hsp : s + 1 ≤ s * p := by
        have hp2 : 2 ≤ p := hp.out.two_le
        nlinarith
      exact dvd_mul_of_dvd_left (pow_dvd_pow π hsp) _
    · rw [pow_succ']
      exact mul_dvd_mul (irreducible_dvd_prime L p hπ)
        (pow_dvd_deltaCarry p (dvd_mul_right (π ^ s) y))
  rw [pow_succ'] at hdvd
  exact (mul_dvd_mul_iff_left hπ.ne_zero).1 hdvd

private theorem exists_iterate_piDelta_add_pow_mul_congr {π : 𝒪[L]} (hπ : Irreducible π)
    (φ : PiFrobeniusLift p π) (r : ℕ) (v₀ : 𝒪[L]) :
    ∀ m ≤ r, ∃ (α : 𝒪[L]ˣ) (ψ : 𝒪[L] ≃+* 𝒪[L]), ∀ u : 𝒪[L],
      π ^ (r - m + 1) ∣
        (piDelta φ)^[m] (v₀ + π ^ r * u) - ((piDelta φ)^[m] v₀ + π ^ (r - m) * (↑α * ψ u)) := by
  obtain ⟨uπ, huπ⟩ :=
    IsDiscreteValuationRing.associated_of_irreducible 𝒪[L] hπ (φ.irreducible_apply hπ)
  have hφπ : φ π = π * (uπ : 𝒪[L]) := huπ.symm
  intro m hm
  induction m with
  | zero =>
    refine ⟨1, RingEquiv.refl 𝒪[L], fun u ↦ ?_⟩
    simp
  | succ m ih =>
    have hmr : m ≤ r := Nat.le_of_succ_le hm
    obtain ⟨α, ψ, hcong⟩ := ih hmr
    let s := r - m
    have hs : 1 ≤ s := by omega
    have hs' : s - 1 = r - (m + 1) := by omega
    have hss : s = r - (m + 1) + 1 := by omega
    let α' : 𝒪[L]ˣ := uπ ^ s * Units.map φ.toRingEquiv.toMonoidHom α
    let ψ' : 𝒪[L] ≃+* 𝒪[L] := ψ.trans φ.toRingEquiv
    refine ⟨α', ψ', fun u ↦ ?_⟩
    have hstep1 : π ^ s ∣ piDelta φ ((piDelta φ)^[m] (v₀ + π ^ r * u)) -
        piDelta φ ((piDelta φ)^[m] v₀ + π ^ s * (↑α * ψ u)) :=
      pow_dvd_piDelta_sub_of_pow_succ_dvd hπ φ (hcong u)
    have hstep2 : π ^ s ∣ piDelta φ ((piDelta φ)^[m] v₀ + π ^ s * (↑α * ψ u)) -
        (piDelta φ ((piDelta φ)^[m] v₀) + π ^ (s - 1) * ((uπ : 𝒪[L]) ^ s * φ (↑α * ψ u))) :=
      pow_succ_dvd_piDelta_add_pow_mul hπ φ hs hφπ _ _
    have hsum := dvd_add hstep1 hstep2
    have hmul : (uπ : 𝒪[L]) ^ s * φ (↑α * ψ u) = ↑α' * ψ' u := by
      change (uπ : 𝒪[L]) ^ s * φ (↑α * ψ u) = ((uπ : 𝒪[L]) ^ s * φ ↑α) * φ (ψ u)
      rw [map_mul]
      ring
    rw [hs', hmul, hss] at hsum
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simpa [sub_add_sub_cancel] using hsum

/-- The truncated iterated residue jet map `nablaIter φ r : 𝒪[L] → (Fin r → 𝓀[L])` is
surjective for every `π`-lift of Frobenius `φ` and every `r : ℕ`. -/
theorem nablaIter_surjective {π : 𝒪[L]} (hπ : Irreducible π) (φ : PiFrobeniusLift p π) (r : ℕ) :
    Function.Surjective (nablaIter φ r) := by
  induction r with
  | zero =>
    intro w
    exact ⟨0, Subsingleton.elim _ _⟩
  | succ r ih =>
    intro w
    obtain ⟨v₀, hv₀⟩ := ih (fun k : Fin r ↦ w k.castSucc)
    obtain ⟨α, ψ, hcong⟩ :=
      exists_iterate_piDelta_add_pow_mul_congr hπ φ r v₀ r le_rfl
    obtain ⟨t, ht⟩ := IsLocalRing.residue_surjective
      (w (Fin.last r) - IsLocalRing.residue 𝒪[L] ((piDelta φ)^[r] v₀))
    let u : 𝒪[L] := ψ.symm (↑α⁻¹ * t)
    refine ⟨v₀ + π ^ r * u, ?_⟩
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have hpi : π ∣ (piDelta φ)^[r] (v₀ + π ^ r * u) - ((piDelta φ)^[r] v₀ + ↑α * ψ u) := by
        simpa using hcong u
      have hres := (hπ.residue_eq_zero_iff_dvd _).2 hpi
      have hu : ↑α * ψ u = t := by
        dsimp [u]
        rw [ψ.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul]
      rw [map_sub, map_add, hu, sub_eq_zero] at hres
      rw [nablaIter_apply, Fin.val_last, hres, ht]
      ring
    · have hk : nablaIter φ (r + 1) (v₀ + π ^ r * u) k.castSucc =
          nablaIter φ r (v₀ + π ^ r * u) k := rfl
      rw [hk, nablaIter_add_pow_mul hπ φ r v₀ u, hv₀]

/-- Restriction of `nablaIter φ r` to any level-`r` ball cover `𝒜` remains surjective. -/
theorem nablaIter_ballCover_surjective {π : 𝒪[L]} (hπ : Irreducible π) (φ : PiFrobeniusLift p π)
    {r : ℕ} {𝒜 : Set 𝒪[L]} (h𝒜 : IsBallCover π r 𝒜) :
    Function.Surjective (fun a : ↥𝒜 ↦ nablaIter φ r a.1) := by
  intro w
  obtain ⟨v, hv⟩ := nablaIter_surjective hπ φ r w
  obtain ⟨⟨a, u⟩, rfl⟩ := h𝒜.exists v
  refine ⟨a, ?_⟩
  rw [← hv, nablaIter_add_pow_mul hπ φ r a.1 u]

end NablaIterSection

section ConstantLiftCover

variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]

private theorem exists_piDelta_eq_and_residue_eq (htot : TauCeti.IsTotallyRamified ℚ_[p] L)
    {π : 𝒪[L]} (hπ : Irreducible π) (a : 𝒪[L]) (x₀ : 𝓀[L]) :
    ∃ b : 𝒪[L], piDelta (PiFrobeniusLift.id htot hπ) b = a ∧ IsLocalRing.residue 𝒪[L] b = x₀ := by
  let _ : HenselianLocalRing 𝒪[L] := TauCeti.henselianLocalRing_integer L
  obtain ⟨b₀, hb₀⟩ := IsLocalRing.residue_surjective x₀
  let P : Polynomial 𝒪[L] :=
    Polynomial.X ^ p - Polynomial.X + Polynomial.C (π * a)
  have hp2 : 2 ≤ p := hp.out.two_le
  have hmonic : P.Monic := by
    have hP : P = Polynomial.X ^ p + (Polynomial.C (π * a) - Polynomial.X) := by
      simp only [P]; ring
    rw [hP]
    refine Polynomial.monic_X_pow_add ?_
    have hdeg1 : (Polynomial.C (π * a) - Polynomial.X).degree ≤ 1 :=
      (Polynomial.degree_sub_le _ _).trans
        (max_le (Polynomial.degree_C_le.trans (by decide)) Polynomial.degree_X_le)
    exact lt_of_le_of_lt hdeg1 (by exact_mod_cast (by omega : 1 < p))
  have heval : P.eval b₀ ∈ 𝓂[L] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [map_add, map_sub, map_pow, map_mul, residue_pow_eq_self_of_isTotallyRamified htot,
      (hπ.residue_eq_zero_iff_dvd π).2 dvd_rfl, zero_mul, add_zero, sub_self]
  have hder : IsUnit (P.derivative.eval b₀) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have hd : P.derivative = (p : Polynomial 𝒪[L]) * Polynomial.X ^ (p - 1) - 1 := by
      simp [P, Polynomial.derivative_X_pow]
    rw [hd, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, map_sub, map_mul,
      (hπ.residue_eq_zero_iff_dvd (p : 𝒪[L])).2 (irreducible_dvd_prime L p hπ),
      zero_mul, map_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨b, hb, hbm⟩ := HenselianLocalRing.is_henselian P hmonic b₀ heval hder
  have hroot : b ^ p - b + π * a = 0 := by
    simpa [P, Polynomial.IsRoot] using hb
  refine ⟨b, ?_, ?_⟩
  · symm
    refine eq_piDelta_of_mul_eq hπ (PiFrobeniusLift.id htot hπ) ?_
    rw [PiFrobeniusLift.id_apply]
    linear_combination hroot
  · rw [← hb₀, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hbm

/-- Existence of a level-`r` ball cover `𝒜` of cardinality `p ^ r` on which the `r`-th iterate of
the identity-lift `π`-derivation vanishes identically. -/
theorem exists_isBallCover_iterate_piDelta_eq_zero
    (htot : TauCeti.IsTotallyRamified ℚ_[p] L) {π : 𝒪[L]} (hπ : Irreducible π) (r : ℕ) :
    ∃ 𝒜 : Set 𝒪[L], IsBallCover π r 𝒜 ∧ Nat.card ↥𝒜 = p ^ r ∧
      ∀ a ∈ 𝒜, (piDelta (PiFrobeniusLift.id htot hπ))^[r] a = 0 := by
  classical
  suffices hmain : ∀ k : ℕ, ∃ C : Set 𝒪[L], IsBallCover π k C ∧
      ∀ a ∈ C, (piDelta (PiFrobeniusLift.id htot hπ))^[k] a = 0 by
    obtain ⟨𝒜, h𝒜, hzero⟩ := hmain r
    exact ⟨𝒜, h𝒜, h𝒜.natCard_eq_pow htot hπ, hzero⟩
  intro k
  induction k with
  | zero =>
    refine ⟨{0}, fun v ↦ ⟨⟨⟨0, rfl⟩, v⟩, by simp, ?_⟩, fun a ha ↦ ?_⟩
    · rintro ⟨⟨a, ha⟩, u⟩ hv
      have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
      subst ha0
      exact Prod.ext rfl (by simpa using hv.symm)
    · simp [Set.mem_singleton_iff.mp ha]
  | succ k ih =>
    obtain ⟨C, hC, hCzero⟩ := ih
    let φ := PiFrobeniusLift.id htot hπ
    choose lift hlift_delta hlift_res using
      fun (a : ↥C) (x₀ : 𝓀[L]) ↦ exists_piDelta_eq_and_residue_eq htot hπ a.1 x₀
    let I : Ideal 𝒪[L] := Ideal.span {π ^ (k + 1)}
    let g : ↥C × 𝓀[L] → 𝒪[L] := fun q ↦ lift q.1 q.2
    let qMap : ↥C × 𝓀[L] → 𝒪[L] ⧸ I := fun q ↦ Ideal.Quotient.mk I (g q)
    have hq_inj : Function.Injective qMap := by
      intro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ hEq
      have hdvd : π ^ (k + 1) ∣ lift a₁ x₁ - lift a₂ x₂ :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hEq)
      have hx : x₁ = x₂ := by
        have hpi : π ∣ lift a₁ x₁ - lift a₂ x₂ :=
          (dvd_pow_self π (Nat.succ_ne_zero k)).trans hdvd
        have hres := (hπ.residue_eq_zero_iff_dvd _).2 hpi
        rw [map_sub, hlift_res, hlift_res, sub_eq_zero] at hres
        exact hres
      have ha : a₁ = a₂ := by
        have hdk : π ^ k ∣ piDelta φ (lift a₁ x₁) - piDelta φ (lift a₂ x₂) := by
          simpa using pow_sub_dvd_iterate_piDelta_sub hπ φ (k := 1) (Nat.succ_pos k) hdvd
        rw [hlift_delta, hlift_delta] at hdk
        obtain ⟨u, hu⟩ := hdk
        have h1 : a₁.1 = (a₁, (0 : 𝒪[L])).1.1 + π ^ k * (a₁, (0 : 𝒪[L])).2 := by ring
        have h2 : a₁.1 = (a₂, u).1.1 + π ^ k * (a₂, u).2 := eq_add_of_sub_eq' hu
        exact congrArg Prod.fst (hC.unique h1 h2)
      exact Prod.ext ha hx
    have hCfin : C.Finite := hC.finite hπ
    let _ : Fintype ↥C := hCfin.fintype
    let _ : Fintype 𝓀[L] := Fintype.ofFinite 𝓀[L]
    have hcard_quot : Nat.card (𝒪[L] ⧸ I) = Nat.card 𝓀[L] ^ (k + 1) := by
      simp only [I, ← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
      exact TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow (k + 1)
    have hfin_quot : Finite (𝒪[L] ⧸ I) := by
      apply Nat.finite_of_card_ne_zero
      rw [hcard_quot]
      exact pow_ne_zero _ Nat.card_pos.ne'
    let _ : Fintype (𝒪[L] ⧸ I) := Fintype.ofFinite (𝒪[L] ⧸ I)
    have hcard_eq : Fintype.card (↥C × 𝓀[L]) = Fintype.card (𝒪[L] ⧸ I) := by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, hC.natCard_eq hπ, hcard_quot, pow_succ]
    have hq_bij : Function.Bijective qMap :=
      (Fintype.bijective_iff_injective_and_card qMap).2 ⟨hq_inj, hcard_eq⟩
    refine ⟨Set.range g, fun v ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨q, hqv⟩ := hq_bij.2 (Ideal.Quotient.mk I v)
      have hvq : v - g q ∈ I := Ideal.Quotient.eq.mp hqv.symm
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hvq
      refine ⟨⟨⟨g q, q, rfl⟩, u⟩, eq_add_of_sub_eq' hu, ?_⟩
      rintro ⟨⟨y₁, q₁, rfl⟩, u₁⟩ hv₁
      have hq1 : q₁ = q := by
        apply hq_inj
        apply Ideal.Quotient.eq.mpr
        exact Ideal.mem_span_singleton.mpr ⟨u - u₁, by
          linear_combination hv₁.symm + eq_add_of_sub_eq' hu⟩
      subst hq1
      exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero (k + 1) hπ.ne_zero) (by
        linear_combination hv₁.symm + eq_add_of_sub_eq' hu))
    · rcases hy with ⟨⟨a, x₀⟩, rfl⟩
      rw [Function.iterate_succ_apply, hlift_delta a x₀]
      exact hCzero a.1 a.2

/-- Variant of `exists_isBallCover_iterate_piDelta_eq_zero` assuming `1 ≤ r`. -/
theorem exists_isBallCover_iterate_piDelta_eq_zero_of_one_le
    (htot : TauCeti.IsTotallyRamified ℚ_[p] L) {π : 𝒪[L]} (hπ : Irreducible π)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ 𝒜 : Set 𝒪[L], IsBallCover π r 𝒜 ∧ Nat.card ↥𝒜 = p ^ r ∧
      ∀ a ∈ 𝒜, (piDelta (PiFrobeniusLift.id htot hπ))^[r] a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  exact exists_isBallCover_iterate_piDelta_eq_zero htot hπ (k + 1)

end ConstantLiftCover

section WMatrixSection

variable {L : Type*} [Field L] [ValuativeRel L]

/-- A matrix over `𝒪[L]` has a unit maximal minor if some choice of `#I` columns forms a
square submatrix with unit determinant. -/
def HasUnitMaximalMinor {I J : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I J 𝒪[L]) : Prop :=
  ∃ col : I ↪ J, IsUnit (M.submatrix id col).det

theorem hasUnitMaximalMinor_iff {I J : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I J 𝒪[L]) :
    HasUnitMaximalMinor M ↔ ∃ col : I ↪ J, IsUnit (M.submatrix id col).det := Iff.rfl

/-- The interpolation matrix `W` indexed by ball-cover centers `a ∈ 𝒜` and bounded-exponent
multi-indices `β ∈ BetaSet n r p`, with entry `∏_{μ ∈ wordsLt n r} δ_μ(a)^{β(μ)}`. -/
@[expose]
noncomputable def WMatrix {p : ℕ} {π : 𝒪[L]} {n : ℕ}
    (S : PiDeltaStructure p L π n) (r : ℕ) (𝒜 : Set 𝒪[L]) :
    Matrix ↥𝒜 ↥(BetaSet n r p) 𝒪[L] :=
  fun a β ↦ ∏ μ : ↥(wordsLt n r), wordDelta S μ.1 a.1 ^ β.1 μ

@[simp]
theorem WMatrix_apply {p : ℕ} {π : 𝒪[L]} {n : ℕ}
    (S : PiDeltaStructure p L π n) (r : ℕ) (𝒜 : Set 𝒪[L]) (a : ↥𝒜) (β : ↥(BetaSet n r p)) :
    WMatrix S r 𝒜 a β = ∏ μ : ↥(wordsLt n r), wordDelta S μ.1 a.1 ^ β.1 μ := rfl

theorem wordDelta_powLetter {p n : ℕ} {π : 𝒪[L]} (S : PiDeltaStructure p L π n) (i : Fin n)
    (k : ℕ) (x : 𝒪[L]) :
    wordDelta S (powLetter i k) x = (piDelta (S.phi i))^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [powLetter_succ, wordDelta_cons, ih, Function.iterate_succ_apply']

section RankProof

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- At `r = 0`, `WMatrix S 0 𝒜` has a `1 × 1` unit maximal minor without requiring `0 < n`. -/
theorem hasUnitMaximalMinor_WMatrix_zero {p n : ℕ} {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (𝒜 : Set 𝒪[L]) [Fintype ↥𝒜] [DecidableEq ↥𝒜]
    (h𝒜 : IsBallCover π 0 𝒜) : HasUnitMaximalMinor (WMatrix S 0 𝒜) := by
  have hcardA : Fintype.card ↥𝒜 = 1 := by
    rw [← Nat.card_eq_fintype_card, h𝒜.natCard_eq hπ, pow_zero]
  have hcardB : Fintype.card ↥(BetaSet n 0 p) = 1 := by
    simp [Fintype.card_coe, card_BetaSet]
  let e : ↥𝒜 ≃ ↥(BetaSet n 0 p) := Fintype.equivOfCardEq (hcardA.trans hcardB.symm)
  refine ⟨e.toEmbedding, ?_⟩
  have ha : ∃ a₀ : ↥𝒜, ∀ a : ↥𝒜, a = a₀ := by
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by rw [hcardA]; exact Nat.one_pos)
    have : Subsingleton ↥𝒜 := Fintype.card_le_one_iff_subsingleton.mp (by rw [hcardA])
    exact ⟨a₀, fun a ↦ Subsingleton.elim a a₀⟩
  obtain ⟨a₀, ha₀⟩ := ha
  let _ : Unique ↥𝒜 := ⟨⟨a₀⟩, ha₀⟩
  rw [Matrix.det_unique]
  change IsUnit (WMatrix S 0 𝒜 default (e default))
  rw [WMatrix_apply]
  have hemp : IsEmpty ↥(wordsLt n 0) := ⟨fun μ ↦ by have h := μ.2; simp at h⟩
  rw [Finset.prod_eq_one fun μ _ ↦ (hemp.elim μ)]
  exact isUnit_one

/-- For any axis `i : Fin n` and level-`r` ball cover `𝒜`, the matrix `WMatrix S r 𝒜` admits a
unit maximal minor over `𝒪[L]`. -/
theorem hasUnitMaximalMinor_WMatrix {p n : ℕ} [hp : Fact p.Prime]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (htot : TauCeti.IsTotallyRamified ℚ_[p] L) {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (r : ℕ) (𝒜 : Set 𝒪[L]) [Fintype ↥𝒜] [DecidableEq ↥𝒜]
    (h𝒜 : IsBallCover π r 𝒜) (i : Fin n) : HasUnitMaximalMinor (WMatrix S r 𝒜) := by
  classical
  let _ : Fintype 𝓀[L] := Fintype.ofFinite 𝓀[L]
  have hcardA : Fintype.card ↥𝒜 = p ^ r := h𝒜.card_eq_pow htot hπ
  have hcardB : Fintype.card ↥(BetaAxisSet n r p i) = p ^ r := by
    rw [Fintype.card_coe, card_BetaAxisSet]
  let e : ↥𝒜 ≃ ↥(BetaAxisSet n r p i) := Fintype.equivOfCardEq (hcardA.trans hcardB.symm)
  let col : ↥𝒜 ↪ ↥(BetaSet n r p) :=
    ⟨fun a ↦ ⟨(e a).1, BetaAxisSet_subset_BetaSet n r p i (e a).2⟩,
      fun a₁ a₂ h ↦ e.injective (Subtype.ext (congrArg (fun x : ↥(BetaSet n r p) ↦ x.1) h))⟩
  refine ⟨col, ?_⟩
  let M : Matrix ↥𝒜 ↥𝒜 𝒪[L] := (WMatrix S r 𝒜).submatrix id col
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
  let V : Matrix ↥𝒜 ↥𝒜 𝓀[L] := (IsLocalRing.residue 𝒪[L]).mapMatrix M
  change V.det ≠ 0
  refine mt Matrix.exists_mulVec_eq_zero_iff.mpr ?_
  rintro ⟨b, hbne, hVb⟩
  apply hbne
  let c : ↥(BetaAxisSet n r p i) → 𝓀[L] := fun β ↦ b (e.symm β)
  let eqv := betaAxisEquiv n r p i hp.out.pos
  have hresW (a : ↥𝒜) (β : ↥(BetaAxisSet n r p i)) :
      IsLocalRing.residue 𝒪[L] (WMatrix S r 𝒜 a ⟨β.1, BetaAxisSet_subset_BetaSet n r p i β.2⟩) =
        ∏ k : Fin r, (nablaIter (S.phi i) r a.1 k) ^ (eqv β k : ℕ) := by
    rw [WMatrix_apply, map_prod]
    let s : Finset ↥(wordsLt n r) :=
      Finset.univ.filter fun μ ↦ μ.1 ∈ powAxisWords n r i
    have hs : ∀ μ ∈ (Finset.univ : Finset ↥(wordsLt n r)), μ ∉ s →
        IsLocalRing.residue 𝒪[L] (wordDelta S μ.1 a.1 ^ β.1 μ) = 1 := by
      intro μ _ hns
      rw [Finset.mem_filter] at hns
      have hnot : μ.1 ∉ powAxisWords n r i := fun h ↦ hns ⟨Finset.mem_univ _, h⟩
      rw [(mem_BetaAxisSet.mp β.2).2 μ hnot, pow_zero, map_one]
    rw [← Finset.prod_subset (Finset.subset_univ s) hs]
    refine Finset.prod_bij
      (fun μ hμ ↦ ⟨μ.1.length, mem_wordsLt.mp μ.2⟩) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro μ₁ hμ₁ μ₂ hμ₂ hlen
      rw [Finset.mem_filter, mem_powAxisWords] at hμ₁ hμ₂
      rcases hμ₁.2 with ⟨j₁, hj₁, hEq₁⟩
      rcases hμ₂.2 with ⟨j₂, hj₂, hEq₂⟩
      have hj : j₁ = j₂ := by
        simpa [hEq₁, hEq₂] using congrArg Fin.val hlen
      exact Subtype.ext (by rw [hEq₁, hEq₂, hj])
    · intro k _
      have hk_mem : powLetter i k ∈ wordsLt n r := mem_wordsLt.mpr (by simp)
      refine ⟨⟨powLetter i k, hk_mem⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_powAxisWords.mpr ⟨k, k.isLt, rfl⟩⟩, ?_⟩
      ext
      simp
    · intro μ hμ
      rw [Finset.mem_filter, mem_powAxisWords] at hμ
      rcases hμ.2 with ⟨j, hj, hEq⟩
      have hμ_eq : μ = ⟨powLetter i (⟨μ.1.length, mem_wordsLt.mp μ.2⟩ : Fin r),
          mem_wordsLt.mpr (by simp [mem_wordsLt.mp μ.2])⟩ :=
        Subtype.ext (by simp [hEq])
      rw [map_pow, betaAxisEquiv_apply]
      congr 1
      · nth_rw 1 [hμ_eq]
        rw [wordDelta_powLetter, nablaIter_apply]
      · exact congrArg β.1 hμ_eq
  let P : MvPolynomial (Fin r) 𝓀[L] :=
    ∑ v : Fin r → Fin p,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun k ↦ (v k : ℕ))) (c (eqv.symm v))
  have heval : ∀ x : Fin r → 𝓀[L], MvPolynomial.eval x P = 0 := by
    intro x
    obtain ⟨a, ha⟩ := nablaIter_ballCover_surjective hπ (S.phi i) h𝒜 x
    have hrow := congrFun hVb a
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow
    have hsum_eq : MvPolynomial.eval x P = ∑ a' : ↥𝒜, V a a' * b a' := by
      simp only [P, map_sum, MvPolynomial.eval_monomial]
      have hprod_fin (v : Fin r → Fin p) :
          (Finsupp.equivFunOnFinite.symm (fun k ↦ (v k : ℕ))).prod (fun k e ↦ x k ^ e) =
            ∏ k : Fin r, x k ^ (eqv (eqv.symm v) k : ℕ) := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
        simp
      simp_rw [hprod_fin]
      have h1 : (∑ v : Fin r → Fin p,
            c (eqv.symm v) * ∏ k : Fin r, x k ^ (eqv (eqv.symm v) k : ℕ)) =
          ∑ β : ↥(BetaAxisSet n r p i), c β * ∏ k : Fin r, x k ^ (eqv β k : ℕ) :=
        Fintype.sum_equiv eqv.symm _ _ fun _ ↦ rfl
      have h2 : (∑ a' : ↥𝒜, V a a' * b a') =
          ∑ β : ↥(BetaAxisSet n r p i), c β * ∏ k : Fin r, x k ^ (eqv β k : ℕ) := by
        refine Fintype.sum_equiv e _ _ fun a' ↦ ?_
        have hx : ∀ k : Fin r, x k = nablaIter (S.phi i) r a.1 k := fun k ↦ (congrFun ha k).symm
        have hc : c (e a') = b a' := by simp [c]
        have hprod : (∏ k : Fin r, x k ^ (eqv (e a') k : ℕ)) = V a a' := by
          simp_rw [hx]
          rw [← hresW a (e a')]
          rfl
        rw [hc, hprod, mul_comm]
      rw [h1, h2]
    rw [hsum_eq, hrow]
  have hdeg : ∀ k : Fin r, P.degreeOf k < (Finset.univ : Finset 𝓀[L]).card := by
    intro k
    have hcard_k : (Finset.univ : Finset 𝓀[L]).card = p := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        natCard_residueField_eq_of_isTotallyRamified htot]
    rw [hcard_k]
    rw [MvPolynomial.degreeOf_lt_iff hp.out.pos]
    intro m hm
    have hm_supp := MvPolynomial.mem_support_iff.mp hm
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm_supp
    by_contra hge
    apply hm_supp
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hmv
    · exfalso
      have hvk : m k = (v k : ℕ) := by
        rw [← hmv]
        rfl
      exact hge (hvk ▸ (v k).isLt)
    · rfl
  have hP0 : P = 0 :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ Finset.univ) hdeg
      fun x _ ↦ heval x
  ext a
  have hca : c (e a) = 0 := by
    let v : Fin r → Fin p := eqv (e a)
    let m : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun k ↦ (v k : ℕ))
    have hcoeff := congrArg (fun p : MvPolynomial (Fin r) 𝓀[L] ↦ p.coeff m) hP0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    have hsingle : P.coeff m = c (eqv.symm v) := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single v]
      · simp [m]
      · intro v' _ hne
        split_ifs with hEq
        · exfalso
          apply hne
          ext k
          have hk := DFunLike.congr_fun hEq k
          simpa [m] using hk
        · rfl
      · intro hv_mem
        exact absurd (Finset.mem_univ v) hv_mem
    rw [hsingle, Equiv.symm_apply_apply] at hcoeff
    exact hcoeff
  simpa [c] using hca

theorem hasUnitMaximalMinor_WMatrix_of_zero_lt {p n : ℕ} [Fact p.Prime]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (htot : TauCeti.IsTotallyRamified ℚ_[p] L) {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) (hn : 0 < n) (r : ℕ) (𝒜 : Set 𝒪[L])
    [Fintype ↥𝒜] [DecidableEq ↥𝒜] (h𝒜 : IsBallCover π r 𝒜) :
    HasUnitMaximalMinor (WMatrix S r 𝒜) :=
  hasUnitMaximalMinor_WMatrix htot hπ S r 𝒜 h𝒜 ⟨0, hn⟩

theorem hasUnitMaximalMinor_WMatrix_of_eq_zero_or_pos {p n : ℕ} [Fact p.Prime]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (htot : TauCeti.IsTotallyRamified ℚ_[p] L) {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) {r : ℕ} (hrn : r = 0 ∨ 0 < n) (𝒜 : Set 𝒪[L])
    [Fintype ↥𝒜] [DecidableEq ↥𝒜] (h𝒜 : IsBallCover π r 𝒜) :
    HasUnitMaximalMinor (WMatrix S r 𝒜) := by
  rcases hrn with rfl | hn
  · exact hasUnitMaximalMinor_WMatrix_zero hπ S 𝒜 h𝒜
  · exact hasUnitMaximalMinor_WMatrix_of_zero_lt htot hπ S hn r 𝒜 h𝒜

end RankProof

end WMatrixSection

section UnitMinorSolve

variable {L : Type*} [Field L] [ValuativeRel L]

section NormHelpers

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]

theorem integerNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → 𝒪[L]) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ a ∈ s, integerNorm (f a) ≤ B) :
    integerNorm (∑ a ∈ s, f a) ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (integerNorm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

theorem integerNorm_mulVec_le {I J : Type*} [Fintype J]
    (M : Matrix I J 𝒪[L]) (x : J → 𝒪[L]) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ j, integerNorm (x j) ≤ B) (i : I) :
    integerNorm ((M *ᵥ x) i) ≤ B := by
  refine integerNorm_sum_le Finset.univ (fun j ↦ M i j * x j) hB fun j _ ↦ ?_
  rw [integerNorm_mul]
  exact (mul_le_mul_of_nonneg_right (integerNorm_le_one (M i j))
    (integerNorm_nonneg (x j))).trans (by simpa using hx j)

theorem integerNorm_mulVec_le_sup {I J : Type*} [Fintype J]
    (M : Matrix I J 𝒪[L]) (x : J → 𝒪[L]) (i : I) :
    integerNorm ((M *ᵥ x) i) ≤
      ((Finset.univ.sup fun j ↦
        (⟨integerNorm (x j), integerNorm_nonneg (x j)⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by
  refine integerNorm_mulVec_le M x (NNReal.coe_nonneg _) (fun j ↦ ?_) i
  change ((⟨integerNorm (x j), integerNorm_nonneg (x j)⟩ : ℝ≥0) : ℝ) ≤ _
  exact_mod_cast Finset.le_sup
    (f := fun j ↦ (⟨integerNorm (x j), integerNorm_nonneg (x j)⟩ : ℝ≥0)) (Finset.mem_univ j)

theorem exists_integerNorm_mulVec_le {I J : Type*} [Fintype J] [Nonempty J]
    (M : Matrix I J 𝒪[L]) (x : J → 𝒪[L]) (i : I) :
    ∃ j : J, integerNorm ((M *ᵥ x) i) ≤ integerNorm (x j) := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ integerNorm (x j))
    Finset.univ_nonempty
  exact ⟨j₀, integerNorm_mulVec_le M x (integerNorm_nonneg (x j₀))
    (fun j ↦ hj₀ j (Finset.mem_univ j)) i⟩

end NormHelpers

theorem pow_dvd_mulVec {I J : Type*} [Fintype J]
    (M : Matrix I J 𝒪[L]) {π : 𝒪[L]} {k : ℕ} {x : J → 𝒪[L]}
    (hx : ∀ j, π ^ k ∣ x j) (i : I) : π ^ k ∣ (M *ᵥ x) i :=
  Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hx j) (M i j)

/-- Right inverse solution vector of `M *ᵥ x = y` built from a square minor indexed by
`col : I ↪ J`, placing `(M.submatrix id col)⁻¹ *ᵥ y` on `Set.range col` and `0` elsewhere. -/
@[expose]
noncomputable def unitMinorSolve {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J 𝒪[L]) (col : I ↪ J) (y : I → 𝒪[L]) : J → 𝒪[L] :=
  fun j ↦ if h : j ∈ Finset.univ.image col then
    ((M.submatrix id col)⁻¹ *ᵥ y) (Classical.choose (Finset.mem_image.mp h))
  else 0

@[simp]
theorem unitMinorSolve_col {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J 𝒪[L]) (col : I ↪ J) (y : I → 𝒪[L]) (i : I) :
    unitMinorSolve M col y (col i) = ((M.submatrix id col)⁻¹ *ᵥ y) i := by
  have hmem : col i ∈ Finset.univ.image col := Finset.mem_image_of_mem col (Finset.mem_univ i)
  simp only [unitMinorSolve, hmem, ↓reduceDIte]
  have hch : Classical.choose (Finset.mem_image.mp hmem) = i :=
    col.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2
  rw [hch]

theorem unitMinorSolve_of_notMem_range {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J 𝒪[L]) (col : I ↪ J) (y : I → 𝒪[L]) {j : J} (hj : j ∉ Set.range col) :
    unitMinorSolve M col y j = 0 := by
  have hmem : j ∉ Finset.univ.image col := by
    intro h
    rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩
    exact hj ⟨i, rfl⟩
  simp [unitMinorSolve, hmem]

theorem unitMinorSolve_eq_zero_of_isEmpty {I J : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] [IsEmpty I] (M : Matrix I J 𝒪[L]) (col : I ↪ J) (y : I → 𝒪[L]) (j : J) :
    unitMinorSolve M col y j = 0 :=
  unitMinorSolve_of_notMem_range M col y fun ⟨i, _⟩ ↦ IsEmpty.false i

theorem mulVec_unitMinorSolve {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {M : Matrix I J 𝒪[L]} {col : I ↪ J} (hcol : IsUnit (M.submatrix id col).det)
    (y : I → 𝒪[L]) : M *ᵥ unitMinorSolve M col y = y := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hsub : ∀ j ∈ (Finset.univ : Finset J), j ∉ Finset.univ.image col →
      M i j * unitMinorSolve M col y j = 0 := by
    intro j _ hj
    have hjr : j ∉ Set.range col := fun ⟨k, hk⟩ ↦
      hj (hk ▸ Finset.mem_image_of_mem col (Finset.mem_univ k))
    rw [unitMinorSolve_of_notMem_range M col y hjr, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image col)) hsub]
  rw [Finset.sum_image (fun a _ b _ hab ↦ col.injective hab)]
  have hsum : (∑ k : I, M i (col k) * unitMinorSolve M col y (col k)) =
      ((M.submatrix id col) *ᵥ ((M.submatrix id col)⁻¹ *ᵥ y)) i := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [unitMinorSolve_col]
  rw [hsum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hcol, Matrix.one_mulVec]

theorem pow_dvd_unitMinorSolve_iff {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    {M : Matrix I J 𝒪[L]} {col : I ↪ J} (hcol : IsUnit (M.submatrix id col).det)
    {π : 𝒪[L]} {k : ℕ} {y : I → 𝒪[L]} :
    (∀ i, π ^ k ∣ y i) ↔ (∀ j, π ^ k ∣ unitMinorSolve M col y j) := by
  constructor
  · intro hy j
    by_cases hj : j ∈ Set.range col
    · rcases hj with ⟨i, rfl⟩
      rw [unitMinorSolve_col]
      exact pow_dvd_mulVec (M.submatrix id col)⁻¹ hy i
    · rw [unitMinorSolve_of_notMem_range M col y hj]
      exact dvd_zero _
  · intro hx i
    have hy : (M.submatrix id col) *ᵥ ((M.submatrix id col)⁻¹ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hcol, Matrix.one_mulVec]
    rw [← hy]
    exact pow_dvd_mulVec (M.submatrix id col) (fun r ↦ by simpa using hx (col r)) i

theorem HasUnitMaximalMinor.exists_mulVec_eq_and_pow_dvd {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] {M : Matrix I J 𝒪[L]} (hM : HasUnitMaximalMinor M) (π : 𝒪[L])
    (y : I → 𝒪[L]) :
    ∃ x : J → 𝒪[L], M *ᵥ x = y ∧ ∀ k : ℕ, (∀ i, π ^ k ∣ y i) ↔ (∀ j, π ^ k ∣ x j) := by
  classical
  rcases hM with ⟨col, hcol⟩
  refine ⟨unitMinorSolve M col y, mulVec_unitMinorSolve hcol y, fun k ↦ ?_⟩
  exact pow_dvd_unitMinorSolve_iff hcol

section SolveNorm

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]

theorem integerNorm_unitMinorSolve_le {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J 𝒪[L]) (col : I ↪ J) (y : I → 𝒪[L]) {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ i, integerNorm (y i) ≤ B) (j : J) :
    integerNorm (unitMinorSolve M col y j) ≤ B := by
  by_cases hj : j ∈ Set.range col
  · rcases hj with ⟨i, rfl⟩
    rw [unitMinorSolve_col]
    exact integerNorm_mulVec_le (M.submatrix id col)⁻¹ y hB hy i
  · rw [unitMinorSolve_of_notMem_range M col y hj, integerNorm_zero]
    exact hB

theorem integerNorm_unitMinorSolve_le_sup {I J : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] (M : Matrix I J 𝒪[L]) (col : I ↪ J) (y : I → 𝒪[L]) (j : J) :
    integerNorm (unitMinorSolve M col y j) ≤
      ((Finset.univ.sup fun i ↦
        (⟨integerNorm (y i), integerNorm_nonneg (y i)⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by
  refine integerNorm_unitMinorSolve_le M col y (NNReal.coe_nonneg _) (fun i ↦ ?_) j
  change ((⟨integerNorm (y i), integerNorm_nonneg (y i)⟩ : ℝ≥0) : ℝ) ≤ _
  exact_mod_cast Finset.le_sup
    (f := fun i ↦ (⟨integerNorm (y i), integerNorm_nonneg (y i)⟩ : ℝ≥0)) (Finset.mem_univ i)

theorem exists_integerNorm_unitMinorSolve_le {I J : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] [Nonempty I] (M : Matrix I J 𝒪[L]) (col : I ↪ J) (y : I → 𝒪[L]) (j : J) :
    ∃ i : I, integerNorm (unitMinorSolve M col y j) ≤ integerNorm (y i) := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ integerNorm (y i))
    Finset.univ_nonempty
  exact ⟨i₀, integerNorm_unitMinorSolve_le M col y (integerNorm_nonneg (y i₀))
    (fun i ↦ hi₀ i (Finset.mem_univ i)) j⟩

theorem sup_integerNorm_unitMinorSolve_eq {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {M : Matrix I J 𝒪[L]} {col : I ↪ J} (hcol : IsUnit (M.submatrix id col).det)
    (y : I → 𝒪[L]) :
    Finset.univ.sup (fun j ↦ (⟨integerNorm (unitMinorSolve M col y j),
        integerNorm_nonneg _⟩ : ℝ≥0)) =
      Finset.univ.sup (fun i ↦ (⟨integerNorm (y i), integerNorm_nonneg _⟩ : ℝ≥0)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j _ ↦ ?_
    exact_mod_cast integerNorm_unitMinorSolve_le_sup M col y j
  · refine Finset.sup_le fun i _ ↦ ?_
    have hmy : y i = (M *ᵥ unitMinorSolve M col y) i := by
      rw [mulVec_unitMinorSolve hcol y]
    have hle := integerNorm_mulVec_le_sup M (unitMinorSolve M col y) i
    rw [← hmy] at hle
    exact_mod_cast hle

theorem HasUnitMaximalMinor.exists_mulVec_eq_and_norm_le {I J : Type*} [Fintype I]
    [DecidableEq I] [Fintype J] {M : Matrix I J 𝒪[L]} (hM : HasUnitMaximalMinor M)
    (y : I → 𝒪[L]) :
    ∃ x : J → 𝒪[L], M *ᵥ x = y ∧
      (∀ {B : ℝ}, 0 ≤ B → (∀ i, integerNorm (y i) ≤ B) → ∀ j, integerNorm (x j) ≤ B) ∧
      (∀ j, integerNorm (x j) ≤
        ((Finset.univ.sup fun i ↦
          (⟨integerNorm (y i), integerNorm_nonneg (y i)⟩ : ℝ≥0) : ℝ≥0) : ℝ)) := by
  classical
  rcases hM with ⟨col, hcol⟩
  refine ⟨unitMinorSolve M col y, mulVec_unitMinorSolve hcol y, ?_, ?_⟩
  · intro B hB hy j
    exact integerNorm_unitMinorSolve_le M col y hB hy j
  · intro j
    exact integerNorm_unitMinorSolve_le_sup M col y j

/-- Combined right-inverse solver preserving both `π ^ k`-divisibility and ultrametric bounds. -/
theorem HasUnitMaximalMinor.exists_mulVec_eq_and_pow_dvd_and_norm_le {I J : Type*} [Fintype I]
    [DecidableEq I] [Fintype J] {M : Matrix I J 𝒪[L]} (hM : HasUnitMaximalMinor M)
    (π : 𝒪[L]) (y : I → 𝒪[L]) :
    ∃ x : J → 𝒪[L], M *ᵥ x = y ∧
      (∀ k : ℕ, (∀ i, π ^ k ∣ y i) ↔ (∀ j, π ^ k ∣ x j)) ∧
      (∀ {B : ℝ}, 0 ≤ B → (∀ i, integerNorm (y i) ≤ B) → ∀ j, integerNorm (x j) ≤ B) ∧
      (∀ j, integerNorm (x j) ≤
        ((Finset.univ.sup fun i ↦
          (⟨integerNorm (y i), integerNorm_nonneg (y i)⟩ : ℝ≥0) : ℝ≥0) : ℝ)) := by
  classical
  rcases hM with ⟨col, hcol⟩
  refine ⟨unitMinorSolve M col y, mulVec_unitMinorSolve hcol y,
    fun k ↦ pow_dvd_unitMinorSolve_iff hcol, ?_, ?_⟩
  · intro B hB hy j
    exact integerNorm_unitMinorSolve_le M col y hB hy j
  · intro j
    exact integerNorm_unitMinorSolve_le_sup M col y j

end SolveNorm

end UnitMinorSolve

section KernelCounterexamples

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- Counterexample on `Matrix (Fin 1) (Fin 2) 𝒪[L]` showing that a non-square matrix with a unit
maximal minor can annihilate a vector of norm `1`. -/
theorem exists_hasUnitMaximalMinor_mulVec_eq_zero_ne_zero :
    ∃ (M : Matrix (Fin 1) (Fin 2) 𝒪[L]) (x : Fin 2 → 𝒪[L]),
      HasUnitMaximalMinor M ∧ M *ᵥ x = 0 ∧ x ≠ 0 ∧
        (∃ j : Fin 2, integerNorm (x j) = 1) ∧ ∀ i : Fin 1, integerNorm ((M *ᵥ x) i) = 0 := by
  let M : Matrix (Fin 1) (Fin 2) 𝒪[L] := Matrix.of ![![(1 : 𝒪[L]), 0]]
  let x : Fin 2 → 𝒪[L] := ![(0 : 𝒪[L]), 1]
  have hunit : HasUnitMaximalMinor M := by
    refine ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
    rw [Matrix.det_unique]
    change IsUnit (M 0 0)
    simp [M, isUnit_one]
  have hmul : M *ᵥ x = 0 := by
    ext i
    fin_cases i
    simp [M, x, Matrix.mulVec, dotProduct]
  have hx0 : x ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [x] at h1
  refine ⟨M, x, hunit, hmul, hx0, ⟨1, by simp [x]⟩, fun i ↦ ?_⟩
  simp [hmul]

/-- Whenever `Nat.card ↥𝒜 < (BetaSet n r p).card` for a finite set `𝒜`, the interpolation matrix
`WMatrix S r 𝒜` has a nonzero kernel vector `x` over `𝒪[L]`, so its ultrametric supremum norm
strictly exceeds `0` while `WMatrix S r 𝒜 *ᵥ x = 0`. -/
theorem exists_nonzero_ker_WMatrix_of_card_lt {p n : ℕ} {π : 𝒪[L]}
    (S : PiDeltaStructure p L π n) (r : ℕ) (𝒜 : Set 𝒪[L]) [Finite ↥𝒜]
    (hcard : Nat.card ↥𝒜 < (BetaSet n r p).card) :
    ∃ x : ↥(BetaSet n r p) → 𝒪[L], x ≠ 0 ∧ WMatrix S r 𝒜 *ᵥ x = 0 ∧
      (∃ β : ↥(BetaSet n r p), 0 < integerNorm (x β)) ∧
      ∀ a : ↥𝒜, integerNorm ((WMatrix S r 𝒜 *ᵥ x) a) = 0 := by
  classical
  let _ : Fintype ↥𝒜 := Fintype.ofFinite ↥𝒜
  let W_L : Matrix ↥𝒜 ↥(BetaSet n r p) L := (WMatrix S r 𝒜).map (algebraMap 𝒪[L] L)
  let f : (↥(BetaSet n r p) → L) →ₗ[L] (↥𝒜 → L) := Matrix.mulVecLin W_L
  have hfin : Module.finrank L (↥𝒜 → L) < Module.finrank L (↥(BetaSet n r p) → L) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card, Fintype.card_coe]
    exact hcard
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    exact not_le_of_gt hfin (LinearMap.finrank_le_finrank_of_injective hinj)
  have hv : ∃ v : ↥(BetaSet n r p) → L, v ≠ 0 ∧ f v = 0 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
    push Not at hnot_inj
    obtain ⟨v, hker, hv0⟩ := hnot_inj
    exact ⟨v, hv0, LinearMap.mem_ker.mp hker⟩
  rcases hv with ⟨v, hv0, hfv⟩
  obtain ⟨⟨b, hb⟩, hbv⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors 𝒪[L]) (Finset.univ.image v)
  choose g hg using hbv
  let x : ↥(BetaSet n r p) → 𝒪[L] :=
    fun β ↦ g (v β) (Finset.mem_image_of_mem v (Finset.mem_univ β))
  have hx_coe (β : ↥(BetaSet n r p)) :
      algebraMap 𝒪[L] L (x β) = algebraMap 𝒪[L] L b * v β := by
    have h1 := hg (v β) (Finset.mem_image_of_mem v (Finset.mem_univ β))
    simpa [x, Algebra.smul_def] using h1
  have hx0 : x ≠ 0 := by
    intro hx
    apply hv0
    ext β
    have h1 := congrArg (algebraMap 𝒪[L] L) (congrFun hx β)
    rw [Pi.zero_apply, map_zero, hx_coe, mul_eq_zero] at h1
    exact h1.resolve_left
      ((map_ne_zero_iff (algebraMap 𝒪[L] L) (IsFractionRing.injective 𝒪[L] L)).2
        (nonZeroDivisors.ne_zero hb))
  have hmul : WMatrix S r 𝒜 *ᵥ x = 0 := by
    funext a
    rw [Pi.zero_apply]
    apply IsFractionRing.injective 𝒪[L] L
    rw [map_zero]
    have hcalc : algebraMap 𝒪[L] L ((WMatrix S r 𝒜 *ᵥ x) a) =
        algebraMap 𝒪[L] L b * f v a := by
      simp only [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, W_L,
        Matrix.map_apply, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hx_coe]
      ring
    rw [hcalc, hfv, Pi.zero_apply, mul_zero]
  obtain ⟨β₀, hβ₀⟩ := Function.ne_iff.mp hx0
  refine ⟨x, hx0, hmul, ⟨β₀, integerNorm_pos_iff.mpr hβ₀⟩, fun a ↦ ?_⟩
  simp [hmul]

theorem exists_nonzero_ker_WMatrix_two_two {p : ℕ} [hp : Fact p.Prime] [Algebra ℚ_[p] L]
    [ValuativeExtension ℚ_[p] L] (htot : TauCeti.IsTotallyRamified ℚ_[p] L) {π : 𝒪[L]}
    (hπ : Irreducible π) (S : PiDeltaStructure p L π 2) {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π 2 𝒜) :
    ∃ x : ↥(BetaSet 2 2 p) → 𝒪[L], x ≠ 0 ∧ WMatrix S 2 𝒜 *ᵥ x = 0 ∧
      (∃ β : ↥(BetaSet 2 2 p), 0 < integerNorm (x β)) ∧
      ∀ a : ↥𝒜, integerNorm ((WMatrix S 2 𝒜 *ᵥ x) a) = 0 := by
  have : Finite ↥𝒜 := (h𝒜.finite hπ).to_subtype
  have hcard : Nat.card ↥𝒜 < (BetaSet 2 2 p).card := by
    rw [h𝒜.natCard_eq_pow htot hπ, card_BetaSet, card_wordsLt]
    have hsum : (∑ k ∈ Finset.range 2, 2 ^ k) = 3 := by decide
    rw [hsum]
    exact Nat.pow_lt_pow_right hp.out.one_lt (by decide)
  exact exists_nonzero_ker_WMatrix_of_card_lt S 2 𝒜 hcard

end KernelCounterexamples

end Papers.arxiv_2608_19612
