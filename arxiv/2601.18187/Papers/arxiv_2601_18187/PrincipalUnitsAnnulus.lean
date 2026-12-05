module

/- Source paper attribution (adapted work):
Mabud Ali Sarkar, "On the Image of the p-adic Logarithm on Annuli of Principal Units",
arXiv:2601.18187v1 (2026-01-26), https://arxiv.org/abs/2601.18187.
Copyright (c) 2026 Mabud Ali Sarkar (retained under CC BY 4.0).
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Source material is provided without warranties (CC BY 4.0 Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint.
Distributed without endorsement by the original creator. -/

public import PaperLib.NumberTheory.LocalField.CyclotomicRamification
public import PaperLib.NumberTheory.LocalField.PrincipalLogarithm
public import Papers.arxiv_2601_18187.DeepUnitLog
public import Papers.arxiv_2601_18187.InductiveDigits
public import Papers.arxiv_2601_18187.QuadraticLogExpansion

/-!
# Image of the $p$-adic Logarithm on Annuli of Principal Units

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of
the main annulus image and fiber-cardinality theorems (Section 2, Theorem ) from
Mabud Ali Sarkar, *On the Image of the $p$-adic Logarithm on Annuli of Principal Units*
(`main.tex`, `arXiv:2601.18187v1`).

This module builds on and re-exports:
* `Papers.arxiv_2601_18187.DeepUnitLog`: Section 1 (`\eqref{eq1}`) deep-unit isomorphism
  $\log_p : U(K, r) \simeq \mathfrak{m}_K^r$ for $r > e(K/\mathbb{Q}_p)/(p - 1)$, $r = 2$
  specialization for $K = \mathbb{Q}_p(\zeta_p)$, and non-injectivity on $U(K, 1)$.
* `Papers.arxiv_2601_18187.InductiveDigits`: convergent $\pi$-adic digit-series principal-unit
  builders and inductive Hensel-style digit determination for Appendix Lemma .
* `Papers.arxiv_2601_18187.QuadraticLogExpansion`: Section 2 explicit $\pi$-adic expansion
  $\log_p(u) \equiv (a_2 - a_1^2/2)\pi^2 \pmod{\mathfrak{m}_K^3}$ for $p \ge 3$, containment
  $\log_p(U(K, 1)) \subseteq \mathfrak{m}_K^2$ for all primes $p$, non-surjectivity onto
  $\mathfrak{m}_K$, and quadratic-residue preimage counts modulo $p$.

Using the inductive digit-determination theorem from `Papers.arxiv_2601_18187.InductiveDigits`,
we prove that for every prime $p$ and $K = \mathbb{Q}_p(\zeta_p)$, `NormedSpace.log` maps the
principal-unit annulus $U(K, 1) \setminus U(K, 2) = (1 + \mathfrak{m}_K) \setminus
(1 + \mathfrak{m}_K^2)$ surjectively and $(p - 1)$-to-$1$ onto $\mathfrak{m}_K^2$, and record the
literal set identifications $U(K, i + 1) = 1 + \mathfrak{m}_K^{i + 1}$,
$U(K, 1) \setminus U(K, 2) = (1 + \mathfrak{m}_K) \setminus (1 + \mathfrak{m}_K^2)$, and
$\log_p(1 + \mathfrak{m}_K^r) = \mathfrak{m}_K^r$ for $r > e(K/\mathbb{Q}_p)/(p - 1)$.

## Main declarations

* `Papers.arxiv_2601_18187.coe_unitFiltration_succ_eq_one_add_maximalIdeal_pow`,
  `Papers.arxiv_2601_18187.coe_unitFiltration_one_eq_one_add_maximalIdeal`,
  `Papers.arxiv_2601_18187.coe_unitFiltration_two_eq_one_add_maximalIdeal_sq`,
  `Papers.arxiv_2601_18187.coe_unitFiltration_one_diff_two_eq`: literal set identifications
  $U(K, i + 1) = 1 + \mathfrak{m}_K^{i + 1}$, $U(K, 1) = 1 + \mathfrak{m}_K$,
  $U(K, 2) = 1 + \mathfrak{m}_K^2$, and
  $U(K, 1) \setminus U(K, 2) = (1 + \mathfrak{m}_K) \setminus (1 + \mathfrak{m}_K^2)$ in $K$.
* `Papers.arxiv_2601_18187.log_image_one_add_maximalIdeal_pow_of_div_lt`: literal set-image
  equality $\log_p(1 + \mathfrak{m}_K^r) = \mathfrak{m}_K^r$ whenever
  $e(K/\mathbb{Q}_p)/(p - 1) < r$.
* `Papers.arxiv_2601_18187.image_log_unitFiltration_one_diff_two_eq_maximalIdeal_sq`,
  `Papers.arxiv_2601_18187.image_log_one_add_maximalIdeal_diff_sq_eq_maximalIdeal_sq`,
  `Papers.arxiv_2601_18187.natCard_preimage_log_unitFiltration_one_diff_two`,
  `Papers.arxiv_2601_18187.natCard_preimage_log_one_add_maximalIdeal_diff_sq`: surjectivity and
  exact $(p - 1)$-to-$1$ fiber cardinality on the annulus (both in `unitFiltration` form and
  literal $(1 + \mathfrak{m}_K) \setminus (1 + \mathfrak{m}_K^2)$ form).
* `Papers.arxiv_2601_18187.cyclotomicField_three_annulus_log_witness`: concrete non-vacuity
  witness on `CyclotomicField 3 ℚ_[3]`.

## Source correspondence

* `main.tex` (`arXiv:2601.18187v1`):
  - Section 1 (`\eqref{eq1}`, `L113–L123`): re-exported from `Papers.arxiv_2601_18187.DeepUnitLog`
    and `Papers.arxiv_2601_18187.QuadraticLogExpansion`, with literal set form in
    `Papers.arxiv_2601_18187.log_image_one_add_maximalIdeal_pow_of_div_lt`.
  - Section 2 (, `L128–L178`): explicit expansion and residue counts in
    `Papers.arxiv_2601_18187.QuadraticLogExpansion`; annulus image and $(p - 1)$-to-$1$ fibers via
    `Papers.arxiv_2601_18187.coe_unitFiltration_one_eq_one_add_maximalIdeal`,
    `Papers.arxiv_2601_18187.coe_unitFiltration_one_diff_two_eq`,
    `Papers.arxiv_2601_18187.image_log_unitFiltration_one_diff_two_eq_maximalIdeal_sq`,
    `Papers.arxiv_2601_18187.image_log_one_add_maximalIdeal_diff_sq_eq_maximalIdeal_sq`,
    `Papers.arxiv_2601_18187.natCard_preimage_log_unitFiltration_one_diff_two`, and
    `Papers.arxiv_2601_18187.natCard_preimage_log_one_add_maximalIdeal_diff_sq`.
  - Appendix Lemma  (`L237–L325`): re-exported from
    `Papers.arxiv_2601_18187.InductiveDigits` (`log_partialSum_succ_sub_mem_maximalIdeal_pow`,
    `existsUnique_next_digit_partialSum_log_congr`,
    `existsUnique_padicDigits_log_eq_of_digit_one`, and
    `exists_unitFiltration_one_not_two_log_eq_of_mem_maximalIdeal_sq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18187

open Filter Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField NormedSpace TauCeti
open scoped Nat


section MainTheorems

/-- For every `i : ℕ`, the subgroup `unitFiltration K (i + 1)` viewed in `K` equals
`1 + 𝓂[K] ^ (i + 1)`. -/
theorem coe_unitFiltration_succ_eq_one_add_maximalIdeal_pow (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (i : ℕ) :
    {((u : Kˣ) : K) | u ∈ unitFiltration K (i + 1)} =
      {x : K | ∃ m ∈ 𝓂[K] ^ (i + 1), x = 1 + (m : K)} := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hwu⟩ := mem_unitFiltration_iff_exists.mp hu
    refine ⟨(w : 𝒪[K]) - 1, hw, ?_⟩
    rw [← hwu]
    push_cast
    ring
  · rintro ⟨m, hm, rfl⟩
    have hres : residue 𝒪[K] (1 + m) = 1 := by
      rw [map_add, map_one, (IsLocalRing.residue_eq_zero_iff m).mpr
        (Ideal.pow_le_self (Nat.succ_ne_zero i) hm), add_zero]
    have hx_unit : IsUnit (1 + m) :=
      (IsLocalRing.residue_ne_zero_iff_isUnit (1 + m)).mp (by rw [hres]; exact one_ne_zero)
    let uK : Kˣ := Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) hx_unit.unit
    have huK : uK ∈ unitFiltration K (i + 1) :=
      mem_unitFiltration_iff_exists.mpr ⟨hx_unit.unit, by
        rw [IsUnit.unit_spec, add_sub_cancel_left]
        exact hm, rfl⟩
    exact ⟨uK, huK, by
      change ((hx_unit.unit : 𝒪[K]) : K) = 1 + (m : K)
      rw [IsUnit.unit_spec, Subring.coe_add, Subring.coe_one]⟩

/-- The principal-unit group `unitFiltration K 1` viewed in `K` equals `1 + 𝓂[K]`. -/
theorem coe_unitFiltration_one_eq_one_add_maximalIdeal (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    {((u : Kˣ) : K) | u ∈ unitFiltration K 1} = {x : K | ∃ m ∈ 𝓂[K], x = 1 + (m : K)} := by
  have h := coe_unitFiltration_succ_eq_one_add_maximalIdeal_pow K 0
  rwa [zero_add, pow_one] at h

/-- The depth-two principal-unit group `unitFiltration K 2` viewed in `K` equals
`1 + 𝓂[K] ^ 2`. -/
theorem coe_unitFiltration_two_eq_one_add_maximalIdeal_sq (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    {((u : Kˣ) : K) | u ∈ unitFiltration K 2} =
      {x : K | ∃ m ∈ 𝓂[K] ^ 2, x = 1 + (m : K)} :=
  coe_unitFiltration_succ_eq_one_add_maximalIdeal_pow K 1

/-- The principal-unit annulus `U(K, 1) \ U(K, 2)` viewed in `K` equals
`(1 + 𝓂_K) \ (1 + 𝓂_K^2)`. -/
theorem coe_unitFiltration_one_diff_two_eq (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    {((u : Kˣ) : K) | u ∈ (unitFiltration K 1 : Set Kˣ) \ (unitFiltration K 2 : Set Kˣ)} =
      {x : K | ∃ m ∈ 𝓂[K], x = 1 + (m : K)} \
      {x : K | ∃ m ∈ 𝓂[K] ^ 2, x = 1 + (m : K)} := by
  rw [← coe_unitFiltration_one_eq_one_add_maximalIdeal K,
    ← coe_unitFiltration_two_eq_one_add_maximalIdeal_sq K]
  ext x
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    refine ⟨⟨u, hu1, rfl⟩, ?_⟩
    rintro ⟨v, hv2, hvu⟩
    exact hu2 (Units.ext hvu ▸ hv2)
  · rintro ⟨⟨u, hu1, rfl⟩, hnot2⟩
    exact ⟨u, ⟨hu1, fun hu2 ↦ hnot2 ⟨u, hu2, rfl⟩⟩, rfl⟩

/-- Set-image equality `log_p(1 + 𝓂_K^r) = 𝓂_K^r` whenever
`absoluteRamificationIndex K p / (p - 1) < r`. -/
theorem log_image_one_add_maximalIdeal_pow_of_div_lt (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime]
    [FinitePadicExtension K p] {r : ℕ}
    (hr : (absoluteRamificationIndex K p : ℚ) / ((p : ℚ) - 1) < (r : ℚ)) :
    NormedSpace.log '' {x : K | ∃ m ∈ 𝓂[K] ^ r, x = 1 + (m : K)} =
      {((x : 𝒪[K]) : K) | x ∈ 𝓂[K] ^ r} := by
  have he : (0 : ℚ) < absoluteRamificationIndex K p :=
    Nat.cast_pos.mpr (absoluteRamificationIndex_pos (K := K) (p := p))
  have hp : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    linarith
  have hr_pos : 0 < r := by
    have h0r : (0 : ℚ) < r := lt_trans (div_pos he hp) hr
    exact_mod_cast h0r
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
  rw [← coe_unitFiltration_succ_eq_one_add_maximalIdeal_pow K i]
  exact log_image_unitFiltration_of_div_lt K p hr

/-- **Annulus image theorem:** for every prime `p` and `K = ℚ_[p](ζ_p)`, `NormedSpace.log` maps
the principal-unit annulus `(1 + 𝓂_K) \ (1 + 𝓂_K^2)` onto `𝓂_K^2`. -/
theorem image_log_unitFiltration_one_diff_two_eq_maximalIdeal_sq (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    NormedSpace.log '' {((u : Kˣ) : K) | u ∈ (unitFiltration K 1 : Set Kˣ) \
      (unitFiltration K 2 : Set Kˣ)} = {((x : 𝒪[K]) : K) | x ∈ 𝓂[K] ^ 2} := by
  ext z
  constructor
  · rintro ⟨_, ⟨u, ⟨hu1, _⟩, rfl⟩, rfl⟩
    exact log_unitFiltration_one_mem_maximalIdeal_sq p K hu1
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu1, hu2, hulog⟩ := exists_unitFiltration_one_not_two_log_eq_of_mem_maximalIdeal_sq
      p K hy
    exact ⟨(u : K), ⟨u, ⟨hu1, hu2⟩, rfl⟩, hulog⟩

/-- **Annulus image theorem (`1 + 𝓂_K` form):** for every prime `p` and `K = ℚ_[p](ζ_p)`,
`NormedSpace.log` maps `(1 + 𝓂_K) \ (1 + 𝓂_K^2)` onto `𝓂_K^2` (`main.tex` Theorem ).
-/
theorem image_log_one_add_maximalIdeal_diff_sq_eq_maximalIdeal_sq (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    NormedSpace.log '' ({x : K | ∃ m ∈ 𝓂[K], x = 1 + (m : K)} \
      {x : K | ∃ m ∈ 𝓂[K] ^ 2, x = 1 + (m : K)}) = {((x : 𝒪[K]) : K) | x ∈ 𝓂[K] ^ 2} := by
  rw [← coe_unitFiltration_one_diff_two_eq K]
  exact image_log_unitFiltration_one_diff_two_eq_maximalIdeal_sq p K

/-- **Exact `(p - 1)`-to-1 fiber cardinality:** for every prime `p`, `K = ℚ_[p](ζ_p)`, and
`y ∈ 𝓂[K] ^ 2`, there are exactly `p - 1` elements `u ∈ U(K, 1) \ U(K, 2)` satisfying
`NormedSpace.log (u : K) = (y : K)`. -/
theorem natCard_preimage_log_unitFiltration_one_diff_two (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K]
    {y : 𝒪[K]} (hy : y ∈ 𝓂[K] ^ 2) :
    Nat.card {u : unitFiltration K 1 //
      (u : Kˣ) ∉ unitFiltration K 2 ∧ NormedSpace.log ((u : Kˣ) : K) = (y : K)} = p - 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hcard := natCard_residueField_cyclotomic_prime p K
  let Fib := {u : unitFiltration K 1 //
    (u : Kˣ) ∉ unitFiltration K 2 ∧ NormedSpace.log ((u : Kˣ) : K) = (y : K)}
  let seqOf : {d₁ : Fin p // d₁ ≠ 0} → ℕ → Fin p := fun d₁ ↦
    (existsUnique_padicDigits_log_eq_of_digit_one p K hπ hy d₁.1).choose
  have hseqOf_spec (d₁ : {d₁ : Fin p // d₁ ≠ 0}) :
      seqOf d₁ 0 = 1 ∧ seqOf d₁ 1 = d₁.1 ∧
      NormedSpace.log (∑' n, ((seqOf d₁ n : ℕ) : K) * (π : K) ^ n) = (y : K) :=
    (existsUnique_padicDigits_log_eq_of_digit_one p K hπ hy d₁.1).choose_spec.1
  let e : {d₁ : Fin p // d₁ ≠ 0} ≃ Fib :=
    { toFun := fun d₁ ↦
        let u := principalUnitOfDigits hcard hπ (hseqOf_spec d₁).1
        ⟨u, (mem_unitFiltration_one_not_two_iff_padicDigit hcard hπ u).mpr
          (by rw [padicDigit_principalUnitOfDigits, (hseqOf_spec d₁).2.1]; exact d₁.2),
          by rw [coe_principalUnitOfDigits, (hseqOf_spec d₁).2.2]⟩
      invFun := fun ⟨u, hu2, _⟩ ↦
        ⟨padicDigit hcard hπ 1 ((unitFiltrationToIntegerUnits 1 u : 𝒪[K]ˣ) : 𝒪[K]),
          (mem_unitFiltration_one_not_two_iff_padicDigit hcard hπ u).mp hu2⟩
      left_inv := fun d₁ ↦ Subtype.ext <| by
        dsimp only
        rw [padicDigit_principalUnitOfDigits, (hseqOf_spec d₁).2.1]
      right_inv := fun ⟨u, hu2, hulog⟩ ↦ Subtype.ext <| Subtype.ext <| Units.ext <| by
        let x₀ : 𝒪[K] := ((unitFiltrationToIntegerUnits 1 u : 𝒪[K]ˣ) : 𝒪[K])
        let d₁ : {d₁ : Fin p // d₁ ≠ 0} :=
          ⟨padicDigit hcard hπ 1 x₀,
            (mem_unitFiltration_one_not_two_iff_padicDigit hcard hπ u).mp hu2⟩
        let b : ℕ → Fin p := fun n ↦ padicDigit hcard hπ n x₀
        have hb_eq : b = seqOf d₁ :=
          (existsUnique_padicDigits_log_eq_of_digit_one p K hπ hy d₁.1).unique
            ⟨by
              have hres : residue 𝒪[K] x₀ = 1 :=
                (mem_unitFiltration_one_iff_residue_eq_one (unitFiltrationToIntegerUnits 1 u)).mp
                  (by rw [unitsMap_subtype_unitFiltrationToIntegerUnits]; exact u.2)
              dsimp only [b]
              rw [padicDigit_zero, eq_padicDigitZero_iff,
                show ((1 : Fin p) : ℕ) = 1 from Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt,
                Nat.cast_one, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, hres, sub_self],
              rfl, by
              rw [tsum_coe_padicDigit hcard hπ x₀, coe_unitFiltrationToIntegerUnits, hulog]⟩
            (hseqOf_spec d₁)
        rw [coe_principalUnitOfDigits, coe_tsum_natCast_mul_pow hπ, ← hb_eq, tsum_padicDigit,
          coe_unitFiltrationToIntegerUnits] }
  rw [← Nat.card_congr e, Nat.card_congr (finPosEquivUnitsZMod p), Nat.card_eq_fintype_card,
    ZMod.card_units]

/-- **Exact `(p - 1)`-to-1 fiber cardinality (`1 + 𝓂_K` form):** for every prime `p`,
`K = ℚ_[p](ζ_p)`, and `y ∈ 𝓂[K] ^ 2`, there are exactly `p - 1` elements
`x ∈ (1 + 𝓂_K) \ (1 + 𝓂_K^2)` satisfying `NormedSpace.log x = (y : K)`. -/
theorem natCard_preimage_log_one_add_maximalIdeal_diff_sq (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K]
    {y : 𝒪[K]} (hy : y ∈ 𝓂[K] ^ 2) :
    Nat.card {x : K //
      x ∈ ({x : K | ∃ m ∈ 𝓂[K], x = 1 + (m : K)} \
        {x : K | ∃ m ∈ 𝓂[K] ^ 2, x = 1 + (m : K)}) ∧
      NormedSpace.log x = (y : K)} = p - 1 := by
  let FibU := {u : unitFiltration K 1 //
    (u : Kˣ) ∉ unitFiltration K 2 ∧ NormedSpace.log ((u : Kˣ) : K) = (y : K)}
  let FibX := {x : K //
    x ∈ ({x : K | ∃ m ∈ 𝓂[K], x = 1 + (m : K)} \
      {x : K | ∃ m ∈ 𝓂[K] ^ 2, x = 1 + (m : K)}) ∧
    NormedSpace.log x = (y : K)}
  have hmem_iff (x : K) :
      x ∈ {((u : Kˣ) : K) | u ∈ (unitFiltration K 1 : Set Kˣ) \
        (unitFiltration K 2 : Set Kˣ)} ↔
      x ∈ ({x : K | ∃ m ∈ 𝓂[K], x = 1 + (m : K)} \
        {x : K | ∃ m ∈ 𝓂[K] ^ 2, x = 1 + (m : K)}) := by
    rw [coe_unitFiltration_one_diff_two_eq K]
  let e : FibU ≃ FibX :=
    { toFun := fun ⟨u, hu2, hulog⟩ ↦
        ⟨((u : Kˣ) : K), (hmem_iff ((u : Kˣ) : K)).mp ⟨(u : Kˣ), ⟨u.2, hu2⟩, rfl⟩, hulog⟩
      invFun := fun ⟨x, hx, hxlog⟩ ↦
        let h := (hmem_iff x).mpr hx
        ⟨⟨h.choose, h.choose_spec.1.1⟩, h.choose_spec.1.2, by rw [h.choose_spec.2, hxlog]⟩
      left_inv := fun ⟨u, hu2, _⟩ ↦ Subtype.ext <| Subtype.ext <| Units.ext <| by
        dsimp only
        exact ((hmem_iff ((u : Kˣ) : K)).mpr
          ((hmem_iff ((u : Kˣ) : K)).mp ⟨(u : Kˣ), ⟨u.2, hu2⟩, rfl⟩)).choose_spec.2
      right_inv := fun ⟨x, hx, _⟩ ↦ Subtype.ext <| by
        dsimp only
        exact ((hmem_iff x).mpr hx).choose_spec.2 }
  rw [← Nat.card_congr e]
  exact natCard_preimage_log_unitFiltration_one_diff_two p K hy

end MainTheorems

/-! ### 2. Concrete `[Nontrivial]` witness on `CyclotomicField 3 ℚ_[3]` -/

section ConcreteWitness

/-- **Concrete witness on `CyclotomicField 3 ℚ_[3]`:** equips `L := CyclotomicField 3 ℚ_[3]`
with its canonical local-field and `FinitePadicExtension L 3` structures and verifies that `L`
and `U(L, 1) \ U(L, 2)` are nonempty/nontrivial,
`log_3(U(L, 1) \ U(L, 2)) = 𝓂_L^2 = log_3(U(L, 2))`,
`log_3` fails to be injective on `U(L, 1)` or surjective onto `𝓂_L`, and every element of
`𝓂_L^2` has exact fiber cardinality `2` in `U(L, 1) \ U(L, 2)`. -/
theorem cyclotomicField_three_annulus_log_witness :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (_ : ValuativeRel (CyclotomicField 3 ℚ_[3]))
      (_ : TopologicalSpace (CyclotomicField 3 ℚ_[3]))
      (_ : IsNonarchimedeanLocalField (CyclotomicField 3 ℚ_[3]))
      (_ : ValuativeExtension ℚ_[3] (CyclotomicField 3 ℚ_[3]))
      (_ : FinitePadicExtension (CyclotomicField 3 ℚ_[3]) 3),
      let _ := (isProP_unitFiltration_one (CyclotomicField 3 ℚ_[3]) 3).module
      let _ := integerIdealPadicIntModule (CyclotomicField 3 ℚ_[3]) 3
        𝓂[CyclotomicField 3 ℚ_[3]]
      Nontrivial (CyclotomicField 3 ℚ_[3]) ∧
      Nontrivial (unitFiltration (CyclotomicField 3 ℚ_[3]) 1) ∧
      (∃ u : unitFiltration (CyclotomicField 3 ℚ_[3]) 1,
        (u : (CyclotomicField 3 ℚ_[3])ˣ) ∉ unitFiltration (CyclotomicField 3 ℚ_[3]) 2) ∧
      NormedSpace.log '' {((u : (CyclotomicField 3 ℚ_[3])ˣ) : CyclotomicField 3 ℚ_[3]) |
        u ∈ (unitFiltration (CyclotomicField 3 ℚ_[3]) 1 : Set _) \
          (unitFiltration (CyclotomicField 3 ℚ_[3]) 2 : Set _)} =
        {((x : 𝒪[CyclotomicField 3 ℚ_[3]]) : CyclotomicField 3 ℚ_[3]) |
          x ∈ 𝓂[CyclotomicField 3 ℚ_[3]] ^ 2} ∧
      NormedSpace.log '' {((u : (CyclotomicField 3 ℚ_[3])ˣ) : CyclotomicField 3 ℚ_[3]) |
        u ∈ unitFiltration (CyclotomicField 3 ℚ_[3]) 2} =
        {((x : 𝒪[CyclotomicField 3 ℚ_[3]]) : CyclotomicField 3 ℚ_[3]) |
          x ∈ 𝓂[CyclotomicField 3 ℚ_[3]] ^ 2} ∧
      ¬ Function.Injective (fun u : unitFiltration (CyclotomicField 3 ℚ_[3]) 1 ↦
        NormedSpace.log ((u : (CyclotomicField 3 ℚ_[3])ˣ) : CyclotomicField 3 ℚ_[3])) ∧
      (∃ he : absoluteRamificationIndex (CyclotomicField 3 ℚ_[3]) 3 ≤ 3 - 1,
        ¬ Function.Surjective (unitFiltrationOneLogMaximalIdealMap (CyclotomicField 3 ℚ_[3]) 3
          he)) ∧
      ∀ y ∈ 𝓂[CyclotomicField 3 ℚ_[3]] ^ 2,
        Nat.card {u : unitFiltration (CyclotomicField 3 ℚ_[3]) 1 //
          (u : (CyclotomicField 3 ℚ_[3])ˣ) ∉ unitFiltration (CyclotomicField 3 ℚ_[3]) 2 ∧
          NormedSpace.log ((u : (CyclotomicField 3 ℚ_[3])ˣ) : CyclotomicField 3 ℚ_[3]) =
            (y : CyclotomicField 3 ℚ_[3])} = 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcyc : IsCyclotomicExtension {3} ℚ_[3] (CyclotomicField 3 ℚ_[3]) := inferInstance
  obtain ⟨vL, tL, hLF, hVE, _, hnt, _, _, _, _, _, _, _, _, hu_ex⟩ :=
    exists_localField_cyclotomicField_three
  let _ := vL
  let _ := tL
  let _ := hLF
  let _ := hVE
  let hFPE : FinitePadicExtension (CyclotomicField 3 ℚ_[3]) 3 :=
    @cyclotomicPrimeFinitePadicExtension 3 _ (CyclotomicField 3 ℚ_[3]) _ vL tL hLF
      (CyclotomicField.algebra 3 ℚ_[3]) hVE hcyc
  let _ := hFPE
  let _ := (isProP_unitFiltration_one (CyclotomicField 3 ℚ_[3]) 3).module
  let _ := integerIdealPadicIntModule (CyclotomicField 3 ℚ_[3]) 3 𝓂[CyclotomicField 3 ℚ_[3]]
  have hntU : Nontrivial (unitFiltration (CyclotomicField 3 ℚ_[3]) 1) := by
    obtain ⟨u, hu2⟩ := hu_ex
    exact ⟨⟨u, 1, fun h1 ↦ hu2 (h1 ▸ (unitFiltration _ 2).one_mem)⟩⟩
  refine ⟨vL, tL, hLF, hVE, hFPE, hnt, hntU, hu_ex,
    image_log_unitFiltration_one_diff_two_eq_maximalIdeal_sq 3 (CyclotomicField 3 ℚ_[3]),
    log_image_unitFiltration_two_cyclotomic_prime 3 (CyclotomicField 3 ℚ_[3]),
    not_injective_log_unitFiltration_one_cyclotomic_prime 3 (CyclotomicField 3 ℚ_[3]),
    ⟨(absoluteRamificationIndex_cyclotomic_prime 3 (CyclotomicField 3 ℚ_[3])).le,
      @not_surjective_log_unitFiltration_one_to_maximalIdeal_cyclotomic_prime 3 _
        (CyclotomicField 3 ℚ_[3]) _ vL tL hLF hFPE hcyc⟩,
    fun y hy ↦ natCard_preimage_log_unitFiltration_one_diff_two 3 (CyclotomicField 3 ℚ_[3]) hy⟩

end ConcreteWitness

end Papers.arxiv_2601_18187
