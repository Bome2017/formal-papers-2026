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
public import TauCeti.NumberTheory.LocalField.DeepUnits.Basic

/-!
# Deep-Unit $p$-adic Logarithm Isomorphism and Non-Injectivity on $U(K, 1)$

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of
Section 1 (Equation `\eqref{eq1}`) of Mabud Ali Sarkar, *On the Image of the $p$-adic Logarithm on
Annuli of Principal Units* (`main.tex`, `arXiv:2601.18187v1`).

Beyond the exponential-logarithm convergence threshold $r > e(K/\mathbb{Q}_p) / (p - 1)$,
`NormedSpace.log` and `NormedSpace.exp` yield a topological group isomorphism
$U(K, r) \simeq \mathfrak{m}_K^r$, which specializes at $r = 2$ on $K = \mathbb{Q}_p(\zeta_p)$
(where $e = p - 1$) to $\log_p(U(K, 2)) = \mathfrak{m}_K^2$. On $U(K, 1)$, however, $\log_p$ fails
to be injective because the $p$-th root of unity $\zeta_p \in U(K, 1)$ satisfies
$\log_p(\zeta_p) = 0$.

## Main declarations

* `Papers.arxiv_2601_18187.deepUnitExpLogEquivOfDivLt`,
  `Papers.arxiv_2601_18187.deepUnitExpLogEquivOfDivLt_def`,
  `Papers.arxiv_2601_18187.coe_deepUnitExpLogEquivOfDivLt_apply`,
  `Papers.arxiv_2601_18187.coe_deepUnitExpLogEquivOfDivLt_symm_apply`,
  `Papers.arxiv_2601_18187.log_image_unitFiltration_of_div_lt`: deep-unit logarithm-exponential
  topological group isomorphism $U(K, r) \simeq \mathfrak{m}_K^r$ and set-image identity
  $\log_p(U(K, r)) = \mathfrak{m}_K^r$ whenever $e(K/\mathbb{Q}_p) / (p - 1) < r$.
* `Papers.arxiv_2601_18187.deepUnitExpLogEquivCyclotomicPrimeTwo`,
  `Papers.arxiv_2601_18187.deepUnitExpLogEquivCyclotomicPrimeTwo_def`,
  `Papers.arxiv_2601_18187.coe_deepUnitExpLogEquivCyclotomicPrimeTwo_apply`,
  `Papers.arxiv_2601_18187.coe_deepUnitExpLogEquivCyclotomicPrimeTwo_symm_apply`,
  `Papers.arxiv_2601_18187.log_image_unitFiltration_two_cyclotomic_prime`: specialization at
  $r = 2$ on $K = \mathbb{Q}_p(\zeta_p)$ giving $\log_p(U(K, 2)) = \mathfrak{m}_K^2$.
* `Papers.arxiv_2601_18187.not_injective_log_unitFiltration_one_cyclotomic_prime`,
  `Papers.arxiv_2601_18187.not_injective_unitFiltrationOneLogHom_cyclotomic_prime`,
  `Papers.arxiv_2601_18187.not_injective_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime`:
  non-injectivity of $\log_p$, `unitFiltrationOneLogHom`, and
  `unitFiltrationOneLogMaximalIdealMap` on $U(K, 1)$ for $K = \mathbb{Q}_p(\zeta_p)$.

## Source correspondence

* `main.tex` (`arXiv:2601.18187v1`, Eq. `\eqref{eq1}`, `L113–L123`):
  - `Papers.arxiv_2601_18187.deepUnitExpLogEquivOfDivLt`,
    `Papers.arxiv_2601_18187.log_image_unitFiltration_of_div_lt`,
    `Papers.arxiv_2601_18187.deepUnitExpLogEquivCyclotomicPrimeTwo`,
    `Papers.arxiv_2601_18187.log_image_unitFiltration_two_cyclotomic_prime`,
    `Papers.arxiv_2601_18187.not_injective_log_unitFiltration_one_cyclotomic_prime`,
    `Papers.arxiv_2601_18187.not_injective_unitFiltrationOneLogHom_cyclotomic_prime`,
    `Papers.arxiv_2601_18187.not_injective_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18187

open Filter Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField NormedSpace TauCeti
open scoped Nat

/-! ### 1. Deep-unit logarithm isomorphism and failure of `log_p : U(K, 1) → 𝓂_K` -/

section DeepUnitEquiv

private lemma absoluteRamificationIndex_lt_sub_one_mul_of_div_lt {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p] {r : ℕ}
    (hr : (absoluteRamificationIndex K p : ℚ) / ((p : ℚ) - 1) < (r : ℚ)) :
    absoluteRamificationIndex K p < (p - 1) * r := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hpq : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    linarith
  have hq : (absoluteRamificationIndex K p : ℚ) < ((p - 1 : ℕ) : ℚ) * r := by
    have hmul := (div_lt_iff₀ hpq).mp hr
    rw [Nat.cast_sub hp1, Nat.cast_one]
    linarith
  exact_mod_cast hq

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p] {r : ℕ}

/-- Topological group isomorphism `unitFiltration K r ≃ₜ* Multiplicative (𝓂[K] ^ r)` induced by
`NormedSpace.log` and `NormedSpace.exp` whenever `absoluteRamificationIndex K p / (p - 1) < r`.
-/
@[expose] noncomputable def deepUnitExpLogEquivOfDivLt
    (hr : (absoluteRamificationIndex K p : ℚ) / ((p : ℚ) - 1) < (r : ℚ)) :
    unitFiltration K r ≃ₜ* Multiplicative (𝓂[K] ^ r : Ideal 𝒪[K]) :=
  deepUnitExpLogEquiv K (p := p) (by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have hpq : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (1 : ℚ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
      linarith
    have hq : (absoluteRamificationIndex K p : ℚ) < ((p - 1 : ℕ) : ℚ) * r := by
      have hmul := (div_lt_iff₀ hpq).mp hr
      rw [Nat.cast_sub hp1, Nat.cast_one]
      linarith
    exact_mod_cast hq)

/-- Defining formula for `deepUnitExpLogEquivOfDivLt`. -/
theorem deepUnitExpLogEquivOfDivLt_def
    (hr : (absoluteRamificationIndex K p : ℚ) / ((p : ℚ) - 1) < (r : ℚ)) :
    ∃ hi : absoluteRamificationIndex K p < (p - 1) * r,
      deepUnitExpLogEquivOfDivLt K p hr = deepUnitExpLogEquiv K (p := p) hi :=
  ⟨absoluteRamificationIndex_lt_sub_one_mul_of_div_lt hr, rfl⟩

/-- Forward evaluation of `deepUnitExpLogEquivOfDivLt` in `K` equals `NormedSpace.log`. -/
@[simp]
theorem coe_deepUnitExpLogEquivOfDivLt_apply
    (hr : (absoluteRamificationIndex K p : ℚ) / ((p : ℚ) - 1) < (r : ℚ))
    (u : unitFiltration K r) :
    (((deepUnitExpLogEquivOfDivLt K p hr u).toAdd : 𝒪[K]) : K) =
      NormedSpace.log ((u : Kˣ) : K) := by
  obtain ⟨hi, hdef⟩ := deepUnitExpLogEquivOfDivLt_def K p hr
  rw [hdef, coe_deepUnitExpLogEquiv_apply]

/-- Inverse evaluation of `deepUnitExpLogEquivOfDivLt` in `K` equals `NormedSpace.exp`. -/
@[simp]
theorem coe_deepUnitExpLogEquivOfDivLt_symm_apply
    (hr : (absoluteRamificationIndex K p : ℚ) / ((p : ℚ) - 1) < (r : ℚ))
    (x : Multiplicative (𝓂[K] ^ r : Ideal 𝒪[K])) :
    (((deepUnitExpLogEquivOfDivLt K p hr).symm x : Kˣ) : K) =
      NormedSpace.exp ((x.toAdd : 𝒪[K]) : K) := by
  obtain ⟨hi, hdef⟩ := deepUnitExpLogEquivOfDivLt_def K p hr
  rw [hdef, coe_deepUnitExpLogEquiv_symm_apply]

/-- Set-image equality `log_p(1 + 𝓂_K^r) = 𝓂_K^r` whenever
`absoluteRamificationIndex K p / (p - 1) < r`. -/
theorem log_image_unitFiltration_of_div_lt
    (hr : (absoluteRamificationIndex K p : ℚ) / ((p : ℚ) - 1) < (r : ℚ)) :
    NormedSpace.log '' {((u : Kˣ) : K) | u ∈ unitFiltration K r} =
      {((x : 𝒪[K]) : K) | x ∈ 𝓂[K] ^ r} := by
  have hi := absoluteRamificationIndex_lt_sub_one_mul_of_div_lt hr
  ext z
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact exists_mem_maximalIdeal_pow_eq_log hi hu
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hux⟩ := exists_mem_unitFiltration_eq_exp hi ⟨x, hx⟩
    exact ⟨(u : K), ⟨u, hu, rfl⟩, by rw [hux, log_exp_of_mem_maximalIdeal_pow hi ⟨x, hx⟩]⟩

end DeepUnitEquiv

section CyclotomicDeepTwo

private lemma div_lt_two_cyclotomic_prime (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FinitePadicExtension K p] [IsCyclotomicExtension {p} ℚ_[p] K] :
    (absoluteRamificationIndex K p : ℚ) / ((p : ℚ) - 1) < (2 : ℕ) := by
  rw [absoluteRamificationIndex_cyclotomic_prime p K]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hpq : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    linarith
  rw [Nat.cast_sub hp1, Nat.cast_one, div_self hpq.ne']
  norm_num

/-- Specialization at `r = 2` of the deep-unit logarithm isomorphism for `ℚ_[p](ζ_p)`:
`unitFiltration K 2 ≃ₜ* Multiplicative (𝓂[K] ^ 2)`. -/
@[expose] noncomputable def deepUnitExpLogEquivCyclotomicPrimeTwo (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    unitFiltration K 2 ≃ₜ* Multiplicative (𝓂[K] ^ 2 : Ideal 𝒪[K]) :=
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  deepUnitExpLogEquivOfDivLt K p (by
    rw [absoluteRamificationIndex_cyclotomic_prime p K]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have hpq : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (1 : ℚ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
      linarith
    rw [Nat.cast_sub hp1, Nat.cast_one, div_self hpq.ne']
    norm_num)

/-- Defining formula for `deepUnitExpLogEquivCyclotomicPrimeTwo`. -/
theorem deepUnitExpLogEquivCyclotomicPrimeTwo_def (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    ∃ hr : (absoluteRamificationIndex K p : ℚ) / ((p : ℚ) - 1) < (2 : ℕ),
      deepUnitExpLogEquivCyclotomicPrimeTwo p K = deepUnitExpLogEquivOfDivLt K p hr := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  exact ⟨div_lt_two_cyclotomic_prime p K, rfl⟩

/-- Forward evaluation of `deepUnitExpLogEquivCyclotomicPrimeTwo` in `K` equals
`NormedSpace.log`. -/
@[simp]
theorem coe_deepUnitExpLogEquivCyclotomicPrimeTwo_apply (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K]
    (u : unitFiltration K 2) :
    (((deepUnitExpLogEquivCyclotomicPrimeTwo p K u).toAdd : 𝒪[K]) : K) =
      NormedSpace.log ((u : Kˣ) : K) := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  obtain ⟨hr, heq⟩ := deepUnitExpLogEquivCyclotomicPrimeTwo_def p K
  rw [heq, coe_deepUnitExpLogEquivOfDivLt_apply]

/-- Inverse evaluation of `deepUnitExpLogEquivCyclotomicPrimeTwo` in `K` equals
`NormedSpace.exp`. -/
@[simp]
theorem coe_deepUnitExpLogEquivCyclotomicPrimeTwo_symm_apply (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K]
    (x : Multiplicative (𝓂[K] ^ 2 : Ideal 𝒪[K])) :
    (((deepUnitExpLogEquivCyclotomicPrimeTwo p K).symm x : Kˣ) : K) =
      NormedSpace.exp ((x.toAdd : 𝒪[K]) : K) := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  obtain ⟨hr, heq⟩ := deepUnitExpLogEquivCyclotomicPrimeTwo_def p K
  rw [heq, coe_deepUnitExpLogEquivOfDivLt_symm_apply]

/-- On `K = ℚ_[p](ζ_p)`, the image of `U(K, 2)` under `NormedSpace.log` equals `𝓂[K] ^ 2`. -/
theorem log_image_unitFiltration_two_cyclotomic_prime (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    NormedSpace.log '' {((u : Kˣ) : K) | u ∈ unitFiltration K 2} =
      {((x : 𝒪[K]) : K) | x ∈ 𝓂[K] ^ 2} := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  obtain ⟨hr, _⟩ := deepUnitExpLogEquivCyclotomicPrimeTwo_def p K
  exact log_image_unitFiltration_of_div_lt K p hr

/-- On `K = ℚ_[p](ζ_p)`, `NormedSpace.log` is not injective on `U(K, 1)` because the nontrivial
`p`-th root of unity `ζ_p` lies in `U(K, 1)` with `log ζ_p = 0`. -/
theorem not_injective_log_unitFiltration_one_cyclotomic_prime (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    ¬ Function.Injective (fun u : unitFiltration K 1 ↦ NormedSpace.log ((u : Kˣ) : K)) := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  let _ : CharP 𝓀[K] p := charP_residueField K p
  have hp : p.Prime := Fact.out
  have hspec := IsCyclotomicExtension.zeta_spec p ℚ_[p] K
  set uζ : Kˣ := Units.mk0 (IsCyclotomicExtension.zeta p ℚ_[p] K) (hspec.ne_zero hp.ne_zero)
  have huζ_root : uζ ∈ pPowerRootsOfUnity p K :=
    (mem_pPowerRootsOfUnity_iff p K uζ).mpr ⟨1, Units.ext (by simpa [uζ] using hspec.pow_eq_one)⟩
  have huζ1 : uζ ∈ unitFiltration K 1 := pPowerRootsOfUnity_le_unitFiltration_one huζ_root
  intro hinj
  have hlog_eq : NormedSpace.log (((⟨uζ, huζ1⟩ : unitFiltration K 1) : Kˣ) : K) =
      NormedSpace.log (((1 : unitFiltration K 1) : Kˣ) : K) := by
    rw [log_eq_zero_of_mem_pPowerRootsOfUnity huζ_root]
    simp [NormedSpace.log_one]
  exact hspec.ne_one hp.one_lt
    (by simpa [uζ] using congrArg (fun t : unitFiltration K 1 ↦ ((t : Kˣ) : K)) (hinj hlog_eq))

/-- On `K = ℚ_[p](ζ_p)`, the additive homomorphism `unitFiltrationOneLogHom K p` is not
injective (`main.tex` line 119). -/
theorem not_injective_unitFiltrationOneLogHom_cyclotomic_prime (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    ¬ Function.Injective (unitFiltrationOneLogHom K p) := by
  intro _ hinj
  refine not_injective_log_unitFiltration_one_cyclotomic_prime p K fun u v huv ↦
    Additive.ofMul.injective (hinj ?_)
  rw [unitFiltrationOneLogHom_apply, unitFiltrationOneLogHom_apply, toMul_ofMul, toMul_ofMul]
  exact huv

/-- On `K = ℚ_[p](ζ_p)`, the linear map `unitFiltrationOneLogMaximalIdealMap` into `𝓂[K]` is not
injective (`main.tex` line 119). -/
theorem not_injective_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    ¬ Function.Injective (unitFiltrationOneLogMaximalIdealMap K p
      (absoluteRamificationIndex_cyclotomic_prime p K).le) := by
  intro _ _ _ hinj
  refine not_injective_log_unitFiltration_one_cyclotomic_prime p K fun u v huv ↦
    Additive.ofMul.injective (hinj (Subtype.ext (Subtype.ext ?_)))
  rw [coe_unitFiltrationOneLogMaximalIdealMap_apply,
    coe_unitFiltrationOneLogMaximalIdealMap_apply, toMul_ofMul, toMul_ofMul]
  exact huv

end CyclotomicDeepTwo

end Papers.arxiv_2601_18187
