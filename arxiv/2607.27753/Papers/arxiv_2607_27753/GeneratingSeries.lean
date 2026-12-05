module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine and Roberto Tauraso,
"Franklin's identity for n-color partitions and companion Beck-type identities",
arXiv:2607.27753 (v1), https://arxiv.org/abs/2607.27753. Original paper copyright (c) 2026
Cristina Ballantine and Roberto Tauraso, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2607_27753/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Papers.arxiv_2607_27753.Defs

import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Generating Series Euler Products and Logarithmic Differentiation Infrastructure

Formal power series infrastructure for part-multiplicative colored partition statistics and
coefficientwise logarithmic differentiation of infinite products under standard Lean axioms,
supporting the analytic proofs in Sections 2--4 of Cristina Ballantine and Roberto Tauraso,
*Franklin's identity for $n$-color partitions and companion Beck-type identities*
(`arXiv:2607.27753v1`).

Working polymorphically in `R⟦X⟧` (where `X` represents the size variable $q$ and parameters
$z, w \in R$ vary over any commutative ring $R$, including polynomial rings for exact monomial
extraction and $\mathbb{Q}$ or $\mathbb{R}$ with `PowerSeries.WithPiTopology` for Hausdorff
infinite sums and products), we establish:

1. Explicit geometric units `oneSubTermUnit c hm : R⟦X⟧ˣ` representing $(1 - c q^m) \in
   R\llbracket q \rrbracket^\times$ ($m \ge 1$) and `unitOfConstantCoeffOne` for general
   constant-term-$1$ series, together with coefficient, base-change, expansion, and
   $q^m$-divisibility laws.
2. A general finite-cutoff Euler product identity for part-multiplicative weights on
   `ColoredPartition α m`, together with color-independent and $r$-divisible split specializations
   in both finite-cutoff and `HasProd` / `∏'` infinite-product forms.
3. Coefficientwise derivations `mapCoeffSeries` along ring homomorphisms $\varepsilon : A \to^{+*}
   B$, finite and infinite-product logarithmic differentiation (`formalSeriesSum` and `∑'`),
   algebraic logarithmic-derivative rules for unit products, inverses, and powers, and concrete
   polynomial derivative-evaluation operators `evalDerivAt` / `evalDerivSeriesAt` bridged to real
   `HasDerivAt` and `deriv`.
4. Shared trivariate and bivariate polynomial coefficient-extraction and `tsum` helpers.

## Main declarations

- **Units in `R⟦X⟧ˣ`** (`Papers.arxiv_2607_27753`):
  `oneSubTermUnit`, `val_oneSubTermUnit`, `coeff_val_inv_oneSubTermUnit`,
  `map_oneSubTermUnit`, `map_val_inv_oneSubTermUnit`, `expand_one_val_inv_oneSubTermUnit`,
  `X_pow_dvd_val_inv_oneSubTermUnit_sub_one`, `unitOfConstantCoeffOne`,
  `hasProd_of_pow_sub_one_dvd`.
- **Part-multiplicative colored-partition Euler products** (`Papers.arxiv_2607_27753`):
  `sum_coloredPartition_prod_eq_coeff_prod`, `sum_coloredPartition_colorIndep_eq_coeff_prod`,
  `hasProd_coloredPartition_colorIndep`, `mk_sum_coloredPartition_colorIndep_eq_tprod`,
  `card_filter_range_isBothDivisibleBy`, `sum_coloredPartition_divSplit_eq_coeff_prod`,
  `hasProd_coloredPartition_divSplit`, `mk_sum_coloredPartition_divSplit_eq_tprod`.
- **Coefficientwise derivations and logarithmic differentiation** (`Papers.arxiv_2607_27753`):
  `mapCoeffSeries`, `formalSeriesSum`, `mapCoeffSeries_prod_eq_mul_sum`,
  `mapCoeffSeries_eq_map_mul_formalSeriesSum`, `mapCoeffSeries_eq_map_mul_tsum`,
  `evalDerivAt`, `evalDerivSeriesAt`, `evalDerivSeriesAt_eq_mul_formalSeriesSum`,
  `evalDerivSeriesAt_eq_mul_tsum`, `evalDerivSeriesAt_logDeriv_mul`,
  `evalDerivSeriesAt_logDeriv_inv`, `evalDerivSeriesAt_logDeriv_pow`,
  `hasDerivAt_coeff_map_evalRingHom_real`, `deriv_coeff_map_evalRingHom_real`.
- **Bivariate and trivariate summation / coefficient helpers** (`Papers.arxiv_2607_27753`):
  `sum_range_double_weight`, `card_parts_eq_sum_toFinset_count`, `coeff_single_sum_poly`,
  `coeff_coeff_double_sum_poly`, `bivSeries_eq_tsum`, `trivSeries_eq_tsum`.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 2, Analytic proof, Euler product machinery (lines 116--135):
  `Papers.arxiv_2607_27753.oneSubTermUnit`,
  `Papers.arxiv_2607_27753.sum_coloredPartition_colorIndep_eq_coeff_prod`,
  `Papers.arxiv_2607_27753.sum_coloredPartition_divSplit_eq_coeff_prod`.
- Sections 3--4, Analytic proofs, logarithmic differentiation infrastructure
  (lines 172--211, 302--377):
  `Papers.arxiv_2607_27753.unitOfConstantCoeffOne`,
  `Papers.arxiv_2607_27753.evalDerivAt`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_eq_mul_formalSeriesSum`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_eq_mul_tsum`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_logDeriv_pow`.
-/

@[expose] public section

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology Topology

namespace Papers.arxiv_2607_27753

open Combinatorics ColoredPartition

/-! ### Polymorphic geometric units $1 - c X^m \in R\llbracket X \rrbracket^\times$ -/

/-- `(∑ c ^ i X ^ (i * m)) * (1 - C c * X ^ m) = 1` in `R⟦X⟧` for `1 ≤ m`. -/
theorem expand_mk_pow_mul_one_sub_C_mul_X_pow {R : Type*} [CommRing R] (c : R) {m : ℕ}
    (hm : 1 ≤ m) :
    PowerSeries.expand m (Nat.pos_iff_ne_zero.mp hm) (PowerSeries.mk fun i ↦ c ^ i) *
        (1 - PowerSeries.C c * PowerSeries.X ^ m) = 1 := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have h := congrArg (PowerSeries.expand m hm0)
    (TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one c)
  simpa only [map_mul, map_sub, map_one, PowerSeries.expand_C, PowerSeries.expand_X] using h

/-- Explicit geometric unit $1 - c X^m \in R\llbracket X \rrbracket^\times$ for `1 ≤ m` and
`c : R`, with inverse $\sum_{i = 0}^\infty c^i X^{i m}$. -/
noncomputable def oneSubTermUnit {R : Type*} [CommRing R] (c : R) {m : ℕ} (hm : 1 ≤ m) :
    R⟦X⟧ˣ where
  val := 1 - PowerSeries.C c * PowerSeries.X ^ m
  inv := PowerSeries.expand m (Nat.pos_iff_ne_zero.mp hm) (PowerSeries.mk fun i ↦ c ^ i)
  val_inv := by rw [mul_comm]; exact expand_mk_pow_mul_one_sub_C_mul_X_pow c hm
  inv_val := expand_mk_pow_mul_one_sub_C_mul_X_pow c hm

/-- Definitional unfolding of the underlying series of `oneSubTermUnit`. -/
theorem oneSubTermUnit_def {R : Type*} [CommRing R] (c : R) {m : ℕ} (hm : 1 ≤ m) :
    ((oneSubTermUnit c hm : R⟦X⟧ˣ) : R⟦X⟧) = 1 - PowerSeries.C c * PowerSeries.X ^ m := rfl

@[simp, grind =] theorem val_oneSubTermUnit {R : Type*} [CommRing R] (c : R) {m : ℕ}
    (hm : 1 ≤ m) :
    ((oneSubTermUnit c hm : R⟦X⟧ˣ) : R⟦X⟧) = 1 - PowerSeries.C c * PowerSeries.X ^ m := rfl
/-- Explicit `PowerSeries.expand` representation of `(oneSubTermUnit c hm)⁻¹`. -/
theorem val_inv_oneSubTermUnit_eq_expand {R : Type*} [CommRing R] (c : R) {m : ℕ} (hm : 1 ≤ m) :
    (((oneSubTermUnit c hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      PowerSeries.expand m (Nat.pos_iff_ne_zero.mp hm) (PowerSeries.mk fun i ↦ c ^ i) := rfl
/-- Right-inverse identity `(1 - C c * X ^ m) * (oneSubTermUnit c hm)⁻¹ = 1` in `R⟦X⟧`. -/
theorem mul_val_inv_oneSubTermUnit {R : Type*} [CommRing R] (c : R) {m : ℕ} (hm : 1 ≤ m) :
    (1 - PowerSeries.C c * PowerSeries.X ^ m) *
        (((oneSubTermUnit c hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := (oneSubTermUnit c hm).mul_inv
/-- Left-inverse identity `(oneSubTermUnit c hm)⁻¹ * (1 - C c * X ^ m) = 1` in `R⟦X⟧`. -/
theorem val_inv_oneSubTermUnit_mul {R : Type*} [CommRing R] (c : R) {m : ℕ} (hm : 1 ≤ m) :
    (((oneSubTermUnit c hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
        (1 - PowerSeries.C c * PowerSeries.X ^ m) = 1 := (oneSubTermUnit c hm).inv_mul
@[simp, grind =] theorem coeff_val_inv_oneSubTermUnit {R : Type*} [CommRing R] (c : R) {m : ℕ}
    (hm : 1 ≤ m) (n : ℕ) :
    PowerSeries.coeff n (((oneSubTermUnit c hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      if m ∣ n then c ^ (n / m) else 0 := by
  rw [val_inv_oneSubTermUnit_eq_expand, PowerSeries.coeff_expand]; split_ifs <;> simp
@[simp] theorem constantCoeff_val_inv_oneSubTermUnit {R : Type*} [CommRing R] (c : R) {m : ℕ}
    (hm : 1 ≤ m) :
    PowerSeries.constantCoeff (((oneSubTermUnit c hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_val_inv_oneSubTermUnit]; simp
@[simp] theorem map_oneSubTermUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : R) {m : ℕ} (hm : 1 ≤ m) :
    Units.map (PowerSeries.map φ : R⟦X⟧ →* S⟦X⟧) (oneSubTermUnit c hm) =
      oneSubTermUnit (φ c) hm := by ext; simp
@[simp] theorem map_val_inv_oneSubTermUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : R) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.map φ (((oneSubTermUnit c hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      (((oneSubTermUnit (φ c) hm)⁻¹ : S⟦X⟧ˣ) : S⟦X⟧) := by
  ext n; rw [PowerSeries.coeff_map, coeff_val_inv_oneSubTermUnit, coeff_val_inv_oneSubTermUnit]
  split_ifs <;> simp
@[simp] theorem oneSubTermUnit_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    oneSubTermUnit (0 : R) hm = 1 := by ext; simp
/-- At `c = 1`, `oneSubTermUnit 1 hm` coincides with `PowerSeries.oneSubXPowUnit`. -/
theorem oneSubTermUnit_one_eq_oneSubXPowUnit {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    oneSubTermUnit (1 : R) hm = PowerSeries.oneSubXPowUnit R m (Nat.pos_iff_ne_zero.mp hm) := by
  ext; simp
/-- Expanding `(oneSubTermUnit c hm)⁻¹` by `p ≠ 0` gives `(oneSubTermUnit c _)⁻¹` at `p * m`. -/
theorem expand_val_inv_oneSubTermUnit {R : Type*} [CommRing R] (c : R) {m : ℕ} (hm : 1 ≤ m)
    (p : ℕ) (hp : p ≠ 0) :
    PowerSeries.expand p hp (((oneSubTermUnit c hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      (((oneSubTermUnit c (Nat.mul_pos (Nat.pos_of_ne_zero hp) hm))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  ext n; rw [PowerSeries.coeff_expand, coeff_val_inv_oneSubTermUnit, coeff_val_inv_oneSubTermUnit]
  by_cases hpn : p ∣ n
  · obtain ⟨k, rfl⟩ := hpn; have hpos : 0 < p := Nat.pos_of_ne_zero hp
    rw [ite_eq_left (dvd_mul_right p k), Nat.mul_div_cancel_left k hpos,
      Nat.mul_div_mul_left k m hpos]
    by_cases hmk : m ∣ k
    · rw [ite_eq_left hmk, ite_eq_left ((mul_dvd_mul_iff_left hp).mpr hmk)]
    · rw [ite_eq_right hmk, ite_eq_right (mt (mul_dvd_mul_iff_left hp).mp hmk)]
  · rw [ite_eq_right hpn, ite_eq_right (fun h ↦ hpn ((dvd_mul_right p m).trans h))]
@[simp] theorem expand_one_val_inv_oneSubTermUnit {R : Type*} [CommRing R] (c : R) (p : ℕ)
    (hp : p ≠ 0) :
    PowerSeries.expand p hp (((oneSubTermUnit c le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      (((oneSubTermUnit c (Nat.pos_of_ne_zero hp))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  simpa only [mul_one] using expand_val_inv_oneSubTermUnit c le_rfl p hp

/-- Promote any formal power series `f : R⟦X⟧` with constant coefficient `1` to a unit in
`R⟦X⟧ˣ`. -/
noncomputable def unitOfConstantCoeffOne {R : Type*} [CommRing R] (f : R⟦X⟧)
    (hf : PowerSeries.constantCoeff f = 1) : R⟦X⟧ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (hf.symm ▸ isUnit_one)).unit

/-- Definitional underlying value of `unitOfConstantCoeffOne`. -/
theorem unitOfConstantCoeffOne_def {R : Type*} [CommRing R] (f : R⟦X⟧)
    (hf : PowerSeries.constantCoeff f = 1) :
    ((unitOfConstantCoeffOne f hf : R⟦X⟧ˣ) : R⟦X⟧) = f := IsUnit.unit_spec _

@[simp, grind =] theorem val_unitOfConstantCoeffOne {R : Type*} [CommRing R] (f : R⟦X⟧)
    (hf : PowerSeries.constantCoeff f = 1) :
    ((unitOfConstantCoeffOne f hf : R⟦X⟧ˣ) : R⟦X⟧) = f := IsUnit.unit_spec _

/-- Whenever `PowerSeries.map φ f = (W : S⟦X⟧)` for a unit `W : S⟦X⟧ˣ`, mapping
`unitOfConstantCoeffOne f hf` along `PowerSeries.map φ` equals `W`. -/
theorem map_unitOfConstantCoeffOne_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : R⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) {W : S⟦X⟧ˣ}
    (hW : PowerSeries.map φ f = (W : S⟦X⟧)) :
    Units.map (PowerSeries.map φ : R⟦X⟧ →* S⟦X⟧) (unitOfConstantCoeffOne f hf) = W :=
  Units.ext hW

/-- Congruence to `1` modulo `X ^ k` is closed under multiplication in `R⟦X⟧`. -/
theorem X_pow_dvd_sub_one_mul {R : Type*} [CommRing R] {k : ℕ} {f g : R⟦X⟧}
    (hf : PowerSeries.X ^ k ∣ f - 1) (hg : PowerSeries.X ^ k ∣ g - 1) :
    PowerSeries.X ^ k ∣ f * g - 1 := by
  have h : f * g - 1 = f * (g - 1) + (f - 1) := by ring
  rw [h]; exact dvd_add (dvd_mul_of_dvd_right hg f) hf
/-- Congruence to `1` modulo `X ^ k` is closed under natural powers in `R⟦X⟧`. -/
theorem X_pow_dvd_sub_one_pow {R : Type*} [CommRing R] {k : ℕ} {f : R⟦X⟧}
    (hf : PowerSeries.X ^ k ∣ f - 1) (d : ℕ) : PowerSeries.X ^ k ∣ f ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ]; exact X_pow_dvd_sub_one_mul ih hf
/-- `(1 - C c * X ^ m) - 1` is divisible by `X ^ k` whenever `k ≤ m`. -/
theorem X_pow_dvd_one_sub_C_mul_X_pow_sub_one {R : Type*} [CommRing R] (c : R) {k m : ℕ}
    (hkm : k ≤ m) :
    PowerSeries.X ^ k ∣ (1 - PowerSeries.C c * PowerSeries.X ^ m) - 1 := by
  have h : (1 - PowerSeries.C c * PowerSeries.X ^ m) - 1 =
      -(PowerSeries.C c * PowerSeries.X ^ m) := by ring
  rw [h, dvd_neg]; exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X hkm) (PowerSeries.C c)
/-- `(oneSubTermUnit c hm)⁻¹` is congruent to `1` modulo `X ^ m`. -/
theorem X_pow_dvd_val_inv_oneSubTermUnit_sub_one {R : Type*} [CommRing R] (c : R) {m : ℕ}
    (hm : 1 ≤ m) : PowerSeries.X ^ m ∣ (((oneSubTermUnit c hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) - 1 := by
  rw [val_inv_oneSubTermUnit_eq_expand]
  simpa using PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff m (Nat.pos_iff_ne_zero.mp hm)
    (PowerSeries.mk fun i ↦ c ^ i)

/-- Two formal power series whose difference is divisible by `X ^ (n + 1)` have equal coefficients
in every degree `m ≤ n`. -/
theorem coeff_eq_of_X_pow_succ_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {m n : ℕ}
    (hmn : m ≤ n) (hdvd : PowerSeries.X ^ (n + 1) ∣ f - g) :
    PowerSeries.coeff m f = PowerSeries.coeff m g := by
  have h0 : PowerSeries.coeff m (f - g) = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp hdvd) m (Nat.lt_succ_of_le hmn)
  rwa [map_sub, sub_eq_zero] at h0

/-- **Infinite product convergence from finite cutoffs**: if `X ^ (k + 1) ∣ g k - 1` for all
`k` and `F` has `coeff m F = coeff m (∏ k ∈ Finset.range m, g k)`, then `HasProd g F` holds in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_of_pow_sub_one_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    {g : ℕ → R⟦X⟧} (hg : ∀ k, PowerSeries.X ^ (k + 1) ∣ g k - 1) {F : R⟦X⟧}
    (hF : ∀ m, PowerSeries.coeff m F = PowerSeries.coeff m (∏ k ∈ Finset.range m, g k)) :
    HasProd g F := by
  have hprod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := g) Finset.range fun n k hk ↦ by
      rw [Finset.mem_range] at hk
      exact (pow_dvd_pow PowerSeries.X (by omega : n + 1 ≤ k + 1)).trans (hg k)
  have heq : (PowerSeries.mk fun m ↦ PowerSeries.coeff m (∏ k ∈ Finset.range m, g k)) = F := by
    ext m; rw [PowerSeries.coeff_mk, hF m]
  rwa [heq] at hprod

/-! ### Part-multiplicative colored-partition Euler products -/

private lemma sigma_pair_inj_aux {α : ℕ → ℕ} {m : ℕ} :
    Function.Injective (fun p : (k : Fin m) × Fin (α (k.val + 1)) ↦ (p.1.val + 1, p.2.val)) := by
  intro p₁ p₂ hp
  obtain ⟨h1, h2⟩ := Prod.mk.inj hp
  have hk : p₁.1 = p₂.1 := Fin.ext (by omega)
  cases p₁; cases p₂; simp only at hk; subst hk
  exact congrArg (Sigma.mk _) (Fin.ext h2)

/-- **Master part-multiplicative colored-partition finite-cutoff formula**: for any multiplicity
weight `wt : ℕ × ℕ → ℕ → R` with `wt (a, c) 0 = 1` on colored parts and any `m ≤ N`,
the sum of `∏ p ∈ Λ.parts.toFinset, wt p (Λ.parts.count p)` over `ColoredPartition α m` equals the
`X ^ m`-coefficient of
`∏ k ∈ Finset.range N, ∏ c ∈ Finset.range (α (k + 1)), expand (k + 1) _ (mk (wt (k + 1, c)))`. -/
theorem sum_coloredPartition_prod_eq_coeff_prod {R : Type*} [CommRing R] (α : ℕ → ℕ)
    (wt : ℕ × ℕ → ℕ → R) (hwt0 : ∀ a c, 0 < a → c < α a → wt (a, c) 0 = 1)
    {m N : ℕ} (hm : m ≤ N) :
    (∑ Λ : ColoredPartition α m, ∏ p ∈ Λ.parts.toFinset, wt p (Λ.parts.count p)) =
      PowerSeries.coeff m (∏ k ∈ Finset.range N, ∏ c ∈ Finset.range (α (k + 1)),
        PowerSeries.expand (k + 1) k.succ_ne_zero (PowerSeries.mk (wt (k + 1, c)))) := by
  let ι := (k : Fin m) × Fin (α (k.val + 1))
  let wgt : ι → ℕ+ := fun p ↦ ⟨p.1.val + 1, Nat.succ_pos _⟩
  let ser : ι → R⟦X⟧ := fun p ↦ PowerSeries.mk (wt (p.1.val + 1, p.2.val))
  have hbij :
      (∑ Λ : ColoredPartition α m, ∏ p ∈ Λ.parts.toFinset, wt p (Λ.parts.count p)) =
        ∑ l ∈ (Finset.univ : Finset ι).weightedFinsuppAntidiag wgt m,
          ∏ p ∈ (Finset.univ : Finset ι), PowerSeries.coeff (l p) (ser p) := by
    rw [Fintype.sum_equiv (_root_.Combinatorics.ColoredPartition.equivWeightedFinsuppAntidiag α m) _
      (fun l : (Finset.univ : Finset ι).weightedFinsuppAntidiag wgt m ↦
        ∏ p ∈ (Finset.univ : Finset ι), PowerSeries.coeff (l.1 p) (ser p))]
    · exact Finset.sum_coe_sort ((Finset.univ : Finset ι).weightedFinsuppAntidiag wgt m)
        fun l ↦ ∏ p ∈ (Finset.univ : Finset ι), PowerSeries.coeff (l p) (ser p)
    · intro Λ
      let eqv := _root_.Combinatorics.ColoredPartition.equivWeightedFinsuppAntidiag α m
      have hval : ∀ p : ι, ((eqv Λ).1 p) = Λ.parts.count (p.1.val + 1, p.2.val) := fun p ↦ by
        have hleft := congrArg _root_.Combinatorics.ColoredPartition.parts (eqv.left_inv Λ)
        have hc := congrArg (fun s : Multiset (ℕ × ℕ) ↦ s.count (p.1.val + 1, p.2.val)) hleft
        change (∑ q : ι, Multiset.replicate
          ((eqv Λ).1 q) (q.1.val + 1, q.2.val)).count
          (p.1.val + 1, p.2.val) = Λ.parts.count (p.1.val + 1, p.2.val) at hc
        rw [Multiset.count_sum', Finset.sum_eq_single p
          (fun q _ hqp ↦ by
            simp [Multiset.count_replicate,
              show (q.1.val + 1, q.2.val) ≠ (p.1.val + 1, p.2.val) from
                fun h ↦ hqp (sigma_pair_inj_aux h)])
          (fun h ↦ absurd (Finset.mem_univ p) h)] at hc
        simpa using hc
      symm
      calc ∏ p ∈ (Finset.univ : Finset ι), PowerSeries.coeff ((eqv Λ).1 p) (ser p)
          = ∏ p ∈ (Finset.univ : Finset ι),
              wt (p.1.val + 1, p.2.val) (Λ.parts.count (p.1.val + 1, p.2.val)) :=
            Finset.prod_congr rfl fun p _ ↦ by simp only [ser, PowerSeries.coeff_mk, hval p]
        _ = ∏ q ∈ Finset.univ.image (fun p : ι ↦ (p.1.val + 1, p.2.val)),
              wt q (Λ.parts.count q) := by
            rw [Finset.prod_image fun _ _ _ _ h ↦ sigma_pair_inj_aux h]
        _ = ∏ q ∈ Λ.parts.toFinset, wt q (Λ.parts.count q) := by
            refine (Finset.prod_subset (fun q hq ↦ ?_) (fun q hq_im hq_not ↦ ?_)).symm
            · rw [Multiset.mem_toFinset] at hq
              have h1 := Λ.parts_pos hq; have hn := Λ.le_of_mem_parts hq
              exact Finset.mem_image.mpr ⟨⟨⟨q.1 - 1, by omega⟩,
                ⟨q.2, by simpa [Nat.sub_add_cancel h1] using Λ.parts_color hq⟩⟩,
                Finset.mem_univ _, Prod.ext (Nat.sub_add_cancel h1) rfl⟩
            · rw [Multiset.mem_toFinset] at hq_not; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq_im
              rw [Multiset.count_eq_zero.mpr hq_not]
              exact hwt0 (p.1.val + 1) p.2.val (Nat.succ_pos _) p.2.isLt
  rw [hbij, ← PowerSeries.coeff_prod_expand (Finset.univ : Finset ι) wgt ser m]
  have hprod_m :
      (∏ p ∈ (Finset.univ : Finset ι), PowerSeries.expand (wgt p) (wgt p).ne_zero (ser p)) =
        ∏ k ∈ Finset.range m, ∏ c ∈ Finset.range (α (k + 1)),
          PowerSeries.expand (k + 1) k.succ_ne_zero (PowerSeries.mk (wt (k + 1, c))) := by
    rw [Fintype.prod_sigma]
    change (∏ k : Fin m, ∏ c : Fin (α (k.val + 1)), PowerSeries.expand (k.val + 1)
      k.val.succ_ne_zero (PowerSeries.mk (wt (k.val + 1, c.val)))) = _
    rw [Fin.prod_univ_eq_prod_range
      (fun k ↦ ∏ c : Fin (α (k + 1)),
        PowerSeries.expand (k + 1) k.succ_ne_zero (PowerSeries.mk (wt (k + 1, c.val)))) m]
    exact Finset.prod_congr rfl fun k _ ↦ Fin.prod_univ_eq_prod_range
      (fun c ↦ PowerSeries.expand (k + 1) k.succ_ne_zero (PowerSeries.mk (wt (k + 1, c)))) _
  rw [hprod_m]; symm
  refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hm)
    fun k hk ↦ ?_
  have hnot : k ∉ Finset.range m := (Finset.mem_sdiff.mp hk).2
  rw [Finset.mem_range] at hnot
  refine Finset.prod_induction _ (fun g ↦ PowerSeries.X ^ (m + 1) ∣ g - 1)
    (fun _ _ ha hb ↦ X_pow_dvd_sub_one_mul ha hb) (by simp) fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  have hcc : PowerSeries.constantCoeff (PowerSeries.mk (wt (k + 1, c))) = 1 := by
    rw [PowerSeries.constantCoeff_mk, hwt0 (k + 1) c (Nat.succ_pos k) hc]
  exact (pow_dvd_pow PowerSeries.X (by omega : m + 1 ≤ k + 1)).trans <| by
    simpa [hcc] using PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff (k + 1) k.succ_ne_zero
      (PowerSeries.mk (wt (k + 1, c)))

/-- **Color-independent finite-cutoff Euler product**: when every colored part has the same
multiplicity series `G : R⟦X⟧` with `constantCoeff G = 1`, for every `m ≤ N` the weighted sum over
`ColoredPartition α m` equals the `X ^ m`-coefficient of
`∏ k ∈ Finset.range N, expand (k + 1) _ G ^ α (k + 1)`. -/
theorem sum_coloredPartition_colorIndep_eq_coeff_prod {R : Type*} [CommRing R] (α : ℕ → ℕ)
    (G : R⟦X⟧) (hG : PowerSeries.constantCoeff G = 1) {m N : ℕ} (hm : m ≤ N) :
    (∑ Λ : ColoredPartition α m,
        ∏ p ∈ Λ.parts.toFinset, PowerSeries.coeff (Λ.parts.count p) G) =
      PowerSeries.coeff m (∏ k ∈ Finset.range N,
        PowerSeries.expand (k + 1) k.succ_ne_zero G ^ α (k + 1)) := by
  have hmk : PowerSeries.mk (fun i ↦ PowerSeries.coeff i G) = G := by ext i; simp
  have h := sum_coloredPartition_prod_eq_coeff_prod α (fun _ i ↦ PowerSeries.coeff i G)
    (fun _ _ _ _ ↦ by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]) hm
  rw [h]; congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [hmk, Finset.prod_const, Finset.card_range]

/-- **Color-independent infinite Euler product (`HasProd` form)** in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_coloredPartition_colorIndep {R : Type*} [CommRing R] [TopologicalSpace R]
    (α : ℕ → ℕ) (G : R⟦X⟧) (hG : PowerSeries.constantCoeff G = 1) :
    HasProd
      (fun k : ℕ ↦ PowerSeries.expand (k + 1) k.succ_ne_zero G ^ α (k + 1))
      (PowerSeries.mk fun m ↦ ∑ Λ : ColoredPartition α m,
        ∏ p ∈ Λ.parts.toFinset, PowerSeries.coeff (Λ.parts.count p) G) :=
  hasProd_of_pow_sub_one_dvd
    (fun k ↦ X_pow_dvd_sub_one_pow (by
      simpa [hG] using PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff (k + 1) k.succ_ne_zero G)
      (α (k + 1)))
    (fun m ↦ by
      rw [PowerSeries.coeff_mk, sum_coloredPartition_colorIndep_eq_coeff_prod α G hG le_rfl])

/-- **Color-independent infinite Euler product (`tprod` form)** over any Hausdorff topological
commutative ring `R`. -/
theorem mk_sum_coloredPartition_colorIndep_eq_tprod {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (α : ℕ → ℕ) (G : R⟦X⟧)
    (hG : PowerSeries.constantCoeff G = 1) :
    (PowerSeries.mk fun m ↦ ∑ Λ : ColoredPartition α m,
        ∏ p ∈ Λ.parts.toFinset, PowerSeries.coeff (Λ.parts.count p) G) =
      ∏' k : ℕ, PowerSeries.expand (k + 1) k.succ_ne_zero G ^ α (k + 1) :=
  (hasProd_coloredPartition_colorIndep α G hG).tprod_eq.symm

private lemma prod_filter_dvd_succ_range {M : Type*} [CommMonoid M] {r : ℕ} (hr : 1 ≤ r)
    (N : ℕ) (f : ℕ → M) :
    (∏ k ∈ (Finset.range N).filter (fun k ↦ r ∣ k + 1), f k) =
      ∏ b ∈ Finset.range (N / r), f (r * (b + 1) - 1) := by
  symm
  refine Finset.prod_bij (fun b _ ↦ r * (b + 1) - 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro b hb; rw [Finset.mem_range] at hb
    have hmul_le : r * (b + 1) ≤ N := (Nat.mul_le_mul_left r hb).trans (Nat.mul_div_le N r)
    have hpos : 1 ≤ r * (b + 1) := Nat.mul_pos hr (Nat.succ_pos b)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨b + 1, by omega⟩⟩
  · intro b₁ _ b₂ _ heq
    have hpos₁ : 1 ≤ r * (b₁ + 1) := Nat.mul_pos hr (Nat.succ_pos b₁)
    have hpos₂ : 1 ≤ r * (b₂ + 1) := Nat.mul_pos hr (Nat.succ_pos b₂)
    have hb : b₁ + 1 = b₂ + 1 := Nat.eq_of_mul_eq_mul_left hr (by omega)
    omega
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; obtain ⟨hkN, q, hq⟩ := hk
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq; omega
    refine ⟨q - 1, Finset.mem_range.mpr ?_, by rw [Nat.sub_add_cancel hq_pos, ← hq]; omega⟩
    have hle_q : q * r ≤ N := by rw [mul_comm, ← hq]; omega
    exact (by omega : q - 1 < q).trans_le ((Nat.le_div_iff_mul_le hr).mpr hle_q)

/-- Among the `a` valid 0-based colors `c ∈ Finset.range a` of part size `a`, the number satisfying
`IsBothDivisibleBy r (a, c)` equals `a / r` if `r ∣ a` and `0` otherwise, for every `1 ≤ r`. -/
theorem card_filter_range_isBothDivisibleBy {r : ℕ} (hr : 1 ≤ r) (a : ℕ) :
    ((Finset.range a).filter fun c ↦ IsBothDivisibleBy r (a, c)).card =
      if r ∣ a then a / r else 0 := by
  by_cases hra : r ∣ a
  · rw [ite_eq_left hra]
    have hfilt :
        ((Finset.range a).filter fun c ↦ IsBothDivisibleBy r (a, c)) =
          (Finset.range a).filter fun c ↦ r ∣ c + 1 := by
      ext c; simp [isBothDivisibleBy_iff, hra]
    rw [hfilt]
    have hprod := prod_filter_dvd_succ_range (M := Multiplicative ℕ) hr a
      (fun _ ↦ Multiplicative.ofAdd 1)
    simpa [Finset.prod_const] using congrArg Multiplicative.toAdd hprod
  · rw [ite_eq_right hra, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc; exact hra (isBothDivisibleBy_iff.mp hc).1

private lemma divSplit_inner_prod {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (G_div : R⟦X⟧) (G_nondiv : R⟦X⟧ˣ) (k : ℕ) :
    (∏ c ∈ Finset.range (k + 1),
        PowerSeries.expand (k + 1) k.succ_ne_zero (PowerSeries.mk fun i ↦
          if IsBothDivisibleBy r (k + 1, c) then PowerSeries.coeff i G_div
          else PowerSeries.coeff i (G_nondiv : R⟦X⟧))) =
      (if r ∣ k + 1 then
          PowerSeries.expand (k + 1) k.succ_ne_zero
            (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ ((k + 1) / r)
        else 1) *
        PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) ^ (k + 1) := by
  let wt : ℕ → ℕ → R := fun c i ↦
    if IsBothDivisibleBy r (k + 1, c) then PowerSeries.coeff i G_div
    else PowerSeries.coeff i (G_nondiv : R⟦X⟧)
  have hmk_div : ∀ c, IsBothDivisibleBy r (k + 1, c) →
      PowerSeries.mk (wt c) = G_div := fun c hc ↦ by
    ext i; rw [PowerSeries.coeff_mk]; dsimp [wt]; rw [ite_eq_left hc]
  have hmk_ndiv : ∀ c, ¬ IsBothDivisibleBy r (k + 1, c) →
      PowerSeries.mk (wt c) = (G_nondiv : R⟦X⟧) := fun c hc ↦ by
    ext i; rw [PowerSeries.coeff_mk]; dsimp [wt]; rw [ite_eq_right hc]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (k + 1))
    (fun c ↦ IsBothDivisibleBy r (k + 1, c))]
  have hp1 :
      (∏ x ∈ (Finset.range (k + 1)).filter (fun c ↦ IsBothDivisibleBy r (k + 1, c)),
        PowerSeries.expand (k + 1) k.succ_ne_zero (PowerSeries.mk (wt x))) =
      PowerSeries.expand (k + 1) k.succ_ne_zero G_div ^
        (if r ∣ k + 1 then (k + 1) / r else 0) := by
    calc _ = ∏ _x ∈ (Finset.range (k + 1)).filter (fun c ↦ IsBothDivisibleBy r (k + 1, c)),
             PowerSeries.expand (k + 1) k.succ_ne_zero G_div :=
          Finset.prod_congr rfl fun c hc ↦ by rw [hmk_div c (Finset.mem_filter.mp hc).2]
      _ = _ := by rw [Finset.prod_const, card_filter_range_isBothDivisibleBy hr (k + 1)]
  have hcard_not :
      ((Finset.range (k + 1)).filter (fun c ↦ ¬ IsBothDivisibleBy r (k + 1, c))).card =
      (k + 1) - (if r ∣ k + 1 then (k + 1) / r else 0) := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := Finset.range (k + 1)) (fun c ↦ IsBothDivisibleBy r (k + 1, c))
    rw [card_filter_range_isBothDivisibleBy hr (k + 1), Finset.card_range] at htot; omega
  have hp2 :
      (∏ x ∈ (Finset.range (k + 1)).filter (fun c ↦ ¬ IsBothDivisibleBy r (k + 1, c)),
        PowerSeries.expand (k + 1) k.succ_ne_zero (PowerSeries.mk (wt x))) =
      PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) ^
        ((k + 1) - (if r ∣ k + 1 then (k + 1) / r else 0)) := by
    calc _ = ∏ _x ∈ (Finset.range (k + 1)).filter (fun c ↦ ¬ IsBothDivisibleBy r (k + 1, c)),
             PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) :=
          Finset.prod_congr rfl fun c hc ↦ by rw [hmk_ndiv c (Finset.mem_filter.mp hc).2]
      _ = _ := by rw [Finset.prod_const, hcard_not]
  rw [hp1, hp2]
  by_cases hrk : r ∣ k + 1
  · rw [ite_eq_left hrk, ite_eq_left hrk]
    have hle_div : (k + 1) / r ≤ k + 1 := Nat.div_le_self (k + 1) r
    have hinv :
        PowerSeries.expand (k + 1) k.succ_ne_zero ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
          PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) = 1 := by
      rw [← map_mul, G_nondiv.inv_mul, map_one]
    calc PowerSeries.expand (k + 1) k.succ_ne_zero G_div ^ ((k + 1) / r) *
            PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) ^
              ((k + 1) - (k + 1) / r)
        = PowerSeries.expand (k + 1) k.succ_ne_zero G_div ^ ((k + 1) / r) *
            (PowerSeries.expand (k + 1) k.succ_ne_zero ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
              PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧)) ^ ((k + 1) / r) *
            PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) ^
              ((k + 1) - (k + 1) / r) := by rw [hinv, one_pow, mul_one]
      _ = (PowerSeries.expand (k + 1) k.succ_ne_zero G_div *
            PowerSeries.expand (k + 1) k.succ_ne_zero ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^
            ((k + 1) / r) *
            (PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) ^ ((k + 1) / r) *
              PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) ^
                ((k + 1) - (k + 1) / r)) := by rw [mul_pow, mul_pow]; ring
      _ = PowerSeries.expand (k + 1) k.succ_ne_zero
            (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ ((k + 1) / r) *
            PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) ^ (k + 1) := by
          rw [← map_mul, ← pow_add, Nat.add_sub_of_le hle_div]
  · simp [hrk]

/-- **$r$-divisible split finite-cutoff Euler product on `ColoredPartition id m`**: when parts
satisfying `IsBothDivisibleBy r` carry multiplicity series `G_div : R⟦X⟧` (`constantCoeff = 1`) and
all other parts carry unit series `G_nondiv : R⟦X⟧ˣ` (`constantCoeff = 1`), for `1 ≤ r` and
`m ≤ N` the weighted sum over `ColoredPartition id m` equals the `X ^ m`-coefficient of the
truncated product over `k ∈ Finset.range N` of
`(expand (r * (k + 1)) _ (G_div * G_nondiv⁻¹) * expand (k + 1) _ G_nondiv) ^ (k + 1)`. -/
theorem sum_coloredPartition_divSplit_eq_coeff_prod {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (G_div : R⟦X⟧) (G_nondiv : R⟦X⟧ˣ)
    (hdiv : PowerSeries.constantCoeff G_div = 1)
    (hnondiv : PowerSeries.constantCoeff (G_nondiv : R⟦X⟧) = 1) {m N : ℕ} (hm : m ≤ N) :
    (∑ Λ : ColoredPartition id m, ∏ p ∈ Λ.parts.toFinset,
        if IsBothDivisibleBy r p then
          PowerSeries.coeff (Λ.parts.count p) G_div
        else
          PowerSeries.coeff (Λ.parts.count p) (G_nondiv : R⟦X⟧)) =
      PowerSeries.coeff m (∏ k ∈ Finset.range N,
        (PowerSeries.expand (r * (k + 1)) (Nat.mul_pos hr k.succ_pos).ne'
            (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧)) ^ (k + 1)) := by
  let wt : ℕ × ℕ → ℕ → R := fun p i ↦
    if IsBothDivisibleBy r p then PowerSeries.coeff i G_div
    else PowerSeries.coeff i (G_nondiv : R⟦X⟧)
  have hwt0 : ∀ a c, 0 < a → c < id a → wt (a, c) 0 = 1 := fun a c _ _ ↦ by
    dsimp [wt]; split_ifs <;> simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hdiv, hnondiv]
  rw [sum_coloredPartition_prod_eq_coeff_prod id wt hwt0 hm]
  let f : ℕ → R⟦X⟧ := fun b ↦
    PowerSeries.expand (r * (b + 1)) (Nat.mul_pos hr b.succ_pos).ne'
      (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (b + 1)
  let B : R⟦X⟧ := ∏ k ∈ Finset.range N,
    PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) ^ (k + 1)
  have hprod1 :
      (∏ k ∈ Finset.range N, ∏ c ∈ Finset.range (id (k + 1)),
          PowerSeries.expand (k + 1) k.succ_ne_zero (PowerSeries.mk (wt (k + 1, c)))) =
        (∏ b ∈ Finset.range (N / r), f b) * B := by
    simp only [id_eq, wt, divSplit_inner_prod hr, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter (p := fun k ↦ r ∣ k + 1), prod_filter_dvd_succ_range hr N]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hpos : 1 ≤ r * (b + 1) := Nat.mul_pos hr b.succ_pos
    have hsub : r * (b + 1) - 1 + 1 = r * (b + 1) := Nat.sub_add_cancel hpos
    have hdiv_eq : (r * (b + 1) - 1 + 1) / r = b + 1 := by
      rw [hsub, Nat.mul_div_right (b + 1) hr]
    rw [hdiv_eq]
    congr 1; ext i; rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]; simp only [hsub]
  rw [hprod1]
  have hsub_range : Finset.range (N / r) ⊆ Finset.range N :=
    Finset.range_mono (Nat.div_le_self N r)
  have hcc_quot : PowerSeries.constantCoeff (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
    have h1 :
        PowerSeries.constantCoeff ((G_nondiv : R⟦X⟧) * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
      rw [G_nondiv.mul_inv, map_one]
    rw [map_mul, hnondiv, one_mul] at h1
    rw [map_mul, hdiv, h1, one_mul]
  have htail : PowerSeries.X ^ (N + 1) ∣
      (∏ b ∈ Finset.range N \ Finset.range (N / r), f b) - 1 := by
    refine Finset.prod_induction f (fun g ↦ PowerSeries.X ^ (N + 1) ∣ g - 1)
      (fun _ _ ha hb ↦ X_pow_dvd_sub_one_mul ha hb) (by simp) fun b hb ↦ ?_
    have hnot : b ∉ Finset.range (N / r) := (Finset.mem_sdiff.mp hb).2
    rw [Finset.mem_range, not_lt, Nat.div_le_iff_le_mul_add_pred hr] at hnot
    have hle : N + 1 ≤ r * (b + 1) := by
      have : r * b + (r - 1) + 1 = r * (b + 1) := by
        calc r * b + (r - 1) + 1 = r * b + (r - 1 + 1) := by omega
          _ = r * b + r := by rw [Nat.sub_add_cancel hr]
          _ = r * (b + 1) := by ring
      omega
    have hdvd : PowerSeries.X ^ (r * (b + 1)) ∣
        PowerSeries.expand (r * (b + 1)) (Nat.mul_pos hr b.succ_pos).ne'
          (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) - 1 := by
      simpa [hcc_quot] using PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff (r * (b + 1))
        (Nat.mul_pos hr b.succ_pos).ne' (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
    exact (pow_dvd_pow PowerSeries.X hle).trans (X_pow_dvd_sub_one_pow hdvd (b + 1))
  have hprod_eq :
      (∏ k ∈ Finset.range N,
          (PowerSeries.expand (r * (k + 1)) (Nat.mul_pos hr k.succ_pos).ne'
              (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
            PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧)) ^ (k + 1)) =
        (∏ b ∈ Finset.range N, f b) * B := by
    simp only [f, B, mul_pow, Finset.prod_mul_distrib]
  rw [hprod_eq]; symm
  refine coeff_eq_of_X_pow_succ_dvd_sub hm ?_
  rw [← Finset.prod_sdiff hsub_range]
  have hdiff :
      ((∏ b ∈ Finset.range N \ Finset.range (N / r), f b) *
          ∏ b ∈ Finset.range (N / r), f b) * B -
        (∏ b ∈ Finset.range (N / r), f b) * B =
      ((∏ b ∈ Finset.range N \ Finset.range (N / r), f b) - 1) *
        ((∏ b ∈ Finset.range (N / r), f b) * B) := by ring
  rw [hdiff]
  exact dvd_mul_of_dvd_left htail _

/-- **$r$-divisible split infinite Euler product (`HasProd` form)** in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_coloredPartition_divSplit {R : Type*} [CommRing R] [TopologicalSpace R]
    {r : ℕ} (hr : 1 ≤ r) (G_div : R⟦X⟧) (G_nondiv : R⟦X⟧ˣ)
    (hdiv : PowerSeries.constantCoeff G_div = 1)
    (hnondiv : PowerSeries.constantCoeff (G_nondiv : R⟦X⟧) = 1) :
    HasProd
      (fun k : ℕ ↦
        (PowerSeries.expand (r * (k + 1)) (Nat.mul_pos hr k.succ_pos).ne'
            (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧)) ^ (k + 1))
      (PowerSeries.mk fun m ↦ ∑ Λ : ColoredPartition id m, ∏ p ∈ Λ.parts.toFinset,
        if IsBothDivisibleBy r p then
          PowerSeries.coeff (Λ.parts.count p) G_div
        else
          PowerSeries.coeff (Λ.parts.count p) (G_nondiv : R⟦X⟧)) := by
  have hcc_quot : PowerSeries.constantCoeff (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
    have h1 :
        PowerSeries.constantCoeff ((G_nondiv : R⟦X⟧) * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
      rw [G_nondiv.mul_inv, map_one]
    rw [map_mul, hnondiv, one_mul] at h1
    rw [map_mul, hdiv, h1, one_mul]
  refine hasProd_of_pow_sub_one_dvd (fun k ↦ ?_) (fun m ↦ ?_)
  · have hle₂ : k + 1 ≤ r * (k + 1) := Nat.le_mul_of_pos_left (k + 1) hr
    have hd₁ : PowerSeries.X ^ (r * (k + 1)) ∣
        PowerSeries.expand (r * (k + 1)) (Nat.mul_pos hr k.succ_pos).ne'
          (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) - 1 := by
      simpa [hcc_quot] using PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff (r * (k + 1))
        (Nat.mul_pos hr k.succ_pos).ne' (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
    have hd₂ : PowerSeries.X ^ (k + 1) ∣
        PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧) - 1 := by
      simpa [hnondiv] using PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff (k + 1)
        k.succ_ne_zero (G_nondiv : R⟦X⟧)
    exact X_pow_dvd_sub_one_pow
      (X_pow_dvd_sub_one_mul ((pow_dvd_pow PowerSeries.X hle₂).trans hd₁) hd₂) (k + 1)
  · rw [PowerSeries.coeff_mk,
      sum_coloredPartition_divSplit_eq_coeff_prod hr G_div G_nondiv hdiv hnondiv le_rfl]

/-- **$r$-divisible split infinite Euler product (`tprod` form)** over any Hausdorff topological
commutative ring `R`. -/
theorem mk_sum_coloredPartition_divSplit_eq_tprod {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (G_div : R⟦X⟧) (G_nondiv : R⟦X⟧ˣ)
    (hdiv : PowerSeries.constantCoeff G_div = 1)
    (hnondiv : PowerSeries.constantCoeff (G_nondiv : R⟦X⟧) = 1) :
    (PowerSeries.mk fun m ↦ ∑ Λ : ColoredPartition id m, ∏ p ∈ Λ.parts.toFinset,
        if IsBothDivisibleBy r p then
          PowerSeries.coeff (Λ.parts.count p) G_div
        else
          PowerSeries.coeff (Λ.parts.count p) (G_nondiv : R⟦X⟧)) =
      ∏' k : ℕ,
        (PowerSeries.expand (r * (k + 1)) (Nat.mul_pos hr k.succ_pos).ne'
            (G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          PowerSeries.expand (k + 1) k.succ_ne_zero (G_nondiv : R⟦X⟧)) ^ (k + 1) :=
  (hasProd_coloredPartition_divSplit hr G_div G_nondiv hdiv hnondiv).tprod_eq.symm

/-! ### Coefficientwise derivations, formal series sums, and logarithmic differentiation -/

/-- Lift an additive map `D : A →+ B` coefficientwise to formal power series `A⟦X⟧ →+ B⟦X⟧`. -/
noncomputable def mapCoeffSeries {A B : Type*} [Semiring A] [Semiring B] (D : A →+ B) :
    A⟦X⟧ →+ B⟦X⟧ where
  toFun F := PowerSeries.mk fun m ↦ D (PowerSeries.coeff m F)
  map_zero' := by ext m; simp
  map_add' F G := by ext m; simp
/-- Definitional unfolding of `mapCoeffSeries`. -/
theorem mapCoeffSeries_def {A B : Type*} [Semiring A] [Semiring B] (D : A →+ B) (F : A⟦X⟧) :
    mapCoeffSeries D F = PowerSeries.mk fun m ↦ D (PowerSeries.coeff m F) := rfl
@[simp, grind =] theorem coeff_mapCoeffSeries {A B : Type*} [Semiring A] [Semiring B]
    (D : A →+ B) (F : A⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (mapCoeffSeries D F) = D (PowerSeries.coeff m F) := by
  rw [mapCoeffSeries_def, PowerSeries.coeff_mk]
@[simp] theorem mapCoeffSeries_C {A B : Type*} [Semiring A] [Semiring B] (D : A →+ B) (a : A) :
    mapCoeffSeries D (PowerSeries.C a) = PowerSeries.C (D a) := by
  ext m; rw [coeff_mapCoeffSeries, PowerSeries.coeff_C, PowerSeries.coeff_C]; split_ifs <;> simp
@[simp] theorem mapCoeffSeries_C_mul_X_pow {A B : Type*} [Semiring A] [Semiring B] (D : A →+ B)
    (a : A) (k : ℕ) :
    mapCoeffSeries D (PowerSeries.C a * PowerSeries.X ^ k) =
      PowerSeries.C (D a) * PowerSeries.X ^ k := by
  ext m; rw [coeff_mapCoeffSeries, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_C_mul_X_pow]
  split_ifs <;> simp
/-- `mapCoeffSeries D` commutes with `PowerSeries.expand`. -/
@[simp] theorem mapCoeffSeries_expand {A B : Type*} [CommRing A] [CommRing B] (D : A →+ B)
    (p : ℕ) (hp : p ≠ 0) (F : A⟦X⟧) :
    mapCoeffSeries D (PowerSeries.expand p hp F) =
      PowerSeries.expand p hp (mapCoeffSeries D F) := by
  ext m; rw [coeff_mapCoeffSeries, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  split_ifs <;> simp

/-- Leibniz rule for `mapCoeffSeries D` along a ring homomorphism `ε : A →+* B`. -/
theorem mapCoeffSeries_mul_of_leibniz {A B : Type*} [CommRing A] [CommRing B] (ε : A →+* B)
    (D : A →+ B) (hleib : ∀ x y : A, D (x * y) = D x * ε y + ε x * D y) (F G : A⟦X⟧) :
    mapCoeffSeries D (F * G) =
      mapCoeffSeries D F * PowerSeries.map ε G + PowerSeries.map ε F * mapCoeffSeries D G := by
  ext m
  simp only [coeff_mapCoeffSeries, map_add, PowerSeries.coeff_mul, map_sum, hleib,
    Finset.sum_add_distrib, PowerSeries.coeff_map]

/-- Power rule for `mapCoeffSeries D` along `ε : A →+* B`. -/
theorem mapCoeffSeries_pow_of_leibniz {A B : Type*} [CommRing A] [CommRing B] (ε : A →+* B)
    (D : A →+ B) (hleib : ∀ x y : A, D (x * y) = D x * ε y + ε x * D y)
    (hD1 : D 1 = 0) (F : A⟦X⟧) (d : ℕ) :
    mapCoeffSeries D (F ^ d) =
      (d : B⟦X⟧) * PowerSeries.map ε F ^ (d - 1) * mapCoeffSeries D F := by
  induction d with
  | zero =>
    have h0 : mapCoeffSeries D (1 : A⟦X⟧) = 0 := by
      rw [← map_one (PowerSeries.C (R := A)), mapCoeffSeries_C, hD1, map_zero]
    simp [h0]
  | succ d ih =>
    rcases d with _ | d
    · simp
    · rw [pow_succ, mapCoeffSeries_mul_of_leibniz ε D hleib, ih, Nat.add_sub_cancel,
        map_pow (PowerSeries.map ε) F (d + 1), pow_succ (PowerSeries.map ε F) d]
      push_cast; ring

/-- Quotient/inverse rule for `mapCoeffSeries D` on a unit `U : A⟦X⟧ˣ` along `ε : A →+* B`. -/
theorem mapCoeffSeries_val_inv_of_leibniz {A B : Type*} [CommRing A] [CommRing B] (ε : A →+* B)
    (D : A →+ B) (hleib : ∀ x y : A, D (x * y) = D x * ε y + ε x * D y)
    (hD1 : D 1 = 0) (U : A⟦X⟧ˣ) :
    mapCoeffSeries D (((U⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) =
      -(mapCoeffSeries D (U : A⟦X⟧) *
        (((Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) U)⁻¹ : B⟦X⟧ˣ) : B⟦X⟧) ^ 2) := by
  let V : B⟦X⟧ˣ := Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) U
  have h1 : mapCoeffSeries D ((U : A⟦X⟧) * ((U⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) = 0 := by
    rw [U.mul_inv, ← map_one (PowerSeries.C (R := A)), mapCoeffSeries_C, hD1, map_zero]
  rw [mapCoeffSeries_mul_of_leibniz ε D hleib] at h1
  have hVinv : PowerSeries.map ε ((U⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) = ((V⁻¹ : B⟦X⟧ˣ) : B⟦X⟧) := by
    change ((Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) U⁻¹ : B⟦X⟧ˣ) : B⟦X⟧) = _
    rw [map_inv]
  change _ + (V : B⟦X⟧) * mapCoeffSeries D (((U⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) = 0 at h1
  rw [hVinv] at h1
  have hmul : (V : B⟦X⟧) * mapCoeffSeries D (((U⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) =
      -(mapCoeffSeries D (U : A⟦X⟧) * ((V⁻¹ : B⟦X⟧ˣ) : B⟦X⟧)) :=
    eq_neg_of_add_eq_zero_right h1
  calc mapCoeffSeries D (((U⁻¹ : A⟦X⟧ˣ) : A⟦X⟧))
      = ((V⁻¹ : B⟦X⟧ˣ) : B⟦X⟧) *
          ((V : B⟦X⟧) * mapCoeffSeries D (((U⁻¹ : A⟦X⟧ˣ) : A⟦X⟧))) := by
        rw [← mul_assoc, V.inv_mul, one_mul]
    _ = - (mapCoeffSeries D (U : A⟦X⟧) * ((V⁻¹ : B⟦X⟧ˣ) : B⟦X⟧) ^ 2) := by rw [hmul]; ring

/-- Logarithmic derivative of a finite product of units `U k : A⟦X⟧ˣ` under `mapCoeffSeries D`. -/
theorem mapCoeffSeries_prod_eq_mul_sum {A B : Type*} [CommRing A] [CommRing B] (ε : A →+* B)
    (D : A →+ B) (hleib : ∀ x y : A, D (x * y) = D x * ε y + ε x * D y) (hD1 : D 1 = 0)
    {ι : Type*} (s : Finset ι) (U : ι → A⟦X⟧ˣ) :
    mapCoeffSeries D (∏ k ∈ s, (U k : A⟦X⟧)) =
      PowerSeries.map ε (∏ k ∈ s, (U k : A⟦X⟧)) *
        ∑ k ∈ s, mapCoeffSeries D (U k : A⟦X⟧) *
          (((Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) (U k))⁻¹ : B⟦X⟧ˣ) : B⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : mapCoeffSeries D (1 : A⟦X⟧) = 0 := by
      rw [← map_one (PowerSeries.C (R := A)), mapCoeffSeries_C, hD1, map_zero]
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mapCoeffSeries_mul_of_leibniz ε D hleib, ih,
      Finset.sum_insert ha, map_mul]
    let Va : B⟦X⟧ˣ := Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) (U a)
    have hVa : (Va : B⟦X⟧) * ((Va⁻¹ : B⟦X⟧ˣ) : B⟦X⟧) = 1 := Va.mul_inv
    change mapCoeffSeries D (U a : A⟦X⟧) * PowerSeries.map ε (∏ k ∈ s, (U k : A⟦X⟧)) +
        (Va : B⟦X⟧) * (PowerSeries.map ε (∏ k ∈ s, (U k : A⟦X⟧)) *
          ∑ k ∈ s, mapCoeffSeries D (U k : A⟦X⟧) *
            (((Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) (U k))⁻¹ : B⟦X⟧ˣ) : B⟦X⟧)) =
      ((Va : B⟦X⟧) * PowerSeries.map ε (∏ k ∈ s, (U k : A⟦X⟧))) *
        (mapCoeffSeries D (U a : A⟦X⟧) * ((Va⁻¹ : B⟦X⟧ˣ) : B⟦X⟧) +
          ∑ k ∈ s, mapCoeffSeries D (U k : A⟦X⟧) *
            (((Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) (U k))⁻¹ : B⟦X⟧ˣ) : B⟦X⟧))
    calc mapCoeffSeries D (U a : A⟦X⟧) * PowerSeries.map ε (∏ k ∈ s, (U k : A⟦X⟧)) + _
        = mapCoeffSeries D (U a : A⟦X⟧) * ((Va : B⟦X⟧) * ((Va⁻¹ : B⟦X⟧ˣ) : B⟦X⟧)) *
            PowerSeries.map ε (∏ k ∈ s, (U k : A⟦X⟧)) + _ := by rw [hVa, mul_one]
      _ = _ := by ring

/-- Formal coefficientwise infinite sum `∑_{k=0}^∞ S k` in `R⟦X⟧` (valid over any `CommRing R`
without topology whenever `X ^ (k + 1) ∣ S k`, since degree `m` sums over `Finset.range m`). -/
noncomputable def formalSeriesSum {R : Type*} [Semiring R] (S : ℕ → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range m, PowerSeries.coeff m (S k)
/-- Definitional unfolding of `formalSeriesSum`. -/
theorem formalSeriesSum_def {R : Type*} [Semiring R] (S : ℕ → R⟦X⟧) :
    formalSeriesSum S = PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range m, PowerSeries.coeff m (S k) :=
  rfl
@[simp, grind =] theorem coeff_formalSeriesSum {R : Type*} [Semiring R] (S : ℕ → R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (formalSeriesSum S) = ∑ k ∈ Finset.range m, PowerSeries.coeff m (S k) :=
  PowerSeries.coeff_mk m _
/-- Finite-cutoff stability for `formalSeriesSum`: when `X ^ (k + 1) ∣ S k` for all `k`, for every
`m ≤ N`, `coeff m (formalSeriesSum S) = coeff m (∑ k ∈ Finset.range N, S k)`. -/
theorem coeff_formalSeriesSum_eq_coeff_sum {R : Type*} [CommRing R] {S : ℕ → R⟦X⟧}
    (hS : ∀ k, PowerSeries.X ^ (k + 1) ∣ S k) {m N : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (formalSeriesSum S) =
      PowerSeries.coeff m (∑ k ∈ Finset.range N, S k) := by
  rw [coeff_formalSeriesSum, map_sum]
  refine Finset.sum_subset (Finset.range_mono hm) fun k _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot
  exact (PowerSeries.X_pow_dvd_iff.mp (hS k)) m (by omega)
/-- Base change commutes with `formalSeriesSum`. -/
@[simp] theorem map_formalSeriesSum {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
    (S : ℕ → R⟦X⟧) :
    PowerSeries.map φ (formalSeriesSum S) = formalSeriesSum (fun k ↦ PowerSeries.map φ (S k)) := by
  ext m; simp
/-- Linearity of `formalSeriesSum` under pointwise addition. -/
theorem formalSeriesSum_add {R : Type*} [Semiring R] (S₁ S₂ : ℕ → R⟦X⟧) :
    formalSeriesSum (fun k ↦ S₁ k + S₂ k) = formalSeriesSum S₁ + formalSeriesSum S₂ := by
  ext m; simp [Finset.sum_add_distrib]
/-- Linearity of `formalSeriesSum` under pointwise subtraction. -/
theorem formalSeriesSum_sub {R : Type*} [CommRing R] (S₁ S₂ : ℕ → R⟦X⟧) :
    formalSeriesSum (fun k ↦ S₁ k - S₂ k) = formalSeriesSum S₁ - formalSeriesSum S₂ := by
  ext m; simp [Finset.sum_sub_distrib]
/-- Factoring a left series multiplier out of `formalSeriesSum` when `X ^ (k + 1) ∣ S k`. -/
theorem mul_formalSeriesSum_eq_formalSeriesSum_mul {R : Type*} [CommRing R] (A : R⟦X⟧)
    {S : ℕ → R⟦X⟧} (hS : ∀ k, PowerSeries.X ^ (k + 1) ∣ S k) :
    A * formalSeriesSum S = formalSeriesSum (fun k ↦ A * S k) := by
  have hAS : ∀ k, PowerSeries.X ^ (k + 1) ∣ A * S k := fun k ↦ dvd_mul_of_dvd_right (hS k) A
  ext m
  rw [coeff_formalSeriesSum_eq_coeff_sum hAS le_rfl, ← Finset.mul_sum,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
  rw [coeff_formalSeriesSum_eq_coeff_sum hS (by omega : ij.2 ≤ m)]

/-- Over any topological commutative ring `R`, if `X ^ (k + 1) ∣ S k` for all `k`, `S` converges
in `PowerSeries.WithPiTopology` to `formalSeriesSum S`. -/
theorem hasSum_formalSeriesSum {R : Type*} [CommRing R] [TopologicalSpace R] {S : ℕ → R⟦X⟧}
    (hS : ∀ k, PowerSeries.X ^ (k + 1) ∣ S k) : HasSum S (formalSeriesSum S) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro m; rw [coeff_formalSeriesSum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; exact (PowerSeries.X_pow_dvd_iff.mp (hS k)) m (by omega)
/-- Over any Hausdorff topological commutative ring `R`, `formalSeriesSum S = ∑' k, S k` whenever
`X ^ (k + 1) ∣ S k` for all `k`. -/
theorem formalSeriesSum_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {S : ℕ → R⟦X⟧} (hS : ∀ k, PowerSeries.X ^ (k + 1) ∣ S k) :
    formalSeriesSum S = ∑' k : ℕ, S k := (hasSum_formalSeriesSum hS).tsum_eq.symm

private lemma mapCoeffSeries_logTerm_dvd {A B : Type*} [CommRing A] [CommRing B]
    (ε : A →+* B) (D : A →+ B) (hD1 : D 1 = 0) {U : ℕ → A⟦X⟧ˣ}
    (hU : ∀ k, PowerSeries.X ^ (k + 1) ∣ (U k : A⟦X⟧) - 1) (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      mapCoeffSeries D (U k : A⟦X⟧) *
        (((Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) (U k))⁻¹ : B⟦X⟧ˣ) : B⟦X⟧) := by
  refine dvd_mul_of_dvd_left (PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ ?_) _
  rw [coeff_mapCoeffSeries]
  have h0 := (PowerSeries.X_pow_dvd_iff.mp (hU k)) m hm
  rcases m with _ | m
  · rw [map_sub, PowerSeries.coeff_one, ite_eq_left rfl, sub_eq_zero] at h0; rw [h0, hD1]
  · rw [map_sub, PowerSeries.coeff_one, ite_eq_right m.succ_ne_zero, sub_zero] at h0
    rw [h0, map_zero]

/-- **Polymorphic infinite-product logarithmic differentiation**: if `F : A⟦X⟧` agrees up to every
degree `m` with the finite product `∏ k ∈ Finset.range m, (U k : A⟦X⟧)` where
`X ^ (k + 1) ∣ (U k : A⟦X⟧) - 1`, then for any derivation `D : A →+ B` along `ε : A →+* B` with
`D 1 = 0`, `mapCoeffSeries D F` equals `map ε F * formalSeriesSum (...)`. -/
theorem mapCoeffSeries_eq_map_mul_formalSeriesSum {A B : Type*} [CommRing A] [CommRing B]
    (ε : A →+* B) (D : A →+ B) (hleib : ∀ x y : A, D (x * y) = D x * ε y + ε x * D y)
    (hD1 : D 1 = 0) {F : A⟦X⟧} {U : ℕ → A⟦X⟧ˣ}
    (hU : ∀ k, PowerSeries.X ^ (k + 1) ∣ (U k : A⟦X⟧) - 1)
    (hF : ∀ m N, m ≤ N → PowerSeries.coeff m F =
      PowerSeries.coeff m (∏ k ∈ Finset.range N, (U k : A⟦X⟧))) :
    mapCoeffSeries D F =
      PowerSeries.map ε F * formalSeriesSum (fun k ↦
        mapCoeffSeries D (U k : A⟦X⟧) *
          (((Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) (U k))⁻¹ : B⟦X⟧ˣ) : B⟦X⟧)) := by
  let S : ℕ → B⟦X⟧ := fun k ↦
    mapCoeffSeries D (U k : A⟦X⟧) *
      (((Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) (U k))⁻¹ : B⟦X⟧ˣ) : B⟦X⟧)
  have hS_dvd : ∀ k, PowerSeries.X ^ (k + 1) ∣ S k := mapCoeffSeries_logTerm_dvd ε D hD1 hU
  ext m
  calc PowerSeries.coeff m (mapCoeffSeries D F)
      = D (PowerSeries.coeff m F) := coeff_mapCoeffSeries D F m
    _ = D (PowerSeries.coeff m (∏ k ∈ Finset.range m, (U k : A⟦X⟧))) := by rw [hF m m le_rfl]
    _ = PowerSeries.coeff m (mapCoeffSeries D (∏ k ∈ Finset.range m, (U k : A⟦X⟧))) :=
        (coeff_mapCoeffSeries D _ m).symm
    _ = PowerSeries.coeff m
          (PowerSeries.map ε (∏ k ∈ Finset.range m, (U k : A⟦X⟧)) *
            ∑ k ∈ Finset.range m, S k) := by rw [mapCoeffSeries_prod_eq_mul_sum ε D hleib hD1]
    _ = PowerSeries.coeff m (PowerSeries.map ε F * formalSeriesSum S) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hsum : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
        rw [PowerSeries.coeff_map, PowerSeries.coeff_map, hF ij.1 m (by omega),
          ← coeff_formalSeriesSum_eq_coeff_sum hS_dvd (by omega)]

/-- Hausdorff `tsum` form of `mapCoeffSeries_eq_map_mul_formalSeriesSum`. -/
theorem mapCoeffSeries_eq_map_mul_tsum {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace B] [T2Space B] (ε : A →+* B) (D : A →+ B)
    (hleib : ∀ x y : A, D (x * y) = D x * ε y + ε x * D y) (hD1 : D 1 = 0)
    {F : A⟦X⟧} {U : ℕ → A⟦X⟧ˣ}
    (hU : ∀ k, PowerSeries.X ^ (k + 1) ∣ (U k : A⟦X⟧) - 1)
    (hF : ∀ m N, m ≤ N → PowerSeries.coeff m F =
      PowerSeries.coeff m (∏ k ∈ Finset.range N, (U k : A⟦X⟧))) :
    mapCoeffSeries D F =
      PowerSeries.map ε F * ∑' k : ℕ,
        mapCoeffSeries D (U k : A⟦X⟧) *
          (((Units.map (PowerSeries.map ε : A⟦X⟧ →* B⟦X⟧) (U k))⁻¹ : B⟦X⟧ˣ) : B⟦X⟧) := by
  rw [mapCoeffSeries_eq_map_mul_formalSeriesSum ε D hleib hD1 hU hF,
    formalSeriesSum_eq_tsum (mapCoeffSeries_logTerm_dvd ε D hD1 hU)]

/-- Polynomial derivative evaluated at `a : R`, bundled as an additive homomorphism `R[X] →+ R`.
Instantiating `R = S[X]` and `a = 1` gives $\left.\frac{\partial}{\partial z}\right|_{z=1}$, while
`a = Polynomial.X` gives $\frac{\partial}{\partial w}$. -/
noncomputable def evalDerivAt {R : Type*} [CommRing R] (a : R) : Polynomial R →+ R :=
  (Polynomial.evalRingHom a).toAddMonoidHom.comp Polynomial.derivative.toAddMonoidHom
/-- Definitional unfolding of `evalDerivAt`. -/
theorem evalDerivAt_def {R : Type*} [CommRing R] (a : R) (p : Polynomial R) :
    evalDerivAt a p = (Polynomial.derivative p).eval a := rfl
@[simp, grind =] theorem evalDerivAt_apply {R : Type*} [CommRing R] (a : R) (p : Polynomial R) :
    evalDerivAt a p = (Polynomial.derivative p).eval a := rfl
/-- Evaluating `evalDerivAt a` on a constant polynomial `C c` gives `0`. -/
theorem evalDerivAt_C {R : Type*} [CommRing R] (a c : R) :
    evalDerivAt a (Polynomial.C c) = 0 := by simp
/-- Evaluating `evalDerivAt a` on `1` gives `0`. -/
theorem evalDerivAt_one {R : Type*} [CommRing R] (a : R) :
    evalDerivAt a 1 = 0 := by simp
/-- Evaluating `evalDerivAt a` on `X` gives `1`. -/
theorem evalDerivAt_X {R : Type*} [CommRing R] (a : R) :
    evalDerivAt a Polynomial.X = 1 := by simp
/-- Evaluating `evalDerivAt a` on `X ^ k` gives `k * a ^ (k - 1)`. -/
theorem evalDerivAt_X_pow {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    evalDerivAt a (Polynomial.X ^ k) = (k : R) * a ^ (k - 1) := by
  simp [Polynomial.derivative_X_pow]
/-- Leibniz rule `D (p * q) = D p * q.eval a + p.eval a * D q` for `evalDerivAt a`. -/
theorem evalDerivAt_leibniz {R : Type*} [CommRing R] (a : R) (p q : Polynomial R) :
    evalDerivAt a (p * q) =
      evalDerivAt a p * (Polynomial.evalRingHom a) q +
        (Polynomial.evalRingHom a) p * evalDerivAt a q := by
  simp only [evalDerivAt_apply, Polynomial.coe_evalRingHom, Polynomial.derivative_mul,
    Polynomial.eval_add, Polynomial.eval_mul]

/-- Coefficientwise polynomial derivative-evaluation operator `(R[X])⟦X⟧ →+ R⟦X⟧` at `a : R`. -/
noncomputable def evalDerivSeriesAt {R : Type*} [CommRing R] (a : R) :
    (Polynomial R)⟦X⟧ →+ R⟦X⟧ := mapCoeffSeries (evalDerivAt a)
/-- Definitional unfolding of `evalDerivSeriesAt`. -/
theorem evalDerivSeriesAt_def {R : Type*} [CommRing R] (a : R) (F : (Polynomial R)⟦X⟧) :
    evalDerivSeriesAt a F = mapCoeffSeries (evalDerivAt a) F := rfl
@[simp, grind =] theorem coeff_evalDerivSeriesAt {R : Type*} [CommRing R] (a : R)
    (F : (Polynomial R)⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (evalDerivSeriesAt a F) = evalDerivAt a (PowerSeries.coeff m F) :=
  coeff_mapCoeffSeries (evalDerivAt a) F m
@[simp] theorem evalDerivSeriesAt_C {R : Type*} [CommRing R] (a : R) (p : Polynomial R) :
    evalDerivSeriesAt a (PowerSeries.C p) = PowerSeries.C (evalDerivAt a p) :=
  mapCoeffSeries_C (evalDerivAt a) p
@[simp] theorem evalDerivSeriesAt_C_mul_X_pow {R : Type*} [CommRing R] (a : R) (p : Polynomial R)
    (k : ℕ) :
    evalDerivSeriesAt a (PowerSeries.C p * PowerSeries.X ^ k) =
      PowerSeries.C (evalDerivAt a p) * PowerSeries.X ^ k :=
  mapCoeffSeries_C_mul_X_pow (evalDerivAt a) p k
@[simp] theorem evalDerivSeriesAt_expand {R : Type*} [CommRing R] (a : R) (p : ℕ) (hp : p ≠ 0)
    (F : (Polynomial R)⟦X⟧) :
    evalDerivSeriesAt a (PowerSeries.expand p hp F) =
      PowerSeries.expand p hp (evalDerivSeriesAt a F) :=
  mapCoeffSeries_expand (evalDerivAt a) p hp F
/-- Leibniz rule for `evalDerivSeriesAt a`. -/
theorem evalDerivSeriesAt_mul {R : Type*} [CommRing R] (a : R) (F G : (Polynomial R)⟦X⟧) :
    evalDerivSeriesAt a (F * G) =
      evalDerivSeriesAt a F * PowerSeries.map (Polynomial.evalRingHom a) G +
        PowerSeries.map (Polynomial.evalRingHom a) F * evalDerivSeriesAt a G :=
  mapCoeffSeries_mul_of_leibniz (Polynomial.evalRingHom a) (evalDerivAt a)
    (evalDerivAt_leibniz a) F G
/-- Power rule for `evalDerivSeriesAt a`. -/
theorem evalDerivSeriesAt_pow {R : Type*} [CommRing R] (a : R) (F : (Polynomial R)⟦X⟧) (d : ℕ) :
    evalDerivSeriesAt a (F ^ d) =
      (d : R⟦X⟧) * PowerSeries.map (Polynomial.evalRingHom a) F ^ (d - 1) *
        evalDerivSeriesAt a F :=
  mapCoeffSeries_pow_of_leibniz (Polynomial.evalRingHom a) (evalDerivAt a)
    (evalDerivAt_leibniz a) (evalDerivAt_one a) F d

/-- Explicit derivative of `1 - C p * X ^ m` under `evalDerivSeriesAt a`. -/
@[simp] theorem evalDerivSeriesAt_one_sub_C_mul_X_pow {R : Type*} [CommRing R] (a : R)
    (p : Polynomial R) (m : ℕ) :
    evalDerivSeriesAt a (1 - PowerSeries.C p * PowerSeries.X ^ m) =
      -(PowerSeries.C (evalDerivAt a p) * PowerSeries.X ^ m) := by
  have h1 : evalDerivSeriesAt a (1 : (Polynomial R)⟦X⟧) = 0 := by
    rw [← map_one (PowerSeries.C (R := Polynomial R)), evalDerivSeriesAt_C, evalDerivAt_one,
      map_zero]
  rw [map_sub, h1, zero_sub, evalDerivSeriesAt_C_mul_X_pow]

/-- Explicit derivative of `(oneSubTermUnit p hm)⁻¹` under `evalDerivSeriesAt a`. -/
theorem evalDerivSeriesAt_val_inv_oneSubTermUnit {R : Type*} [CommRing R] (a : R)
    (p : Polynomial R) {m : ℕ} (hm : 1 ≤ m) :
    evalDerivSeriesAt a (((oneSubTermUnit p hm)⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) =
      PowerSeries.C (evalDerivAt a p) * PowerSeries.X ^ m *
        (((oneSubTermUnit (p.eval a) hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) ^ 2 := by
  rw [evalDerivSeriesAt_def,
    mapCoeffSeries_val_inv_of_leibniz (Polynomial.evalRingHom a) (evalDerivAt a)
      (evalDerivAt_leibniz a) (evalDerivAt_one a) (oneSubTermUnit p hm),
    map_oneSubTermUnit]
  change -(evalDerivSeriesAt a (1 - PowerSeries.C p * PowerSeries.X ^ m) * _) = _
  rw [evalDerivSeriesAt_one_sub_C_mul_X_pow]
  simp [Polynomial.coe_evalRingHom]

/-- Product rule for unit logarithmic derivatives under `evalDerivSeriesAt a`. -/
theorem evalDerivSeriesAt_logDeriv_mul {R : Type*} [CommRing R] (a : R)
    (U₁ U₂ : (Polynomial R)⟦X⟧ˣ) :
    evalDerivSeriesAt a (((U₁ * U₂ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) *
        (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
          (Polynomial R)⟦X⟧ →* R⟦X⟧) (U₁ * U₂))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      evalDerivSeriesAt a (U₁ : (Polynomial R)⟦X⟧) *
          (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
            (Polynomial R)⟦X⟧ →* R⟦X⟧) U₁)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) +
        evalDerivSeriesAt a (U₂ : (Polynomial R)⟦X⟧) *
          (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
            (Polynomial R)⟦X⟧ →* R⟦X⟧) U₂)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  let V₁ : R⟦X⟧ˣ := Units.map (PowerSeries.map (Polynomial.evalRingHom a)) U₁
  let V₂ : R⟦X⟧ˣ := Units.map (PowerSeries.map (Polynomial.evalRingHom a)) U₂
  have hinv : (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
        (Polynomial R)⟦X⟧ →* R⟦X⟧) (U₁ * U₂))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      ((V₂⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ((V₁⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    rw [map_mul, mul_inv_rev]; rfl
  rw [Units.val_mul, evalDerivSeriesAt_mul, hinv]
  change (evalDerivSeriesAt a (U₁ : (Polynomial R)⟦X⟧) * (V₂ : R⟦X⟧) +
      (V₁ : R⟦X⟧) * evalDerivSeriesAt a (U₂ : (Polynomial R)⟦X⟧)) *
    (((V₂⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ((V₁⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = _
  calc (evalDerivSeriesAt a (U₁ : (Polynomial R)⟦X⟧) * (V₂ : R⟦X⟧) +
          (V₁ : R⟦X⟧) * evalDerivSeriesAt a (U₂ : (Polynomial R)⟦X⟧)) *
        (((V₂⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ((V₁⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
      = evalDerivSeriesAt a (U₁ : (Polynomial R)⟦X⟧) *
          ((V₂ : R⟦X⟧) * ((V₂⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) * ((V₁⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) +
        evalDerivSeriesAt a (U₂ : (Polynomial R)⟦X⟧) *
          ((V₁ : R⟦X⟧) * ((V₁⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) * ((V₂⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by ring
    _ = _ := by rw [V₂.mul_inv, V₁.mul_inv, mul_one, mul_one]

/-- Inverse rule for unit logarithmic derivatives under `evalDerivSeriesAt a`. -/
theorem evalDerivSeriesAt_logDeriv_inv {R : Type*} [CommRing R] (a : R)
    (U : (Polynomial R)⟦X⟧ˣ) :
    evalDerivSeriesAt a (((U⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) *
        (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
          (Polynomial R)⟦X⟧ →* R⟦X⟧) U⁻¹)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      -(evalDerivSeriesAt a (U : (Polynomial R)⟦X⟧) *
        (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
          (Polynomial R)⟦X⟧ →* R⟦X⟧) U)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  let V : R⟦X⟧ˣ := Units.map (PowerSeries.map (Polynomial.evalRingHom a)) U
  have h1 : evalDerivSeriesAt a (((U * U⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) *
      (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
        (Polynomial R)⟦X⟧ →* R⟦X⟧) (U * U⁻¹))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 0 := by
    rw [mul_inv_cancel, Units.val_one, ← map_one (PowerSeries.C (R := Polynomial R)),
      evalDerivSeriesAt_C, evalDerivAt_one, map_zero, zero_mul]
  rw [evalDerivSeriesAt_logDeriv_mul] at h1
  exact eq_neg_of_add_eq_zero_right h1

/-- Power rule for unit logarithmic derivatives under `evalDerivSeriesAt a`. -/
theorem evalDerivSeriesAt_logDeriv_pow {R : Type*} [CommRing R] (a : R)
    (U : (Polynomial R)⟦X⟧ˣ) (d : ℕ) :
    evalDerivSeriesAt a (((U ^ d : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) *
        (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
          (Polynomial R)⟦X⟧ →* R⟦X⟧) (U ^ d))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      (d : R⟦X⟧) * (evalDerivSeriesAt a (U : (Polynomial R)⟦X⟧) *
        (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
          (Polynomial R)⟦X⟧ →* R⟦X⟧) U)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  induction d with
  | zero =>
    have h0 : evalDerivSeriesAt a (1 : (Polynomial R)⟦X⟧) = 0 := by
      rw [← map_one (PowerSeries.C (R := Polynomial R)), evalDerivSeriesAt_C, evalDerivAt_one,
        map_zero]
    simp [h0]
  | succ d ih =>
    rw [pow_succ, evalDerivSeriesAt_logDeriv_mul, ih]; push_cast; ring

/-- Infinite-product logarithmic differentiation for `evalDerivSeriesAt a` (`formalSeriesSum`
form, valid over every `CommRing R` with no topology). -/
theorem evalDerivSeriesAt_eq_mul_formalSeriesSum {R : Type*} [CommRing R] (a : R)
    {F : (Polynomial R)⟦X⟧} {U : ℕ → (Polynomial R)⟦X⟧ˣ}
    (hU : ∀ k, PowerSeries.X ^ (k + 1) ∣ (U k : (Polynomial R)⟦X⟧) - 1)
    (hF : ∀ m N, m ≤ N → PowerSeries.coeff m F =
      PowerSeries.coeff m (∏ k ∈ Finset.range N, (U k : (Polynomial R)⟦X⟧))) :
    evalDerivSeriesAt a F =
      PowerSeries.map (Polynomial.evalRingHom a) F * formalSeriesSum (fun k ↦
        evalDerivSeriesAt a (U k : (Polynomial R)⟦X⟧) *
          (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
            (Polynomial R)⟦X⟧ →* R⟦X⟧) (U k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) :=
  mapCoeffSeries_eq_map_mul_formalSeriesSum (Polynomial.evalRingHom a) (evalDerivAt a)
    (evalDerivAt_leibniz a) (evalDerivAt_one a) hU hF

/-- Infinite-product logarithmic differentiation for `evalDerivSeriesAt a` (`tsum` form over any
Hausdorff topological commutative ring `R`). -/
theorem evalDerivSeriesAt_eq_mul_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : R) {F : (Polynomial R)⟦X⟧} {U : ℕ → (Polynomial R)⟦X⟧ˣ}
    (hU : ∀ k, PowerSeries.X ^ (k + 1) ∣ (U k : (Polynomial R)⟦X⟧) - 1)
    (hF : ∀ m N, m ≤ N → PowerSeries.coeff m F =
      PowerSeries.coeff m (∏ k ∈ Finset.range N, (U k : (Polynomial R)⟦X⟧))) :
    evalDerivSeriesAt a F =
      PowerSeries.map (Polynomial.evalRingHom a) F * ∑' k : ℕ,
        evalDerivSeriesAt a (U k : (Polynomial R)⟦X⟧) *
          (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
            (Polynomial R)⟦X⟧ →* R⟦X⟧) (U k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  mapCoeffSeries_eq_map_mul_tsum (Polynomial.evalRingHom a) (evalDerivAt a)
    (evalDerivAt_leibniz a) (evalDerivAt_one a) hU hF

/-- **Real analytic `HasDerivAt` bridge**: for any `F : (Polynomial ℝ)⟦X⟧`, `a : ℝ`, and `m : ℕ`,
the real function `x ↦ coeff m (map (evalRingHom x) F)` has calculus derivative
`coeff m (evalDerivSeriesAt a F)` at `a`. -/
theorem hasDerivAt_coeff_map_evalRingHom_real (F : (Polynomial ℝ)⟦X⟧) (a : ℝ) (m : ℕ) :
    HasDerivAt
      (fun x : ℝ ↦ PowerSeries.coeff m (PowerSeries.map (Polynomial.evalRingHom x) F))
      (PowerSeries.coeff m (evalDerivSeriesAt a F)) a := by
  simpa only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, coeff_evalDerivSeriesAt,
    evalDerivAt_apply] using (PowerSeries.coeff m F).hasDerivAt a

/-- **Real analytic `deriv` bridge**: `deriv (fun x : ℝ ↦ coeff m (map (evalRingHom x) F)) a`
equals `coeff m (evalDerivSeriesAt a F)`. -/
theorem deriv_coeff_map_evalRingHom_real (F : (Polynomial ℝ)⟦X⟧) (a : ℝ) (m : ℕ) :
    deriv (fun x : ℝ ↦ PowerSeries.coeff m (PowerSeries.map (Polynomial.evalRingHom x) F)) a =
      PowerSeries.coeff m (evalDerivSeriesAt a F) :=
  (hasDerivAt_coeff_map_evalRingHom_real F a m).deriv

/-! ### Shared bivariate and trivariate summation and polynomial-extraction helpers -/

/-- Fiberwise double-weight summation identity over a finite partition family `S`. -/
theorem sum_range_double_weight {R : Type*} [CommRing R] (m : ℕ)
    (S : Finset (ColoredPartition id m)) (st₁ st₂ : ColoredPartition id m → ℕ)
    (hst₁ : ∀ Λ ∈ S, st₁ Λ ≤ m) (hst₂ : ∀ Λ ∈ S, st₂ Λ ≤ m) (z w : R) :
    (∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        (((S.filter fun Λ ↦ st₂ Λ = j ∧ st₁ Λ = k).card : R) * z ^ k * w ^ j)) =
      ∑ Λ ∈ S, z ^ st₁ Λ * w ^ st₂ Λ := by
  calc (∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          (((S.filter fun Λ ↦ st₂ Λ = j ∧ st₁ Λ = k).card : R) * z ^ k * w ^ j))
      = ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          ∑ Λ ∈ S.filter (fun Λ ↦ st₂ Λ = j ∧ st₁ Λ = k), z ^ st₁ Λ * w ^ st₂ Λ :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun Λ hΛ ↦ by
            obtain ⟨_, hj, hk⟩ := Finset.mem_filter.mp hΛ; rw [hk, hj]
    _ = ∑ k ∈ Finset.range (m + 1),
          ∑ Λ ∈ S.filter (fun Λ ↦ st₁ Λ = k), z ^ st₁ Λ * w ^ st₂ Λ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [← Finset.sum_fiberwise_of_maps_to
            (s := S.filter fun Λ ↦ st₁ Λ = k) (t := Finset.range (m + 1)) (g := st₂)
            (fun Λ hΛ ↦ Finset.mem_range.mpr
              (Nat.lt_succ_of_le (hst₂ Λ (Finset.mem_filter.mp hΛ).1)))
            (fun Λ ↦ z ^ st₁ Λ * w ^ st₂ Λ)]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext Λ; simp only [Finset.mem_filter]; tauto
    _ = ∑ Λ ∈ S, z ^ st₁ Λ * w ^ st₂ Λ :=
        Finset.sum_fiberwise_of_maps_to
          (fun Λ hΛ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hst₁ Λ hΛ))) _

/-- Total part count of `Λ : ColoredPartition α m` expressed as sum of multiplicities over
`Λ.parts.toFinset`. -/
theorem card_parts_eq_sum_toFinset_count {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) :
    Λ.parts.card = ∑ p ∈ Λ.parts.toFinset, Λ.parts.count p := by
  have h := congrArg Multiset.card (Multiset.toFinset_sum_count_nsmul_eq Λ.parts)
  simpa only [Multiset.card_sum, Multiset.card_nsmul, Multiset.card_singleton, mul_one] using h.symm

/-- Extract the `X ^ j`-coefficient from `∑ j' ∈ Finset.range (m + 1), C (c j') * X ^ j'` when
`j ≤ m`. -/
theorem coeff_single_sum_poly {R : Type*} [CommRing R] (m j : ℕ) (c : ℕ → R)
    (hj : j ≤ m) :
    (∑ j' ∈ Finset.range (m + 1), Polynomial.C (c j') * Polynomial.X ^ j').coeff j = c j := by
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single j
    (fun j' _ hj' ↦ by rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hj'.symm])
    (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot)]
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]

/-- Extract the `[z^k w^j]` monomial coefficient from a truncated bivariate polynomial sum over
`Polynomial (Polynomial R)`. -/
theorem coeff_coeff_double_sum_poly {R : Type*} [CommRing R] (m k j : ℕ)
    (c : ℕ → ℕ → R) (hzero : ¬ (k ≤ m ∧ j ≤ m) → c k j = 0) :
    ((∑ k' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
        Polynomial.C (Polynomial.C (c k' j')) *
          (Polynomial.X : Polynomial (Polynomial R)) ^ k' *
          (Polynomial.C (Polynomial.X : Polynomial R)) ^ j').coeff k).coeff j = c k j := by
  have hterm : ∀ k' j' k₀ j₀,
      ((Polynomial.C (Polynomial.C (c k' j')) *
          (Polynomial.X : Polynomial (Polynomial R)) ^ k' *
          (Polynomial.C (Polynomial.X : Polynomial R)) ^ j').coeff k₀).coeff j₀ =
        if k₀ = k' ∧ j₀ = j' then c k' j' else 0 := fun k' j' k₀ j₀ ↦ by
    rw [mul_right_comm, ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hk₀ : k₀ = k'
    · subst hk₀
      simp only [ite_true, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, true_and]
      by_cases hj₀ : j₀ = j' <;> simp [hj₀]
    · simp [hk₀]
  simp only [Polynomial.finsetSum_coeff, hterm]
  by_cases hkj : k ≤ m ∧ j ≤ m
  · rw [Finset.sum_eq_single k
        (fun k' _ hk' ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [hk'.symm])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj.1)) hnot),
      Finset.sum_eq_single j
        (fun j' _ hj' ↦ by simp [hj'.symm])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj.2)) hnot)]
    simp
  · rw [hzero hkj]
    refine Finset.sum_eq_zero fun k' hk' ↦ Finset.sum_eq_zero fun j' hj' ↦ ?_
    rw [Finset.mem_range] at hk' hj'
    rw [ite_eq_right (fun ⟨rfl, rfl⟩ ↦ hkj ⟨by omega, by omega⟩)]

/-- Express a bivariate formal power series supported on `j ≤ m` as a double `tsum` in `R⟦X⟧`. -/
theorem bivSeries_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (f : ℕ → ℕ → R) (hf : ∀ m j, m < j → f j m = 0) (w : R) :
    (PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1), f j m * w ^ j) =
      ∑' m : ℕ, PowerSeries.monomial m (∑' j : ℕ, f j m * w ^ j) := by
  rw [PowerSeries.as_tsum (PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1), f j m * w ^ j)]
  refine tsum_congr fun m ↦ congrArg (PowerSeries.monomial m) ?_
  rw [PowerSeries.coeff_mk]; symm
  refine tsum_eq_sum (s := Finset.range (m + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj; rw [hf m j hj, zero_mul]

/-- Express a trivariate formal power series supported on `k ≤ m ∧ j ≤ m` as a triple `tsum` in
`R⟦X⟧`. -/
theorem trivSeries_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (f : ℕ → ℕ → ℕ → ℕ) (hf_k : ∀ m k, m < k → ∀ j, f j k m = 0)
    (hf_j : ∀ m j, m < j → ∀ k, f j k m = 0) (z w : R) :
    (PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        (f j k m : R) * z ^ k * w ^ j) =
      ∑' m : ℕ, PowerSeries.monomial m
        (∑' k : ℕ, ∑' j : ℕ, (f j k m : R) * z ^ k * w ^ j) := by
  rw [PowerSeries.as_tsum
    (PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      (f j k m : R) * z ^ k * w ^ j)]
  refine tsum_congr fun m ↦ congrArg (PowerSeries.monomial m) ?_
  rw [PowerSeries.coeff_mk]; symm
  rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; simp [hf_k m k hk]]
  refine Finset.sum_congr rfl fun k _ ↦ tsum_eq_sum (s := Finset.range (m + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [hf_j m j hj k, Nat.cast_zero, zero_mul, zero_mul]

end Papers.arxiv_2607_27753
