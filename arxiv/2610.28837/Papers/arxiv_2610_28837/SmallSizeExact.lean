module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Subset sums of power values over
   Galois rings", arXiv:2610.28837, https://arxiv.org/abs/2610.28837. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28837.GaloisRing
public import Papers.arxiv_2610_28837.CycleSieve
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Group.AddChar

/-!
# Fourier Subset-Sum Inversion, Small-Size Obstructions, and Index-One Field Counts

This module establishes the character generating series and exact Fourier inversion formula for
fixed-size subset sums over the nonzero $d$-th power values $P \subseteq \mathrm{GR}(p^m, p^{mf})$,
defines uniform relative equidistribution along prime-power sequences, proves the $n = 1$ and
$n = 2$ small-size obstructions (including negation symmetry of $P$, the exact target-zero count
$N_P(2, 0)$ in terms of the two-torsion count $T$, and the uniform ratio bound for $N_P(2, 0)$),
and derives the exact count, uniform relative error, and uniform fixed-size asymptotic expansion in
the index-one finite-field case ($m = 1$, $g = 1$). All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_28837.charGenSeries`, `Papers.arxiv_2610_28837.coeff_charGenSeries`,
  `Papers.arxiv_2610_28837.coeff_charGenSeries_one`,
  `Papers.arxiv_2610_28837.subsetSumCount_eq_fourier`,
  `Papers.arxiv_2610_28837.subsetSumCount_sub_mainTerm_eq`: character generating function
  $F_\psi(z)$ and exact Fourier inversion for $N_P(n, b)$.
- `Papers.arxiv_2610_28837.UniformRelEquidistributed`,
  `Papers.arxiv_2610_28837.uniformRelEquidistributed_iff`,
  `Papers.arxiv_2610_28837.subsetSumCount_one_zero`,
  `Papers.arxiv_2610_28837.one_le_uniformRelError_one`,
  `Papers.arxiv_2610_28837.not_uniformRelEquidistributed_one`: uniform relative equidistribution
  predicate and unconditional failure at $n = 1$.
- `Papers.arxiv_2610_28837.twoTorsionCount`,
  `Papers.arxiv_2610_28837.neg_mem_powerValues_iff`,
  `Papers.arxiv_2610_28837.neg_notMem_powerValues`,
  `Papers.arxiv_2610_28837.subsetSumCount_two_zero`,
  `Papers.arxiv_2610_28837.twoTorsionCount_eq`,
  `Papers.arxiv_2610_28837.abs_pairZeroRatio_sub_subgroupIndex_le`: negation symmetry of $P$,
  exact pair count $N_P(2, 0) = \mathbf{1}_{-1 \in H}(N - T)/2$, exact two-torsion count $T$, and
  uniform $O_{m,d}(q^{-1})$ estimate for the target-zero ratio.
- `Papers.arxiv_2610_28837.mem_powerValues_one_of_subgroupIndex_eq_one`,
  `Papers.arxiv_2610_28837.numPowerValues_one_of_subgroupIndex_eq_one`,
  `Papers.arxiv_2610_28837.fieldExactTerm`,
  `Papers.arxiv_2610_28837.subsetSumCount_field_index_one`,
  `Papers.arxiv_2610_28837.uniformRelError_field_index_one`,
  `Papers.arxiv_2610_28837.uniformRelError_field_index_one_attained_zero`,
  `Papers.arxiv_2610_28837.abs_uniformRelError_field_index_one_ratio_sub_one_le`: exact subset
  count, relative error $\rho_n(q)$, and uniform asymptotic expansion in the index-one field case.

## Source correspondence

`manuscript.tex` (`arXiv:2610.28837`):
- Section 1 & Section 9 (equidistribution): `UniformRelEquidistributed`,
  `uniformRelEquidistributed_def`, `uniformRelEquidistributed_iff`.
- Section 5 (`\eqref{eq:subsetcoeff}`, `\eqref{eq:Fourier}`): `charGenSeries`,
  `charGenSeries_def`, `coeff_charGenSeries`, `coeff_charGenSeries_one`,
  `subsetSumCount_eq_fourier`, `subsetSumCount_sub_mainTerm_eq`.
- Section 9, Proposition 8 (, `\eqref{eq:pairs}`, `\eqref{eq:T}`,
  `\eqref{eq:pairratio}`): `subsetSumCount_one_zero`, `one_le_uniformRelError_one`,
  `not_uniformRelEquidistributed_one`, `twoTorsionCount`, `twoTorsionCount_def`,
  `mem_twoTorsion_iff`, `twoTorsionCount_le_numPowerValues`, `neg_mem_powerValues_iff`,
  `neg_notMem_powerValues`, `two_dvd_numPowerValues_sub_twoTorsionCount`,
  `subsetSumCount_two_zero`, `two_mul_subsetSumCount_two_zero`, `twoTorsionCount_eq`,
  `abs_pairZeroRatio_sub_subgroupIndex_le`.
- Appendix B, Proposition 11 (, `\eqref{eq:fieldexact}`,
  `\eqref{eq:fieldrho}`, `\eqref{eq:fieldsharp}`):
  `mem_powerValues_one_of_subgroupIndex_eq_one`, `numPowerValues_one_of_subgroupIndex_eq_one`,
  `fieldExactTerm`, `fieldExactTerm_def`, `subsetSumCount_field_index_one`,
  `uniformRelError_field_index_one`, `uniformRelError_field_index_one_attained_zero`,
  `abs_uniformRelError_field_index_one_ratio_sub_one_le`.

## Formalization Notes

None.
-/

public section

open scoped Finset
open scoped Papers.arxiv_2610_28837

namespace Papers.arxiv_2610_28837

/-! ### 1. Character generating series and exact Fourier inversion -/

/-- The character generating series $F_\psi(z) = \prod_{y \in P} (1 + \psi(y) z)$ over
$\mathbb{C}$ associated to an additive character $\psi$ of `GaloisRing p m f`. -/
@[expose] noncomputable def charGenSeries (p : ℕ) [Fact p.Prime] (m f d : ℕ)
    (ψ : AddChar (GaloisRing p m f) ℂ) : PowerSeries ℂ :=
  prodOneAddSeries (powerValues p m f d) (fun y ↦ ψ y)

/-- Explicit unfolding of `charGenSeries p m f d ψ`. -/
theorem charGenSeries_def (p : ℕ) [Fact p.Prime] (m f d : ℕ)
    (ψ : AddChar (GaloisRing p m f) ℂ) :
    charGenSeries p m f d ψ = prodOneAddSeries (powerValues p m f d) (fun y ↦ ψ y) := by rfl

/-- The degree-$n$ coefficient of `charGenSeries p m f d ψ` equals
$\sum_{T \subseteq P,\, |T| = n} \psi(\sum_{y \in T} y)$. -/
theorem coeff_charGenSeries (p : ℕ) [Fact p.Prime] (m f d n : ℕ)
    (ψ : AddChar (GaloisRing p m f) ℂ) :
    PowerSeries.coeff n (charGenSeries p m f d ψ) =
      ∑ T ∈ (powerValues p m f d).powersetCard n, ψ (∑ y ∈ T, y) := by
  rw [charGenSeries_def, coeff_prodOneAddSeries]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [AddChar.map_sum_eq_prod]

/-- At the trivial additive character `1`, the degree-$n$ coefficient of `charGenSeries p m f d 1`
equals $\binom{N}{n}$. -/
theorem coeff_charGenSeries_one (p : ℕ) [Fact p.Prime] (m f d n : ℕ) :
    PowerSeries.coeff n (charGenSeries p m f d 1) = ((numPowerValues p m f d).choose n : ℂ) := by
  rw [charGenSeries_def]
  have hconst : (fun y : GaloisRing p m f ↦ (1 : AddChar (GaloisRing p m f) ℂ) y) =
      fun _ ↦ 1 := by ext y; exact one_apply y
  rw [hconst, coeff_prodOneAddSeries_one, numPowerValues_def]

/-- Exact Fourier inversion for `subsetSumCount p m f d n b` when `1 ≤ f`. -/
theorem subsetSumCount_eq_fourier {p m f : ℕ} [hp : Fact p.Prime] (hf : 1 ≤ f) (d n : ℕ)
    (b : GaloisRing p m f) :
    (subsetSumCount p m f d n b : ℂ) =
      (((p ^ f : ℂ) ^ m)⁻¹) *
        ∑ ψ : AddChar (GaloisRing p m f) ℂ,
          ψ (-b) * PowerSeries.coeff n (charGenSeries p m f d ψ) := by
  classical
  have hcard : (Fintype.card (GaloisRing p m f) : ℂ) = (p ^ f : ℂ) ^ m := by
    exact_mod_cast card_galoisRing p m hf
  have hq_ne : (p ^ f : ℂ) ^ m ≠ 0 := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    positivity
  have hsum :
      (∑ ψ : AddChar (GaloisRing p m f) ℂ,
        ψ (-b) * PowerSeries.coeff n (charGenSeries p m f d ψ)) =
      ∑ T ∈ (powerValues p m f d).powersetCard n,
        if ∑ y ∈ T, y = b then (p ^ f : ℂ) ^ m else 0 := by
    simp_rw [coeff_charGenSeries, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hmul : ∀ ψ : AddChar (GaloisRing p m f) ℂ,
        ψ (-b) * ψ (∑ y ∈ T, y) = ψ ((∑ y ∈ T, y) - b) := fun ψ ↦ by
      rw [← ψ.map_add_eq_mul, add_comm, ← sub_eq_add_neg]
    simp_rw [hmul, AddChar.sum_apply_eq_ite, sub_eq_zero, hcard]
  rw [hsum, Finset.mul_sum]
  have hterm :
      (∑ T ∈ (powerValues p m f d).powersetCard n,
        ((p ^ f : ℂ) ^ m)⁻¹ * if ∑ y ∈ T, y = b then (p ^ f : ℂ) ^ m else 0) =
      ∑ T ∈ (powerValues p m f d).powersetCard n,
        if ∑ y ∈ T, y = b then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs <;> simp [inv_mul_cancel₀ hq_ne]
  rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    subsetSumCount_eq_card_filter_powersetCard]

/-- Separation of the trivial-character main term $q^{-m} \binom{N}{n}$ from `subsetSumCount` in
Fourier inversion when `1 ≤ f`. -/
theorem subsetSumCount_sub_mainTerm_eq {p m f : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (d n : ℕ)
    (b : GaloisRing p m f) :
    (subsetSumCount p m f d n b : ℂ) -
        (((p ^ f : ℂ) ^ m)⁻¹) * ((numPowerValues p m f d).choose n : ℂ) =
      (((p ^ f : ℂ) ^ m)⁻¹) *
        ∑ ψ ∈ (Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | ψ ≠ 1}).toFinset,
          ψ (-b) * PowerSeries.coeff n (charGenSeries p m f d ψ) := by
  classical
  have hsplit : (Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | ψ ≠ 1}).toFinset =
      (Finset.univ : Finset (AddChar (GaloisRing p m f) ℂ)).erase 1 := by ext ψ; simp
  rw [subsetSumCount_eq_fourier hf d n b, hsplit]
  have hsum :
      (∑ ψ : AddChar (GaloisRing p m f) ℂ,
        ψ (-b) * PowerSeries.coeff n (charGenSeries p m f d ψ)) =
      ((numPowerValues p m f d).choose n : ℂ) +
        ∑ ψ ∈ (Finset.univ : Finset (AddChar (GaloisRing p m f) ℂ)).erase 1,
          ψ (-b) * PowerSeries.coeff n (charGenSeries p m f d ψ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : AddChar (GaloisRing p m f) ℂ))]
    congr 1; rw [one_apply, one_mul, coeff_charGenSeries_one]
  rw [hsum, mul_add, add_sub_cancel_left]

/-! ### 2. Uniform relative equidistribution and $n = 1$ obstruction -/

/-- Uniform relative equidistribution at length `m`, exponent `d`, and subset size `n` along a
sequence of primes `p` and extension degrees `f`: $\rho_n(p_j^{f_j}) \to 0$ as $j \to \infty$. -/
@[expose] def UniformRelEquidistributed (m d n : ℕ) (p f : ℕ → ℕ)
    [∀ j, Fact ((p j).Prime)] : Prop :=
  Filter.Tendsto (fun j ↦ uniformRelError (p j) m (f j) d n) Filter.atTop (nhds 0)

/-- Explicit unfolding of `UniformRelEquidistributed m d n p f`. -/
theorem uniformRelEquidistributed_def (m d n : ℕ) (p f : ℕ → ℕ)
    [∀ j, Fact ((p j).Prime)] :
    UniformRelEquidistributed m d n p f =
      Filter.Tendsto (fun j ↦ uniformRelError (p j) m (f j) d n) Filter.atTop (nhds 0) := by rfl

/-- Epsilon characterization of `UniformRelEquidistributed m d n p f`. -/
theorem uniformRelEquidistributed_iff (m d n : ℕ) (p f : ℕ → ℕ)
    [∀ j, Fact ((p j).Prime)] :
    UniformRelEquidistributed m d n p f ↔
      ∀ ε > 0, ∀ᶠ j in Filter.atTop, uniformRelError (p j) m (f j) d n < ε := by
  rw [uniformRelEquidistributed_def, Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ (h ε hε).mono fun j hj ↦ ?_, fun h ε hε ↦ (h ε hε).mono fun j hj ↦ ?_⟩
  · rwa [Real.dist_eq, sub_zero, abs_of_nonneg (uniformRelError_nonneg (p j) m (f j) d n)] at hj
  · rwa [Real.dist_eq, sub_zero, abs_of_nonneg (uniformRelError_nonneg (p j) m (f j) d n)]

/-- At subset size `1` and target `0`, `subsetSumCount p m f d 1 0 = 0` because
`0 ∉ powerValues p m f d`. -/
theorem subsetSumCount_one_zero (p : ℕ) [Fact p.Prime] (m f d : ℕ) :
    subsetSumCount p m f d 1 0 = 0 := by
  classical
  rw [subsetSumCount_eq_card_filter_powersetCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
  subst hy; rw [Finset.sum_singleton]; intro hy0
  exact zero_notMem_powerValues p m f d
    (hy0 ▸ (Finset.mem_powersetCard.mp hS).1 (Finset.mem_singleton_self y))

/-- For `1 ≤ m`, `uniformRelError p m f d 1` is at least `1` (attained at target `0`). -/
theorem one_le_uniformRelError_one {p m f d : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) :
    1 ≤ uniformRelError p m f d 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hN_pos : (0 : ℝ) < (numPowerValues p m f d : ℝ) :=
    Nat.cast_pos.mpr (one_le_numPowerValues hm d)
  have hden_ne : (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose 1 : ℝ)) ≠ 0 := by
    rw [Nat.choose_one_right]; positivity
  have hratio : (subsetSumCount p m f d 1 0 : ℝ) /
      (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose 1 : ℝ)) = 0 :=
    (div_eq_iff hden_ne).mpr (by simp [subsetSumCount_one_zero])
  have h0 : (1 : ℝ) ≤ |(subsetSumCount p m f d 1 0 : ℝ) /
      (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose 1 : ℝ)) - 1| := by
    rw [hratio]; norm_num
  exact h0.trans (le_uniformRelError p m f d 1 0)

/-- For `1 ≤ m`, uniform relative equidistribution at subset size `1` fails along every
prime-power sequence. -/
theorem not_uniformRelEquidistributed_one {m d : ℕ} (hm : 1 ≤ m)
    (p f : ℕ → ℕ) [∀ j, Fact ((p j).Prime)] :
    ¬ UniformRelEquidistributed m d 1 p f := by
  rw [uniformRelEquidistributed_iff]
  push Not
  refine ⟨1, one_pos, Filter.frequently_atTop.mpr fun N ↦
    ⟨N, le_rfl, one_le_uniformRelError_one hm⟩⟩

/-! ### 3. Size $n = 2$ negation symmetry, two-torsion, and target-zero count -/

/-- Number $T = |\{y \in P : 2y = 0\}|$ of two-torsion power values in `GaloisRing p m f`. -/
@[expose] noncomputable def twoTorsionCount (p : ℕ) [Fact p.Prime] (m f d : ℕ) : ℕ :=
  #(Set.toFinite {y : GaloisRing p m f | y ∈ powerValues p m f d ∧
    (2 : GaloisRing p m f) * y = 0}).toFinset

/-- Explicit unfolding of `twoTorsionCount p m f d`. -/
theorem twoTorsionCount_def (p : ℕ) [Fact p.Prime] (m f d : ℕ) :
    twoTorsionCount p m f d =
      #(Set.toFinite {y : GaloisRing p m f | y ∈ powerValues p m f d ∧
        (2 : GaloisRing p m f) * y = 0}).toFinset := by rfl

/-- Membership characterization for the finite set counted by `twoTorsionCount p m f d`. -/
lemma mem_twoTorsion_iff {p m f d : ℕ} [Fact p.Prime] {y : GaloisRing p m f} :
    y ∈ (Set.toFinite {y : GaloisRing p m f | y ∈ powerValues p m f d ∧
        (2 : GaloisRing p m f) * y = 0}).toFinset ↔
      y ∈ powerValues p m f d ∧ (2 : GaloisRing p m f) * y = 0 := by simp

/-- Equivalence of `twoTorsionCount p m f d` with filtering `powerValues p m f d`. -/
theorem twoTorsionCount_eq_card_filter (p : ℕ) [Fact p.Prime] (m f d : ℕ)
    [DecidablePred fun y : GaloisRing p m f ↦ (2 : GaloisRing p m f) * y = 0] :
    twoTorsionCount p m f d =
      #{y ∈ powerValues p m f d | (2 : GaloisRing p m f) * y = 0} := by
  rw [twoTorsionCount_def]; congr 1; ext y; simp [Finset.mem_filter]

/-- `twoTorsionCount p m f d` never exceeds `numPowerValues p m f d`. -/
theorem twoTorsionCount_le_numPowerValues (p : ℕ) [Fact p.Prime] (m f d : ℕ) :
    twoTorsionCount p m f d ≤ numPowerValues p m f d := by
  rw [twoTorsionCount_def, numPowerValues_def]
  exact Finset.card_le_card fun y hy ↦ (mem_twoTorsion_iff.mp hy).1

/-- Helper: elements of `layerPowerValues p m f d j` do not belong to `pPowIdeal p m f (j * d + 1)`.
-/
private lemma notMem_succ_pPowIdeal_of_mem_layerPowerValues {p m f d j : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hj : j ≤ maxLayerIndex m d) {y : GaloisRing p m f}
    (hy : y ∈ layerPowerValues p m f d j) : y ∉ pPowIdeal p m f (j * d + 1) := by
  have hlt := mul_lt_length_of_le_maxLayerIndex hm hd hj
  obtain ⟨z, hz, rfl⟩ := mem_layerPowerValues_iff.mp hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [coe_mulPowEquiv_mk]
  intro hmem
  obtain ⟨w, hw⟩ := mem_pPowIdeal_iff_dvd.mp hmem
  have hann : (p : GaloisRing p m f) ^ (j * d) * (x - (p : GaloisRing p m f) * w) = 0 := by
    rw [mul_sub, hw, pow_succ, mul_assoc, sub_self]
  have hx1 : x - (p : GaloisRing p m f) * w ∈ pPowIdeal p m f 1 :=
    pPowIdeal_antitone p m f (by omega) ((mem_annihilator_p_pow_iff p m f (j * d) _).mp hann)
  rw [← ker_residueHom hm, RingHom.mem_ker, map_sub, map_mul, map_natCast,
    CharP.cast_eq_zero, zero_mul, sub_zero] at hx1
  obtain ⟨u, hu⟩ := Units.mem_nthPowerFinset_iff.mp hz
  have hunit : IsUnit (Ideal.Quotient.mk (pPowIdeal p m f (m - j * d)) x) :=
    hu ▸ (u ^ d).isUnit
  have hne := (isUnit_quotientRing_iff (by omega) (Nat.sub_le m (j * d))).mp hunit
  rw [quotResidueHom_mk] at hne
  exact hne hx1

/-- Negation symmetry of `powerValues p m f d` when `-1` is a $d$-th power in `GaloisField p f`. -/
theorem neg_mem_powerValues_iff {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hpd : ¬ p ∣ d)
    (hneg : (-1 : GaloisField p f) ∈ Units.nthPowerFinset (GaloisField p f) d)
    (y : GaloisRing p m f) :
    y ∈ powerValues p m f d ↔ -y ∈ powerValues p m f d := by
  let v : QuotientRing p m f m := Ideal.Quotient.mk (pPowIdeal p m f m) (-1 : GaloisRing p m f)
  have hv_mem : v ∈ Units.nthPowerFinset (QuotientRing p m f m) d := by
    rw [mem_nthPowerFinset_quotientRing_iff hm le_rfl hf hpd]
    simpa [v, quotResidueHom_mk] using hneg
  obtain ⟨u, hu⟩ := Units.mem_nthPowerFinset_iff.mp hv_mem
  let w : GaloisRing p m f := quotientRingEquivTrunc le_rfl (u : QuotientRing p m f m)
  have hw_pow : w ^ d = -1 := by
    have hev : quotientRingEquivTrunc (p := p) (m := m) (f := f) le_rfl v = -1 := by
      rw [quotientRingEquivTrunc_mk, map_neg, map_one]
    calc
      w ^ d = quotientRingEquivTrunc le_rfl ((u ^ d : (QuotientRing p m f m)ˣ) :
          QuotientRing p m f m) := by simp [w, Units.val_pow_eq_pow_val]
      _ = -1 := by rw [hu, hev]
  have hfwd : ∀ z : GaloisRing p m f, z ∈ powerValues p m f d → -z ∈ powerValues p m f d := by
    intro z hz
    obtain ⟨hz0, x, rfl⟩ := mem_powerValues_iff.mp hz
    refine mem_powerValues_iff.mpr ⟨neg_ne_zero.mpr hz0, w * x, ?_⟩
    rw [mul_pow, hw_pow, neg_one_mul]
  exact ⟨hfwd y, fun hny ↦ by simpa using hfwd (-y) hny⟩

/-- Disjointness of `powerValues p m f d` from `-powerValues p m f d` when `-1` is not a $d$-th
power in `GaloisField p f`. -/
theorem neg_notMem_powerValues {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (hneg : (-1 : GaloisField p f) ∉ Units.nthPowerFinset (GaloisField p f) d)
    {y : GaloisRing p m f} (hy : y ∈ powerValues p m f d) :
    -y ∉ powerValues p m f d := by
  intro hny
  rw [powerValues_eq_biUnion_layerPowerValues hm hd, Finset.mem_disjiUnion] at hy hny
  obtain ⟨j₁, hj₁_mem, hy₁⟩ := hy
  obtain ⟨j₂, hj₂_mem, hy₂⟩ := hny
  have hj₁ : j₁ ≤ maxLayerIndex m d := (Finset.mem_Icc.mp hj₁_mem).2
  have hj₂ : j₂ ≤ maxLayerIndex m d := (Finset.mem_Icc.mp hj₂_mem).2
  have hj_eq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hy₂_ideal : -y ∈ pPowIdeal p m f (j₂ * d) :=
        (mem_layerPowerValues_iff_coset hm hf (by omega) hpd hj₂).mp hy₂ |>.1
      have hle : j₁ * d + 1 ≤ j₂ * d := by nlinarith [Nat.mul_le_mul_right d hlt]
      have hy_succ : y ∈ pPowIdeal p m f (j₁ * d + 1) := by
        simpa using Submodule.neg_mem _ (pPowIdeal_antitone p m f hle hy₂_ideal)
      exact (notMem_succ_pPowIdeal_of_mem_layerPowerValues hm (by omega) hj₁ hy₁ hy_succ).elim
    · rfl
    · have hy₁_ideal : y ∈ pPowIdeal p m f (j₁ * d) :=
        (mem_layerPowerValues_iff_coset hm hf (by omega) hpd hj₁).mp hy₁ |>.1
      have hle : j₂ * d + 1 ≤ j₁ * d := by nlinarith [Nat.mul_le_mul_right d hgt]
      have hny_succ : -y ∈ pPowIdeal p m f (j₂ * d + 1) :=
        Submodule.neg_mem _ (pPowIdeal_antitone p m f hle hy₁_ideal)
      exact (notMem_succ_pPowIdeal_of_mem_layerPowerValues hm (by omega) hj₂ hy₂ hny_succ).elim
  subst hj_eq
  obtain ⟨z₁, hz₁, hzy₁⟩ := mem_layerPowerValues_iff.mp hy₁
  obtain ⟨z₂, hz₂, hzy₂⟩ := mem_layerPowerValues_iff.mp hy₂
  have hsum_zero : (mulPowEquiv p m f (j₁ * d) (z₁ + z₂) : GaloisRing p m f) = 0 := by
    rw [map_add, Submodule.coe_add, hzy₁, hzy₂, add_neg_cancel]
  have hzero_val : (mulPowEquiv p m f (j₁ * d) (z₁ + z₂) : GaloisRing p m f) =
      (mulPowEquiv p m f (j₁ * d) 0 : GaloisRing p m f) := by
    rw [map_zero, Submodule.coe_zero, hsum_zero]
  have hz₂_eq : z₂ = -z₁ := eq_neg_of_add_eq_zero_right <|
    (mulPowEquiv p m f (j₁ * d)).injective (Subtype.ext hzero_val)
  have hlt := mul_lt_length_of_le_maxLayerIndex hm (by omega) hj₁
  have hs1 : 1 ≤ m - j₁ * d := by omega
  have hsm : m - j₁ * d ≤ m := Nat.sub_le m (j₁ * d)
  rw [mem_nthPowerFinset_quotientRing_iff hs1 hsm hf hpd] at hz₁ hz₂
  rw [hz₂_eq, map_neg] at hz₂
  obtain ⟨u₁, hu₁⟩ := Units.mem_nthPowerFinset_iff.mp hz₁
  obtain ⟨u₂, hu₂⟩ := Units.mem_nthPowerFinset_iff.mp hz₂
  apply hneg
  refine Units.mem_nthPowerFinset_iff.mpr ⟨u₂ * u₁⁻¹, ?_⟩
  have hpow : (((u₂ * u₁⁻¹) ^ d : (GaloisField p f)ˣ) : GaloisField p f) =
      ((u₂ ^ d : (GaloisField p f)ˣ) : GaloisField p f) *
        (((u₁ ^ d : (GaloisField p f)ˣ) : GaloisField p f))⁻¹ := by
    rw [mul_pow, inv_pow, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [hpow, hu₁, hu₂, neg_mul, mul_inv_cancel₀ (hu₁ ▸ (u₁ ^ d).ne_zero)]

/-- Helper: when `-1 ∈ H`, twice `subsetSumCount p m f d 2 0` equals
`numPowerValues p m f d - twoTorsionCount p m f d`. -/
theorem two_mul_subsetSumCount_two_zero {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hpd : ¬ p ∣ d)
    (hneg : (-1 : GaloisField p f) ∈ Units.nthPowerFinset (GaloisField p f) d) :
    2 * subsetSumCount p m f d 2 0 = numPowerValues p m f d - twoTorsionCount p m f d := by
  classical
  let A : Finset (GaloisRing p m f) :=
    (powerValues p m f d).filter fun y ↦ (2 : GaloisRing p m f) * y ≠ 0
  let B : Finset (GaloisRing p m f) :=
    (powerValues p m f d).filter fun y ↦ (2 : GaloisRing p m f) * y = 0
  let C : Finset (Finset (GaloisRing p m f)) :=
    ((powerValues p m f d).powersetCard 2).filter fun S ↦ ∑ x ∈ S, x = 0
  have hA_card : #A = numPowerValues p m f d - twoTorsionCount p m f d := by
    have hpart : #B + #A = numPowerValues p m f d := by
      rw [numPowerValues_def]; exact Finset.card_filter_add_card_filter_not _
    have hB_card : #B = twoTorsionCount p m f d := (twoTorsionCount_eq_card_filter p m f d).symm
    omega
  have hC_card : #C = subsetSumCount p m f d 2 0 :=
    (subsetSumCount_eq_card_filter_powersetCard p m f d 2 0).symm
  have hmaps : ∀ y ∈ A, ({y, -y} : Finset (GaloisRing p m f)) ∈ C := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyP, hy2⟩
    have hnyP : -y ∈ powerValues p m f d := (neg_mem_powerValues_iff hm hf hpd hneg y).mp hyP
    have hne : y ≠ -y := fun heq ↦ hy2 (by rw [two_mul]; nth_rw 2 [heq]; exact add_neg_cancel y)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hyP
      · rw [Finset.mem_singleton.mp hx']; exact hnyP
    · rw [Finset.sum_pair hne, add_neg_cancel]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun y : GaloisRing p m f ↦ ({y, -y} :
      Finset (GaloisRing p m f))) (s := A) (t := C) hmaps
  have hfib_two : ∀ S ∈ C, #{y ∈ A | ({y, -y} : Finset (GaloisRing p m f)) = S} = 2 := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hSsum⟩
    rcases Finset.mem_powersetCard.mp hSpow with ⟨hSsub, hScard⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hScard
    have hb_eq : b = -a := eq_neg_of_add_eq_zero_right (by rwa [Finset.sum_pair hab] at hSsum)
    subst hb_eq
    have haP : a ∈ powerValues p m f d := hSsub (Finset.mem_insert_self a _)
    have hnaP : -a ∈ powerValues p m f d :=
      hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self (-a)))
    have ha2 : (2 : GaloisRing p m f) * a ≠ 0 := fun h ↦
      hab (eq_neg_of_add_eq_zero_left (by rwa [← two_mul]))
    have hna2 : (2 : GaloisRing p m f) * (-a) ≠ 0 := by rw [mul_neg, neg_ne_zero]; exact ha2
    have hset : A.filter (fun y ↦ ({y, -y} : Finset (GaloisRing p m f)) = {a, -a}) = {a, -a} := by
      ext y; rw [Finset.mem_filter]
      refine ⟨fun ⟨_, hy⟩ ↦ by rw [← hy]; exact Finset.mem_insert_self y _, fun hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact ⟨Finset.mem_filter.mpr ⟨haP, ha2⟩, rfl⟩
      · rw [Finset.mem_singleton.mp hy']
        exact ⟨Finset.mem_filter.mpr ⟨hnaP, hna2⟩, by rw [neg_neg, Finset.pair_comm]⟩
    rw [hset, Finset.card_pair hab]
  rw [Finset.sum_congr rfl hfib_two, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
  omega

/-- Divisibility `2 ∣ numPowerValues p m f d - twoTorsionCount p m f d` when `-1 ∈ H`. -/
theorem two_dvd_numPowerValues_sub_twoTorsionCount {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hpd : ¬ p ∣ d)
    (hneg : (-1 : GaloisField p f) ∈ Units.nthPowerFinset (GaloisField p f) d) :
    2 ∣ numPowerValues p m f d - twoTorsionCount p m f d :=
  ⟨subsetSumCount p m f d 2 0, (two_mul_subsetSumCount_two_zero hm hf hpd hneg).symm⟩

/-- Exact target-zero pair count $N_P(2, 0)$ in terms of `numPowerValues p m f d` and
`twoTorsionCount p m f d`. -/
theorem subsetSumCount_two_zero {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) :
    subsetSumCount p m f d 2 0 =
      @ite ℕ ((-1 : GaloisField p f) ∈ Units.nthPowerFinset (GaloisField p f) d)
        (Classical.propDecidable _)
        ((numPowerValues p m f d - twoTorsionCount p m f d) / 2) 0 := by
  classical
  split_ifs with hneg
  · have h2 := two_mul_subsetSumCount_two_zero hm hf hpd hneg; omega
  · rw [subsetSumCount_eq_card_filter_powersetCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hsum
    rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hScard
    rw [Finset.sum_pair hab] at hsum
    have hb : b = -a := eq_neg_of_add_eq_zero_right hsum
    exact neg_notMem_powerValues hm hf hd hpd hneg (hSsub (Finset.mem_insert_self a _))
      (hb ▸ hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))

/-- When `p ≠ 2` and `1 ≤ m`, `twoTorsionCount p m f d = 0`. -/
theorem twoTorsionCount_of_ne_two {p m f d : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hp2 : p ≠ 2) : twoTorsionCount p m f d = 0 := by
  rw [twoTorsionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rcases mem_twoTorsion_iff.mp hy with ⟨hyP, hy2⟩
  have hres : residueHom hm (2 : GaloisRing p m f) ≠ 0 := by
    intro h0
    have h2 : ((2 : ℕ) : GaloisField p f) = 0 := by simpa [map_ofNat] using h0
    rw [CharP.cast_eq_zero_iff (GaloisField p f) p 2] at h2
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
    · exact absurd hp.out Nat.not_prime_one
    · exact hp2 rfl
  obtain ⟨u, hu⟩ := (isUnit_iff_residueHom_ne_zero hm).mpr hres
  have hy0 : y = 0 := by
    calc y = (u⁻¹ : (GaloisRing p m f)ˣ) * ((u : GaloisRing p m f) * y) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [hu, hy2, mul_zero]
  exact zero_notMem_powerValues p m f d (hy0 ▸ hyP)

/-- When `p = 2` and `m = 1`, `twoTorsionCount 2 1 f d = numPowerValues 2 1 f d`. -/
theorem twoTorsionCount_two_one (f d : ℕ) :
    twoTorsionCount 2 1 f d = numPowerValues 2 1 f d := by
  classical
  rw [twoTorsionCount_eq_card_filter, numPowerValues_def]
  have h2 : (2 : GaloisRing 2 1 f) = 0 := by
    rw [show (2 : GaloisRing 2 1 f) = ((2 : ℕ) : GaloisRing 2 1 f) from rfl,
      CharP.cast_eq_zero_iff (GaloisRing 2 1 f) (2 ^ 1) 2]; simp
  simp [h2]

/-- When `p = 2`, `2 ≤ m`, `1 ≤ f`, `2 ≤ d`, and `¬ 2 ∣ d`, `twoTorsionCount 2 m f d` equals
`(2 ^ f - 1) / subgroupIndex 2 f d` if `d ∣ (m - 1)` and `0` otherwise. -/
theorem twoTorsionCount_two_of_two_le {m f d : ℕ} (hm : 2 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d)
    (hpd : ¬ 2 ∣ d) :
    twoTorsionCount 2 m f d =
      if d ∣ (m - 1) then (2 ^ f - 1) / subgroupIndex 2 f d else 0 := by
  have hm1 : 1 ≤ m := by omega
  have h2_ann : ∀ y : GaloisRing 2 m f,
      (2 : GaloisRing 2 m f) * y = 0 ↔ y ∈ pPowIdeal 2 m f (m - 1) := fun y ↦ by
    simpa [pow_one] using mem_annihilator_p_pow_iff 2 m f 1 y
  split_ifs with hdvd
  · let j₀ := maxLayerIndex m d
    have hj₀_mul : j₀ * d = m - 1 := Nat.div_mul_cancel hdvd
    have hset : (Set.toFinite {y : GaloisRing 2 m f | y ∈ powerValues 2 m f d ∧
        (2 : GaloisRing 2 m f) * y = 0}).toFinset = layerPowerValues 2 m f d j₀ := by
      ext y; rw [mem_twoTorsion_iff, h2_ann]
      refine ⟨fun ⟨hyP, hyI⟩ ↦ ?_, fun hyL ↦ ?_⟩
      · rw [powerValues_eq_biUnion_layerPowerValues hm1 hd, Finset.mem_disjiUnion] at hyP
        obtain ⟨j, hj_mem, hyj⟩ := hyP
        have hj : j ≤ j₀ := (Finset.mem_Icc.mp hj_mem).2
        have hlt : ¬ j < j₀ := fun hlt ↦ by
          have hle : j * d + 1 ≤ m - 1 := by nlinarith [Nat.mul_le_mul_right d hlt]
          exact notMem_succ_pPowIdeal_of_mem_layerPowerValues hm1 (by omega) hj hyj
            (pPowIdeal_antitone 2 m f hle hyI)
        have hjeq : j = j₀ := by omega
        rwa [← hjeq]
      · refine ⟨?_, ?_⟩
        · rw [powerValues_eq_biUnion_layerPowerValues hm1 hd, Finset.mem_disjiUnion]
          exact ⟨j₀, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, hyL⟩
        · have hyI := (mem_layerPowerValues_iff_coset hm1 hf (by omega) hpd le_rfl).mp hyL |>.1
          rwa [hj₀_mul] at hyI
    rw [twoTorsionCount_def, hset, card_layerPowerValues hm1 hf (by omega) hpd le_rfl, hj₀_mul]
    have hsub : m - (m - 1) - 1 = 0 := by omega
    rw [hsub, pow_zero, mul_one]
  · rw [twoTorsionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rcases mem_twoTorsion_iff.mp hy with ⟨hyP, hy2⟩
    have hyI : y ∈ pPowIdeal 2 m f (m - 1) := (h2_ann y).mp hy2
    rw [powerValues_eq_biUnion_layerPowerValues hm1 hd, Finset.mem_disjiUnion] at hyP
    obtain ⟨j, hj_mem, hyj⟩ := hyP
    have hj : j ≤ maxLayerIndex m d := (Finset.mem_Icc.mp hj_mem).2
    have hlt := mul_lt_length_of_le_maxLayerIndex hm1 (by omega) hj
    have hne : j * d ≠ m - 1 := fun heq ↦ hdvd ⟨j, by rw [← heq, mul_comm]⟩
    exact notMem_succ_pPowIdeal_of_mem_layerPowerValues hm1 (by omega) hj hyj
      (pPowIdeal_antitone 2 m f (by omega) hyI)

/-- Exact formula for the two-torsion count $T = |\{y \in P : 2y = 0\}|$. -/
theorem twoTorsionCount_eq {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) :
    twoTorsionCount p m f d =
      if p ≠ 2 then 0
      else if m = 1 then numPowerValues p m f d
      else if d ∣ (m - 1) then (p ^ f - 1) / subgroupIndex p f d
      else 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [ite_eq_right (not_not.mpr rfl)]
    by_cases hm1 : m = 1
    · subst hm1; simp [twoTorsionCount_two_one]
    · rw [ite_eq_right hm1]; exact twoTorsionCount_two_of_two_le (by omega) hf hd hpd
  · rw [ite_eq_left hp2]; exact twoTorsionCount_of_ne_two hm hp2

/-- Uniform $O_{m,d}(q^{-1})$ error bound for the $n = 2$ target-zero ratio
$N_P(2, 0) / (q^{-m}\binom{N}{2})$ relative to $g = \gcd(d, q - 1)$ whenever $-1 \in H$ and
$(p, m) \ne (2, 1)$. -/
theorem abs_pairZeroRatio_sub_subgroupIndex_le {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (hq : 8 * d ≤ p ^ f)
    (hneg : (-1 : GaloisField p f) ∈ Units.nthPowerFinset (GaloisField p f) d)
    (hpm : ¬ (p = 2 ∧ m = 1)) :
    |(subsetSumCount p m f d 2 0 : ℝ) /
        (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose 2 : ℝ)) -
        (subgroupIndex p f d : ℝ)| ≤
      (4 * (d : ℝ) + 16 * (d : ℝ) ^ 2) * (p ^ f : ℝ)⁻¹ := by
  let q : ℝ := (p ^ f : ℝ)
  let Q : ℝ := q ^ m
  let g : ℝ := (subgroupIndex p f d : ℝ)
  let N : ℝ := (numPowerValues p m f d : ℝ)
  let T : ℝ := (twoTorsionCount p m f d : ℝ)
  have hg_pos : 0 < g := Nat.cast_pos.mpr (subgroupIndex_pos (by omega))
  have hg_le : g ≤ (d : ℝ) := by dsimp only [g]; exact_mod_cast subgroupIndex_le (by omega)
  have hd_ge_2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq_ge : 8 * (d : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hq_pos : 0 < q := by linarith
  have hq_ge_one : 1 ≤ q := by linarith
  have hQ_ge_q : q ≤ Q := le_self_pow₀ hq_ge_one (by omega)
  have hQ_pos : 0 < Q := pow_pos hq_pos m
  have hQ_ge_8g : 8 * g ≤ Q := by linarith
  have hN_ge : Q / (2 * g) ≤ N := numPowerValues_ge hm hf hd hpd
  have hN_ge_4 : 4 ≤ N := by
    have h4 : 4 ≤ Q / (2 * g) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hN_pos : 0 < N := by linarith
  have hN1_ge_Q : Q / (4 * g) ≤ N - 1 := by
    have : Q / (4 * g) = (Q / (2 * g)) / 2 := by ring
    linarith
  have hN1_pos : 0 < N - 1 := by linarith
  have hcount : (subsetSumCount p m f d 2 0 : ℝ) = (N - T) / 2 := by
    have h2N : (2 * subsetSumCount p m f d 2 0 : ℝ) =
        ((numPowerValues p m f d - twoTorsionCount p m f d : ℕ) : ℝ) := by
      exact_mod_cast two_mul_subsetSumCount_two_zero hm hf hpd hneg
    rw [Nat.cast_sub (twoTorsionCount_le_numPowerValues p m f d)] at h2N
    change 2 * (subsetSumCount p m f d 2 0 : ℝ) = N - T at h2N; linarith
  have hchoose : ((numPowerValues p m f d).choose 2 : ℝ) = N * (N - 1) / 2 := by
    have h2c : 2 * (numPowerValues p m f d).choose 2 =
        numPowerValues p m f d * (numPowerValues p m f d - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have h2cR : 2 * ((numPowerValues p m f d).choose 2 : ℝ) =
        (numPowerValues p m f d : ℝ) * ((numPowerValues p m f d - 1 : ℕ) : ℝ) := by
      exact_mod_cast h2c
    rw [Nat.cast_sub (one_le_numPowerValues hm d)] at h2cR
    push_cast at h2cR; change 2 * ((numPowerValues p m f d).choose 2 : ℝ) = N * (N - 1) at h2cR
    linarith
  have hratio : (subsetSumCount p m f d 2 0 : ℝ) /
      (Q⁻¹ * ((numPowerValues p m f d).choose 2 : ℝ)) - g =
      (Q - g * N) / (N - 1) + g / (N - 1) - Q * T / (N * (N - 1)) := by
    rw [hcount, hchoose]; field_simp [hQ_pos.ne', hN_pos.ne', hN1_pos.ne']; ring
  have hQgN : |Q - g * N| ≤ Q * q⁻¹ := by
    have h := abs_numPowerValues_sub_le hm hf hd hpd
    change |N - Q / g| ≤ (Q / g) * q⁻¹ at h
    have hmul : g * |N - Q / g| ≤ g * ((Q / g) * q⁻¹) := mul_le_mul_of_nonneg_left h hg_pos.le
    rw [← abs_of_pos hg_pos, ← abs_mul, abs_of_pos hg_pos] at hmul
    have heq1 : g * (N - Q / g) = -(Q - g * N) := by field_simp [hg_pos.ne']; ring
    have heq2 : g * ((Q / g) * q⁻¹) = Q * q⁻¹ := by field_simp [hg_pos.ne']
    rwa [heq1, abs_neg, heq2] at hmul
  have hT_bound : T ≤ Q * q⁻¹ := by
    have hTeq := twoTorsionCount_eq hm hf hd hpd
    by_cases hp2 : p = 2
    · have hm2 : 2 ≤ m := by by_contra hlt; exact hpm ⟨hp2, by omega⟩
      have hT_le_div : twoTorsionCount p m f d ≤ (p ^ f - 1) / subgroupIndex p f d := by
        rw [hTeq, ite_eq_right (not_not.mpr hp2), ite_eq_right (by omega)]
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
      have hT_le_q : T ≤ q := by
        dsimp only [T, q]
        exact_mod_cast hT_le_div.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ 1))
      have hq_eq : q = q ^ 2 * q⁻¹ := by field_simp [hq_pos.ne']
      exact (hT_le_q.trans_eq hq_eq).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hq_ge_one hm2) (inv_nonneg.mpr hq_pos.le))
    · have hT0 : T = 0 := by simp [T, hTeq, hp2]
      rw [hT0]; positivity
  have hterm1 : |(Q - g * N) / (N - 1)| ≤ 4 * (d : ℝ) * q⁻¹ := by
    rw [abs_div, abs_of_pos hN1_pos]
    have h1 := div_le_div₀ (by positivity) hQgN (by positivity) hN1_ge_Q
    rw [show (Q * q⁻¹) / (Q / (4 * g)) = 4 * g * q⁻¹ by field_simp [hQ_pos.ne', hg_pos.ne']] at h1
    exact h1.trans (by gcongr)
  have hterm2 : |g / (N - 1)| ≤ 4 * (d : ℝ) ^ 2 * q⁻¹ := by
    rw [abs_of_nonneg (by positivity)]
    have hQinv : Q⁻¹ ≤ q⁻¹ := inv_anti₀ hq_pos hQ_ge_q
    have hg2 : g ^ 2 ≤ (d : ℝ) ^ 2 := by gcongr
    have h1 := div_le_div_of_nonneg_left hg_pos.le (by positivity) hN1_ge_Q
    rw [show g / (Q / (4 * g)) = 4 * g ^ 2 * Q⁻¹ by field_simp [hQ_pos.ne', hg_pos.ne']] at h1
    exact h1.trans (by gcongr)
  have hterm3 : |Q * T / (N * (N - 1))| ≤ 8 * (d : ℝ) ^ 2 * q⁻¹ := by
    rw [abs_of_nonneg (by positivity)]
    have hNN1 : Q ^ 2 / (8 * g ^ 2) ≤ N * (N - 1) := by
      rw [show Q ^ 2 / (8 * g ^ 2) = (Q / (2 * g)) * (Q / (4 * g)) by ring]
      exact mul_le_mul hN_ge hN1_ge_Q (by positivity) hN_pos.le
    have h1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hT_bound hQ_pos.le)
      (by positivity) hNN1
    rw [show Q * (Q * q⁻¹) / (Q ^ 2 / (8 * g ^ 2)) = 8 * g ^ 2 * q⁻¹ by
      field_simp [hQ_pos.ne', hg_pos.ne']] at h1
    exact h1.trans (by gcongr)
  rw [hratio]
  have hd2_nn : 0 ≤ (d : ℝ) ^ 2 * q⁻¹ := by positivity
  have htri : |(Q - g * N) / (N - 1) + g / (N - 1) - Q * T / (N * (N - 1))| ≤
      (|(Q - g * N) / (N - 1)| + |g / (N - 1)|) + |Q * T / (N * (N - 1))| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [htri, hterm1, hterm2, hterm3]

/-! ### 4. Index-one finite-field exact count and uniform expansion -/

/-- When `m = 1`, `1 ≤ f`, and `subgroupIndex p f d = 1`, the power-value set `powerValues p 1 f d`
consists of all nonzero elements of `GaloisRing p 1 f`. -/
theorem mem_powerValues_one_of_subgroupIndex_eq_one {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hg : subgroupIndex p f d = 1) {y : GaloisRing p 1 f} :
    y ∈ powerValues p 1 f d ↔ y ≠ 0 := by
  classical
  let e := galoisRingOneEquivField p f
  have hsub : Units.nthPowerFinset (GaloisField p f) d ⊆ Finset.univ.erase 0 := fun a ha ↦
    Finset.mem_erase.mpr
      ⟨fun h0 ↦ Units.zero_notMem_nthPowerFinset d (h0 ▸ ha), Finset.mem_univ a⟩
  have hcard : #(Finset.univ.erase (0 : GaloisField p f)) ≤
      #(Units.nthPowerFinset (GaloisField p f) d) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_galoisField p hf,
      card_nthPowerFinset_galoisField p hf d, hg, Nat.div_one]
  have hH : Units.nthPowerFinset (GaloisField p f) d = Finset.univ.erase 0 :=
    Finset.eq_of_subset_of_card_le hsub hcard
  rw [mem_powerValues_iff]
  refine ⟨fun h ↦ h.1, fun hy0 ↦ ⟨hy0, ?_⟩⟩
  have hey : e y ∈ Units.nthPowerFinset (GaloisField p f) d := by
    rw [hH, Finset.mem_erase]
    exact ⟨fun h0 ↦ hy0 ((map_eq_zero_iff e e.injective).mp h0), Finset.mem_univ _⟩
  obtain ⟨u, hu⟩ := Units.mem_nthPowerFinset_iff.mp hey
  exact ⟨e.symm (u : GaloisField p f), e.injective (by
    rw [map_pow, e.apply_symm_apply, ← Units.val_pow_eq_pow_val, hu])⟩

/-- When `m = 1`, `1 ≤ f`, and `subgroupIndex p f d = 1`, `powerValues p 1 f d` equals
`Finset.univ.erase 0`. -/
theorem powerValues_one_of_subgroupIndex_eq_one {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hg : subgroupIndex p f d = 1) [DecidableEq (GaloisRing p 1 f)] :
    powerValues p 1 f d = Finset.univ.erase 0 := by
  ext y; rw [mem_powerValues_one_of_subgroupIndex_eq_one hf hg, Finset.mem_erase,
    and_iff_left (Finset.mem_univ y)]

/-- When `m = 1`, `1 ≤ f`, and `subgroupIndex p f d = 1`, `numPowerValues p 1 f d = p ^ f - 1`. -/
theorem numPowerValues_one_of_subgroupIndex_eq_one {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hg : subgroupIndex p f d = 1) :
    numPowerValues p 1 f d = p ^ f - 1 := by
  classical
  rw [numPowerValues_def, powerValues_one_of_subgroupIndex_eq_one hf hg, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, card_galoisRing p 1 hf, pow_one]

/-- The signed binomial coefficient $a_n = (-1)^{n + \lfloor n / p \rfloor}
\binom{p^f / p - 1}{\lfloor n / p \rfloor}$ appearing in the index-one field count. -/
@[expose] def fieldExactTerm (p f n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + n / p) * (((p ^ f / p - 1).choose (n / p) : ℕ) : ℝ)

/-- Explicit unfolding of `fieldExactTerm p f n`. -/
theorem fieldExactTerm_def (p f n : ℕ) :
    fieldExactTerm p f n =
      (-1 : ℝ) ^ (n + n / p) * (((p ^ f / p - 1).choose (n / p) : ℕ) : ℝ) := by rfl

/-- Helper: for any nontrivial additive character `ψ` on `GaloisRing p 1 f` when `1 ≤ f` and
`subgroupIndex p f d = 1`, the degree-`n` coefficient of `charGenSeries p 1 f d ψ` equals
`fieldExactTerm p f n`. -/
private lemma coeff_charGenSeries_one_field_ne_one {p f d : ℕ} [hp : Fact p.Prime]
    (hf : 1 ≤ f) (hg : subgroupIndex p f d = 1)
    {ψ : AddChar (GaloisRing p 1 f) ℂ} (hψ : ψ ≠ 1) (n : ℕ) :
    PowerSeries.coeff n (charGenSeries p 1 f d ψ) = (fieldExactTerm p f n : ℂ) := by
  classical
  let R := GaloisRing p 1 f
  have hchar : CharP R p := by simpa only [pow_one] using instCharPGaloisRing p 1 f
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  have hp_ne : NeZero p := ⟨hp.out.ne_zero⟩
  let ζU : ℂˣ := (hζ.isUnit hp.out.ne_zero).unit
  have hζU : IsPrimitiveRoot ζU p := IsPrimitiveRoot.coe_units_iff.mp hζ
  have hpow : ∀ x : R, ψ x ^ p = 1 := fun x ↦ AddChar.pow_char_eq_one p ψ x
  let mkRoot : R → Subgroup.zpowers ζU := fun x ↦
    let hu := IsUnit.of_pow_eq_one (hpow x) hp.out.ne_zero
    have hu_val : (hu.unit : ℂ) = ψ x := IsUnit.unit_spec hu
    have hu_mem : hu.unit ∈ rootsOfUnity p ℂ :=
      (mem_rootsOfUnity' p hu.unit).mpr (by rw [hu_val, hpow x])
    ⟨hu.unit, hζU.zpowers_eq.symm ▸ hu_mem⟩
  let φ : R →+ ZMod p :=
    { toFun := fun x ↦ hζU.zmodEquivZPowers.symm (Additive.ofMul (mkRoot x))
      map_zero' := by
        have hz : mkRoot 0 = 1 := by ext; exact ψ.map_zero_eq_one
        rw [hz, ofMul_one, map_zero]
      map_add' := fun x y ↦ by
        have hmul : mkRoot (x + y) = mkRoot x * mkRoot y := by ext; exact ψ.map_add_eq_mul x y
        rw [hmul, ofMul_mul, map_add] }
  have hψ_eq : ∀ x : R, ψ x = ζ ^ (φ x).val := fun x ↦ by
    have hap : hζU.zmodEquivZPowers (φ x) = Additive.ofMul (mkRoot x) :=
      hζU.zmodEquivZPowers.apply_symm_apply _
    have hnat : hζU.zmodEquivZPowers (((φ x).val : ℕ) : ZMod p) =
        Additive.ofMul ⟨ζU ^ (φ x).val, (φ x).val, rfl⟩ :=
      hζU.zmodEquivZPowers_apply_natCast (φ x).val
    rw [ZMod.natCast_zmod_val] at hnat
    have heq := congrArg (fun z ↦ (((Additive.toMul z : Subgroup.zpowers ζU) : ℂˣ) : ℂ))
      (hap.symm.trans hnat)
    simpa [mkRoot, ζU] using heq
  have hφ_surj : Function.Surjective φ := by
    have hne_one : ∃ x₀ : R, φ x₀ ≠ 0 := by
      by_contra h0; push Not at h0; apply hψ; ext x
      rw [hψ_eq x, h0 x, ZMod.val_zero, pow_zero, one_apply]
    obtain ⟨x₀, hx₀⟩ := hne_one
    have hgt1 : 1 < Nat.card φ.range := by
      rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
      exact ⟨⟨0, φ.range.zero_mem⟩, ⟨φ x₀, ⟨x₀, rfl⟩⟩, fun h ↦ hx₀ (congrArg Subtype.val h).symm⟩
    have hdvd : Nat.card φ.range ∣ p := by
      simpa [Nat.card_zmod] using AddSubgroup.card_addSubgroup_dvd_card φ.range
    have hcard_range : Nat.card φ.range = p :=
      ((Nat.dvd_prime hp.out).mp hdvd).resolve_left (by omega)
    have htop : φ.range = ⊤ :=
      AddSubgroup.eq_top_of_card_eq φ.range (by rw [hcard_range, Nat.card_zmod])
    intro a; exact AddMonoidHom.mem_range.mp (htop ▸ AddSubgroup.mem_top a)
  have hfib_card : ∀ a : ZMod p, #(Finset.univ.filter fun x : R ↦ φ x = a) = p ^ f / p := by
    intro a
    obtain ⟨x₀, hx₀⟩ := hφ_surj a
    have hbij : #(Finset.univ.filter fun x : R ↦ φ x = a) = Nat.card φ.ker := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij (fun x hx ↦ ⟨x - x₀, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ sub_left_inj.mp (congrArg Subtype.val heq))
        (fun z _ ↦ ⟨x₀ + z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; simp⟩)
      · rw [AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, hx₀, sub_self]
      · rw [map_add, hx₀, AddMonoidHom.mem_ker.mp z.2, add_zero]
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
    have hq_eq : Nat.card (R ⧸ φ.ker) = p := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
        Nat.card_zmod]
    rw [Nat.card_eq_fintype_card, card_galoisRing p 1 hf, pow_one, hq_eq] at hlag
    rw [hbij, hlag, Nat.mul_div_cancel_left _ hp.out.pos]
  have hprod_univ : (∏ x : R, (1 + PowerSeries.C (ψ x) * PowerSeries.X)) =
      (1 - (-PowerSeries.X : PowerSeries ℂ) ^ p) ^ (p ^ f / p) := by
    calc
      (∏ x : R, (1 + PowerSeries.C (ψ x) * PowerSeries.X))
        = ∏ a : ZMod p, ∏ x ∈ Finset.univ.filter (fun x : R ↦ φ x = a),
            (1 + PowerSeries.C (ψ x) * PowerSeries.X) := by
          rw [← Finset.prod_fiberwise Finset.univ φ
            (fun x ↦ (1 + PowerSeries.C (ψ x) * PowerSeries.X))]
      _ = ∏ a : ZMod p, (1 + PowerSeries.C (ζ ^ a.val) * PowerSeries.X) ^ (p ^ f / p) := by
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          have hcongr : (∏ x ∈ Finset.univ.filter (fun x : R ↦ φ x = a),
              (1 + PowerSeries.C (ψ x) * PowerSeries.X)) =
              ∏ _ ∈ Finset.univ.filter (fun x : R ↦ φ x = a),
                (1 + PowerSeries.C (ζ ^ a.val) * PowerSeries.X) :=
            Finset.prod_congr rfl fun x hx ↦ by rw [hψ_eq x, (Finset.mem_filter.mp hx).2]
          rw [hcongr, Finset.prod_const, hfib_card a]
      _ = (∏ a : ZMod p, (1 + PowerSeries.C (ζ ^ a.val) * PowerSeries.X)) ^ (p ^ f / p) :=
          Finset.prod_pow _ _ _
      _ = (∏ k ∈ Finset.range p, (1 + PowerSeries.C (ζ ^ k) * PowerSeries.X)) ^ (p ^ f / p) := by
          congr 1
          refine Finset.prod_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
            (fun a b _ _ heq ↦ ZMod.val_injective p heq)
            (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _,
              ZMod.val_cast_of_lt (Finset.mem_range.mp hk)⟩) (fun _ _ ↦ rfl)
      _ = (1 - (-PowerSeries.X : PowerSeries ℂ) ^ p) ^ (p ^ f / p) := by
          rw [prod_one_add_pow_rootOfUnity hp.out.pos hζ]
  have hmul : (1 + PowerSeries.X) * charGenSeries p 1 f d ψ =
      (1 - (-PowerSeries.X : PowerSeries ℂ) ^ p) ^ (p ^ f / p) := by
    rw [charGenSeries_def, prodOneAddSeries_def, powerValues_one_of_subgroupIndex_eq_one hf hg]
    have h0 : (1 + PowerSeries.C (ψ 0) * PowerSeries.X) = 1 + PowerSeries.X := by
      rw [ψ.map_zero_eq_one, map_one, one_mul]
    rw [← h0, Finset.mul_prod_erase Finset.univ
      (fun x ↦ 1 + PowerSeries.C (ψ x) * PowerSeries.X) (Finset.mem_univ 0), hprod_univ]
  have hm_pos : 1 ≤ p ^ f / p := Nat.div_pos (Nat.le_self_pow (by omega) p) hp.out.pos
  rw [coeff_of_one_add_X_mul_eq hp.out.pos hm_pos hmul n, fieldExactTerm_def]
  push_cast; rfl

/-- Exact subset-sum count $N_P(n, b)$ in the index-one finite-field case ($m = 1$, $g = 1$)
for all $n : \mathbb{N}$. -/
theorem subsetSumCount_field_index_one {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hg : subgroupIndex p f d = 1) (n : ℕ)
    (b : GaloisRing p 1 f) :
    (subsetSumCount p 1 f d n b : ℝ) =
      ((p ^ f : ℝ)⁻¹) *
        ((((p ^ f - 1).choose n : ℕ) : ℝ) +
          (@ite ℝ (b = 0) (Classical.propDecidable (b = 0)) (p ^ f : ℝ) 0 - 1) *
            fieldExactTerm p f n) := by
  classical
  apply Complex.ofReal_injective; push_cast
  rw [subsetSumCount_eq_fourier hf d n b, pow_one]; congr 1
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun ψ : AddChar (GaloisRing p 1 f) ℂ ↦
      ψ (-b) * PowerSeries.coeff n (charGenSeries p 1 f d ψ))
    (Finset.mem_univ (1 : AddChar (GaloisRing p 1 f) ℂ))
  rw [← hsplit, one_apply, one_mul, coeff_charGenSeries_one,
    numPowerValues_one_of_subgroupIndex_eq_one hf hg]
  congr 1
  have hcongr :
      (∑ ψ ∈ (Finset.univ : Finset (AddChar (GaloisRing p 1 f) ℂ)).erase 1,
        ψ (-b) * PowerSeries.coeff n (charGenSeries p 1 f d ψ)) =
      ∑ ψ ∈ (Finset.univ : Finset (AddChar (GaloisRing p 1 f) ℂ)).erase 1,
        ψ (-b) * (fieldExactTerm p f n : ℂ) :=
    Finset.sum_congr rfl fun ψ hψ ↦ by
      rw [coeff_charGenSeries_one_field_ne_one hf hg (Finset.mem_erase.mp hψ).1 n]
  rw [hcongr, ← Finset.sum_mul]; congr 1
  have hortho :
      (∑ ψ ∈ (Finset.univ : Finset (AddChar (GaloisRing p 1 f) ℂ)).erase 1, ψ (-b)) =
        (if b = 0 then (p ^ f : ℂ) else 0) - 1 := by
    have hfull := Finset.add_sum_erase Finset.univ
      (fun ψ : AddChar (GaloisRing p 1 f) ℂ ↦ ψ (-b))
      (Finset.mem_univ (1 : AddChar (GaloisRing p 1 f) ℂ))
    rw [one_apply, AddChar.sum_apply_eq_ite (-b)] at hfull
    simp only [neg_eq_zero] at hfull
    have hcard : (Fintype.card (GaloisRing p 1 f) : ℂ) = p ^ f := by
      have h := card_galoisRing p 1 hf; rw [pow_one] at h; exact_mod_cast h
    rw [hcard] at hfull; exact eq_sub_of_add_eq' hfull
  rw [hortho]; split_ifs <;> simp

/-- Helper: pointwise relative error in the index-one field case. -/
private lemma abs_sub_one_field_index_one {p f d n : ℕ} [hp : Fact p.Prime]
    (hf : 1 ≤ f) (hg : subgroupIndex p f d = 1)
    (hn2 : n ≤ p ^ f - 1) (b : GaloisRing p 1 f) :
    |(subsetSumCount p 1 f d n b : ℝ) /
        (((p ^ f : ℝ) ^ 1)⁻¹ * ((numPowerValues p 1 f d).choose n : ℝ)) - 1| =
      |@ite ℝ (b = 0) (Classical.propDecidable (b = 0)) (p ^ f : ℝ) 0 - 1| *
        (((p ^ f / p - 1).choose (n / p) : ℕ) : ℝ) / (((p ^ f - 1).choose n : ℕ) : ℝ) := by
  have hq_ge : 2 ≤ p ^ f := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by exact_mod_cast (by omega : 0 < p ^ f)
  have hch_pos : (0 : ℝ) < (((p ^ f - 1).choose n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hn2)
  have hbinom_nn : 0 ≤ (((p ^ f / p - 1).choose (n / p) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [subsetSumCount_field_index_one hf hg n b, pow_one,
    numPowerValues_one_of_subgroupIndex_eq_one hf hg]
  have hdiv : ((p ^ f : ℝ)⁻¹ * ((((p ^ f - 1).choose n : ℕ) : ℝ) +
      (@ite ℝ (b = 0) (Classical.propDecidable (b = 0)) (p ^ f : ℝ) 0 - 1) *
        fieldExactTerm p f n)) /
      ((p ^ f : ℝ)⁻¹ * (((p ^ f - 1).choose n : ℕ) : ℝ)) - 1 =
      (@ite ℝ (b = 0) (Classical.propDecidable (b = 0)) (p ^ f : ℝ) 0 - 1) *
        fieldExactTerm p f n / (((p ^ f - 1).choose n : ℕ) : ℝ) := by
    field_simp [hq_pos.ne', hch_pos.ne']; ring
  rw [hdiv, abs_div, abs_mul, abs_of_pos hch_pos, fieldExactTerm_def, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hbinom_nn, mul_div_assoc]

/-- Exact uniform relative error $\rho_n(q)$ in the index-one finite-field case
($m = 1$, $g = 1$) for $n \le q - 1$. -/
theorem uniformRelError_field_index_one {p f d n : ℕ} [hp : Fact p.Prime]
    (hf : 1 ≤ f) (hg : subgroupIndex p f d = 1) (hn2 : n ≤ p ^ f - 1) :
    uniformRelError p 1 f d n =
      ((p ^ f - 1 : ℝ) * (((p ^ f / p - 1).choose (n / p) : ℕ) : ℝ)) /
        (((p ^ f - 1).choose n : ℕ) : ℝ) := by
  classical
  have hq_ge : 2 ≤ p ^ f := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hq_ge1 : (1 : ℝ) ≤ (p ^ f : ℝ) := by exact_mod_cast (by omega : 1 ≤ p ^ f)
  have hch_pos : (0 : ℝ) < (((p ^ f - 1).choose n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hn2)
  have h0_eq :
      |(subsetSumCount p 1 f d n 0 : ℝ) /
          (((p ^ f : ℝ) ^ 1)⁻¹ * ((numPowerValues p 1 f d).choose n : ℝ)) - 1| =
        ((p ^ f - 1 : ℝ) * (((p ^ f / p - 1).choose (n / p) : ℕ) : ℝ)) /
          (((p ^ f - 1).choose n : ℕ) : ℝ) := by
    rw [abs_sub_one_field_index_one hf hg hn2 0, ite_eq_left rfl,
      abs_of_nonneg (by linarith), mul_div_assoc]
  have hle : uniformRelError p 1 f d n ≤
      ((p ^ f - 1 : ℝ) * (((p ^ f / p - 1).choose (n / p) : ℕ) : ℝ)) /
        (((p ^ f - 1).choose n : ℕ) : ℝ) := by
    rw [uniformRelError_le_iff]; intro b; rw [abs_sub_one_field_index_one hf hg hn2 b]
    have habs : |@ite ℝ (b = 0) (Classical.propDecidable (b = 0)) (p ^ f : ℝ) 0 - 1| ≤
        (p ^ f - 1 : ℝ) := by
      split_ifs
      · rw [abs_of_nonneg (by linarith)]
      · have hq2R : (2 : ℝ) ≤ (p ^ f : ℝ) := by exact_mod_cast hq_ge
        norm_num; linarith
    simp only [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right habs (div_nonneg (Nat.cast_nonneg _) hch_pos.le)
  exact le_antisymm hle (h0_eq ▸ le_uniformRelError p 1 f d n 0)

/-- In the index-one finite-field case ($m = 1$, $g = 1$) for $n \le q - 1$,
`uniformRelError p 1 f d n` is attained at target `b = 0`. -/
theorem uniformRelError_field_index_one_attained_zero {p f d n : ℕ} [hp : Fact p.Prime]
    (hf : 1 ≤ f) (hg : subgroupIndex p f d = 1) (hn2 : n ≤ p ^ f - 1) :
    uniformRelError p 1 f d n =
      |(subsetSumCount p 1 f d n 0 : ℝ) /
        (((p ^ f : ℝ) ^ 1)⁻¹ * ((numPowerValues p 1 f d).choose n : ℝ)) - 1| := by
  classical
  have hq_ge : 2 ≤ p ^ f := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hq_ge1 : (1 : ℝ) ≤ (p ^ f : ℝ) := by exact_mod_cast (by omega : 1 ≤ p ^ f)
  rw [uniformRelError_field_index_one hf hg hn2, abs_sub_one_field_index_one hf hg hn2 0,
    ite_eq_left rfl, abs_of_nonneg (by linarith), mul_div_assoc]

/-- Helper: Weierstrass product bounds `1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) ≤ 1` for
`0 ≤ a i ≤ 1`. -/
private lemma weierstrass_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) ∧ ∏ i ∈ s, (1 - a i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hx_b := ha x (Finset.mem_insert_self x s)
    have hs_b : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rcases ih hs_b with ⟨ih_lo, ih_hi⟩
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hS_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦ (hs_b i hi).1
    have hP_nn : 0 ≤ ∏ i ∈ s, (1 - a i) := Finset.prod_nonneg fun i hi ↦ by linarith [(hs_b i hi).2]
    refine ⟨?_, ?_⟩
    · calc
        1 - (a x + ∑ i ∈ s, a i) ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by nlinarith [hx_b.1]
        _ ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
          mul_le_mul_of_nonneg_left ih_lo (by linarith [hx_b.2])
    · exact (mul_le_mul (by linarith [hx_b.1]) ih_hi hP_nn zero_le_one).trans_eq (one_mul 1)

/-- Uniform fixed-size asymptotic expansion of `uniformRelError p 1 f d n` in the index-one
finite-field case ($m = 1$, $g = 1$) for every fixed $n : \mathbb{N}$ across all residue
characteristics $p$. -/
theorem abs_uniformRelError_field_index_one_ratio_sub_one_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f d : ℕ),
      1 ≤ f → subgroupIndex p f d = 1 → Q₀ ≤ p ^ f →
        let L := n / p
        |uniformRelError p 1 f d n /
            (((n.factorial : ℝ) / (((p : ℝ) ^ L) * (L.factorial : ℝ))) *
              ((p ^ f : ℝ) ^ (1 + L)) / ((p ^ f : ℝ) ^ n)) - 1| ≤
          C * (p ^ f : ℝ)⁻¹ := by
  refine ⟨2 * (n : ℝ) ^ 2 + 2, by positivity, 2 * n ^ 2 + 2, ?_⟩
  intro p hp f d hf hg hq
  dsimp only; set L := n / p
  have hn_le_qsub1 : n ≤ p ^ f - 1 := by
    have hn_le_n2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n; omega
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by exact_mod_cast (by omega : 0 < p ^ f)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hnfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hLfac_pos : (0 : ℝ) < (L.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos L)
  have hLp_le_n : L * p ≤ n := by rw [mul_comm]; exact Nat.mul_div_le n p
  have hL_le_n : L ≤ n := Nat.div_le_self n p
  have hL_le_qsub : L ≤ p ^ f / p - 1 := by
    have hmul_lt : L * p < (p ^ f / p) * p := by
      rw [Nat.div_mul_cancel (dvd_pow_self p (by omega))]; omega
    have hL_lt : L < p ^ f / p := (Nat.mul_lt_mul_right hp.out.pos).mp hmul_lt; omega
  have hchoose_num : (((p ^ f / p - 1).choose L : ℕ) : ℝ) =
      (((p ^ f : ℝ) / (p : ℝ)) ^ L / (L.factorial : ℝ)) *
        ∏ j ∈ Finset.range L, (1 - ((j + 1 : ℝ) * (p : ℝ)) / (p ^ f : ℝ)) := by
    have hdescR : (((p ^ f / p - 1).choose L : ℕ) : ℝ) * (L.factorial : ℝ) =
        ∏ j ∈ Finset.range L, ((p ^ f / p - 1 - j : ℕ) : ℝ) := by
      exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range] : (p ^ f / p - 1).choose L * L.factorial = _)
    have hcast_div : ((p ^ f / p : ℕ) : ℝ) = (p ^ f : ℝ) / (p : ℝ) := by
      rw [Nat.cast_div (dvd_pow_self p (by omega)) hp_pos.ne', Nat.cast_pow]
    have hprod_eq : (∏ j ∈ Finset.range L, ((p ^ f / p - 1 - j : ℕ) : ℝ)) =
        ((p ^ f : ℝ) / (p : ℝ)) ^ L *
          ∏ j ∈ Finset.range L, (1 - ((j + 1 : ℝ) * (p : ℝ)) / (p ^ f : ℝ)) := by
      have hrhs : ((p ^ f : ℝ) / (p : ℝ)) ^ L =
          ∏ _ ∈ Finset.range L, ((p ^ f : ℝ) / (p : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hrhs, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < L := Finset.mem_range.mp hj
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hcast_div]
      field_simp [hq_pos.ne', hp_pos.ne']; push_cast; ring
    rw [div_mul_eq_mul_div, eq_div_iff hLfac_pos.ne', hdescR, hprod_eq]
  have hchoose_den : (((p ^ f - 1).choose n : ℕ) : ℝ) =
      ((p ^ f : ℝ) ^ n / (n.factorial : ℝ)) *
        ∏ i ∈ Finset.range n, (1 - ((i + 1 : ℝ) / (p ^ f : ℝ))) := by
    have hdescR : (((p ^ f - 1).choose n : ℕ) : ℝ) * (n.factorial : ℝ) =
        ∏ i ∈ Finset.range n, ((p ^ f - 1 - i : ℕ) : ℝ) := by
      exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range] : (p ^ f - 1).choose n * n.factorial = _)
    have hprod_eq : (∏ i ∈ Finset.range n, ((p ^ f - 1 - i : ℕ) : ℝ)) =
        (p ^ f : ℝ) ^ n * ∏ i ∈ Finset.range n, (1 - ((i + 1 : ℝ) / (p ^ f : ℝ))) := by
      have hrhs : (p ^ f : ℝ) ^ n = ∏ _ ∈ Finset.range n, (p ^ f : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hrhs, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      field_simp [hq_pos.ne']; push_cast; ring
    rw [div_mul_eq_mul_div, eq_div_iff hnfac_pos.ne', hdescR, hprod_eq]
  let a : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ) * (p : ℝ)) / (p ^ f : ℝ)
  let b : ℕ → ℝ := fun i ↦ (i + 1 : ℝ) / (p ^ f : ℝ)
  have ha_bounds : ∀ j ∈ Finset.range L, 0 ≤ a j ∧ a j ≤ 1 := fun j hj ↦
    ⟨by positivity, (div_le_one hq_pos).mpr <| by
      exact_mod_cast ((Nat.mul_le_mul_right p (Finset.mem_range.mp hj)).trans hLp_le_n).trans
        (hn_le_qsub1.trans (Nat.sub_le _ _))⟩
  have hb_bounds : ∀ i ∈ Finset.range n, 0 ≤ b i ∧ b i ≤ 1 := fun i hi ↦ by
    have hi_lt : i < n := Finset.mem_range.mp hi
    exact ⟨by positivity, (div_le_one hq_pos).mpr (by exact_mod_cast (by omega : i + 1 ≤ p ^ f))⟩
  have hPa := weierstrass_prod_one_sub (Finset.range L) a ha_bounds
  have hPb := weierstrass_prod_one_sub (Finset.range n) b hb_bounds
  have hsum_a : ∑ j ∈ Finset.range L, a j ≤ (n : ℝ) ^ 2 * (p ^ f : ℝ)⁻¹ := by
    have h1 : ∑ j ∈ Finset.range L, a j ≤ ∑ _ ∈ Finset.range L, (n : ℝ) * (p ^ f : ℝ)⁻¹ :=
      Finset.sum_le_sum fun j hj ↦ by
        have hjp : ((j + 1 : ℝ) * (p : ℝ)) ≤ (n : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_right p (Finset.mem_range.mp hj) |>.trans hLp_le_n)
        dsimp only [a]; rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hjp (inv_nonneg.mpr hq_pos.le)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hLR : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hL_le_n
    exact h1.trans (by nlinarith [show 0 ≤ (n : ℝ) * (p ^ f : ℝ)⁻¹ by positivity])
  have hsum_b : ∑ i ∈ Finset.range n, b i ≤ (n : ℝ) ^ 2 * (p ^ f : ℝ)⁻¹ := by
    have h1 : ∑ i ∈ Finset.range n, b i ≤ ∑ _ ∈ Finset.range n, (n : ℝ) * (p ^ f : ℝ)⁻¹ :=
      Finset.sum_le_sum fun i hi ↦ by
        have hiR : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
        dsimp only [b]; rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hiR (inv_nonneg.mpr hq_pos.le)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith [show (n : ℝ) * ((n : ℝ) * (p ^ f : ℝ)⁻¹) = (n : ℝ) ^ 2 * (p ^ f : ℝ)⁻¹ by ring]
  let Pnum : ℝ := (1 - (p ^ f : ℝ)⁻¹) * ∏ j ∈ Finset.range L, (1 - a j)
  let Pden : ℝ := ∏ i ∈ Finset.range n, (1 - b i)
  have hPden_lo : 1 - (n : ℝ) ^ 2 * (p ^ f : ℝ)⁻¹ ≤ Pden := by linarith [hPb.1, hsum_b]
  have hPden_half : (2 : ℝ)⁻¹ ≤ Pden := by
    have hq_2n2 : (2 * (n : ℝ) ^ 2 + 2 : ℝ) ≤ (p ^ f : ℝ) := by exact_mod_cast hq
    have hn2_div : (n : ℝ) ^ 2 * (p ^ f : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      (mul_inv_le_iff₀ hq_pos).mpr (by linarith)
    linarith
  have hPden_pos : 0 < Pden := by linarith
  have hPnum_lo : 1 - ((n : ℝ) ^ 2 + 1) * (p ^ f : ℝ)⁻¹ ≤ Pnum := by
    have h1q : 0 ≤ 1 - (p ^ f : ℝ)⁻¹ := by
      linarith [inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p ^ f) : (1 : ℝ) ≤ p ^ f)]
    have hprod_lo : 1 - (n : ℝ) ^ 2 * (p ^ f : ℝ)⁻¹ ≤ ∏ j ∈ Finset.range L, (1 - a j) := by
      linarith [hPa.1, hsum_a]
    have hquad : 1 - ((n : ℝ) ^ 2 + 1) * (p ^ f : ℝ)⁻¹ ≤
        (1 - (p ^ f : ℝ)⁻¹) * (1 - (n : ℝ) ^ 2 * (p ^ f : ℝ)⁻¹) := by
      nlinarith [show 0 ≤ (p ^ f : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (p ^ f : ℝ)⁻¹) by positivity]
    exact hquad.trans (mul_le_mul_of_nonneg_left hprod_lo h1q)
  have hPnum_hi : Pnum ≤ 1 := by
    have hq1 : 1 - (p ^ f : ℝ)⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr hq_pos.le]
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range L, (1 - a j) :=
      Finset.prod_nonneg fun j hj ↦ by linarith [(ha_bounds j hj).2]
    exact (mul_le_mul hq1 hPa.2 hprod_nn zero_le_one).trans_eq (one_mul 1)
  have hqsub1 : (p ^ f : ℝ) - 1 = (p ^ f : ℝ) * (1 - (p ^ f : ℝ)⁻¹) := by field_simp [hq_pos.ne']
  have hratio_eq : uniformRelError p 1 f d n /
      (((n.factorial : ℝ) / (((p : ℝ) ^ L) * (L.factorial : ℝ))) *
        ((p ^ f : ℝ) ^ (1 + L)) / ((p ^ f : ℝ) ^ n)) = Pnum / Pden := by
    rw [uniformRelError_field_index_one hf hg hn_le_qsub1, hchoose_num, hchoose_den, hqsub1]
    dsimp only [Pnum, Pden, a, b]; rw [div_pow, pow_add, pow_one]
    field_simp [hq_pos.ne', hp_pos.ne', hnfac_pos.ne', hLfac_pos.ne', hPden_pos.ne']
    exact congrArg (fun u ↦ ((p ^ f : ℝ) - 1) * u /
      ∏ x ∈ Finset.range n, ((p ^ f : ℝ) - (x + 1 : ℝ)) / (p ^ f : ℝ))
      (Finset.prod_congr rfl fun x _ ↦ by ring)
  rw [hratio_eq, div_sub_one hPden_pos.ne', abs_div, abs_of_pos hPden_pos]
  have hdiff : |Pnum - Pden| ≤ ((n : ℝ) ^ 2 + 1) * (p ^ f : ℝ)⁻¹ := by
    rw [abs_le]
    have hq_inv_nn : 0 ≤ (p ^ f : ℝ)⁻¹ := by positivity
    have hnsq_le : (n : ℝ) ^ 2 * (p ^ f : ℝ)⁻¹ ≤ ((n : ℝ) ^ 2 + 1) * (p ^ f : ℝ)⁻¹ := by nlinarith
    have hPden_hi : Pden ≤ 1 := hPb.2
    constructor <;> linarith
  have hdiv_le := div_le_div₀ (by positivity) hdiff (by norm_num) hPden_half
  exact hdiv_le.trans_eq (by ring)

end Papers.arxiv_2610_28837
