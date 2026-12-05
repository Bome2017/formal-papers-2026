module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2605_19552.BlackHolesAndIndex
public import Papers.arxiv_2605_19552.Defs
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Geometric
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Pandharipande–Thomas Plethystic Correspondence, Before-Plateau Phase, and PT/MSW Relation

Formalizes Section 4 (§4 intro, §4.1, and §4.2; `DTgrowthpap_v3.tex`) of
`arXiv:2605.19552v3` (*Large Order Enumerative Geometry, Black Holes and Black Rings*):

1. **GV/PT Plethystic Correspondence and Erratum 3 (`\eqref{PTGV}`–`\eqref{ZPTOm5}`)**:
   - Laurent Adams operators `laurentAdams` (`q ↦ q^k`) and sign involution `laurentNegQ`
     (`q ↦ -q`) on `LaurentSeries R`.
   - `ptPartitionSeries`, `ptHaloSeries`, `ptCoreSeries`, halo-core factorization
     `ptPartitionSeries_eq_halo_mul_core` (`\eqref{2594}`–`\eqref{PTGV}`), single-monomial
     product identity `plethysticExpWith_monomial_mul_one_sub`, and `ptInvariant`.
   - Exact Castelnuovo lower bound `ptInvariant_eq_zero_of_lt_min` (`\eqref{mCast}`).
   - Repaired Taub-NUT 5D BPS gas plethystic identity `ptPartitionSeries_eq_taubNUT` (`|m| ≤
     g_max(d) + 1`) and **Erratum 3** counterexample `erratum_ptTaubNUTUnrepaired_X5_counterexample`
     for the literal `|m| ≤ |m_min(d)|` cutoff in `\eqref{ZPTOm5}` (`DTgrowthpap_v1.tex:2638`).
2. **§4.1 Before the Plateau (`\eqref{genleft}`–`\eqref{relOmPT}`)**:
   - Core degree-`d` generating series `ptCoreDegreeSeries` (`\eqref{genleft}`), coefficient
     equality with `ptShellSum 1` (`\eqref{PTbefore}`), exact Castelnuovo-vicinity linearity
     `ptInvariant_eq_ptShellSum_of_below_splittings` + `X₅` witness, `omega5D` shell identity
     (`\eqref{OmS}`), and exact degree-`4` shell-shift polynomial relation + asymptotic ratio `1`
     (`\eqref{relSS}`–`\eqref{relOmPT}`).
3. **§4.2 PT/MSW Relation (`\eqref{PT0}`–`\eqref{PT1}`)**:
   - Integer divisor Euler characteristic `HypergeometricCYModel.divisorEulerInt`, Dirac pairing
     `ptMSWEuler`, shifted D0-charge `ptMSWQHat0` matching `blackRingQHat0`, recursive sum
     `ptMSWRecursiveSum` (`\eqref{PT0}`), and singleton `(0, 0)` reduction to `ptMSW1`
     (`\eqref{PT1}`).

Plateau (§4.3), after-plateau (§4.4), and Donaldson–Thomas (§5) regimes continue in
`Papers.«arxiv-2605.19552».PTPlateauAndDT`.

## Source correspondence

- `DTgrowthpap_v3.tex` (`arXiv:2605.19552v3`), §4–§4.2: `\eqref{PTGV}`–`\eqref{PT1}`.

## Formalization notes

- `\eqref{ZPTOm5}` (`DTgrowthpap_v3.tex`, §4): the inner sum in the Taub-NUT 5D BPS gas plethystic
  representation must run over `|m| ≤ g_max(d) + 1 = |m_min(d)| + 2`, not `|m| ≤ |m_min(d)|`
  (disproved on `X₅` at `d = 1, m = 1` in `erratum_ptTaubNUTUnrepaired_X5_counterexample`).
-/

public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter
open scoped LaurentPolynomial LaurentSeries PowerSeries Topology

/-! ### 1. Laurent Adams Operators and Sign Involution (`q ↦ q^k`, `q ↦ -q`) -/

section LaurentPlethysticInfra

/-- Additive endomorphism `n ↦ k * n` on `ℤ` underlying `laurentAdams`. -/
@[expose] def mulIntHom (k : ℕ) : ℤ →+ ℤ where
  toFun n := (k : ℤ) * n
  map_zero' := mul_zero _
  map_add' := mul_add _

/-- Injectivity of `mulIntHom k` for `k > 0`. -/
theorem mulIntHom_injective {k : ℕ} (hk : 0 < k) : Function.Injective (mulIntHom k) :=
  mul_right_injective₀ (Nat.cast_ne_zero.mpr hk.ne')

/-- Order-embedding property of `mulIntHom k` for `k > 0`. -/
theorem mulIntHom_le_iff {k : ℕ} (hk : 0 < k) (a b : ℤ) :
    mulIntHom k a ≤ mulIntHom k b ↔ a ≤ b :=
  mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hk)

/-- Ring endomorphism `q ↦ q^k` (`k > 0`) on `LaurentSeries R`. -/
@[expose] noncomputable def laurentAdamsRingHom (R : Type*) [CommRing R] (k : ℕ) (hk : 0 < k) :
    LaurentSeries R →+* LaurentSeries R :=
  HahnSeries.embDomainRingHom (mulIntHom k) (mulIntHom_injective hk) (mulIntHom_le_iff hk)

/-- Multiplicative Adams family `ψ_k : LaurentSeries R →+ LaurentSeries R` (`q ↦ q^k` for `k ≥ 1`,
`0` at `k = 0`) used in `PowerSeries.plethysticExpWith`. -/
@[expose] noncomputable def laurentAdams (R : Type*) [CommRing R] (k : ℕ) :
    LaurentSeries R →+ LaurentSeries R :=
  if hk : 0 < k then (laurentAdamsRingHom R k hk).toAddMonoidHom else 0

/-- Evaluation of `laurentAdams R k` for `k > 0` via `laurentAdamsRingHom`. -/
theorem laurentAdams_apply_of_pos {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k)
    (x : LaurentSeries R) :
    laurentAdams R k x = laurentAdamsRingHom R k hk x := by
  simp [laurentAdams, hk]

/-- Coefficient formula for `laurentAdams R k` (`k > 0`). -/
theorem coeff_laurentAdams {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k)
    (f : LaurentSeries R) (m : ℤ) :
    (laurentAdams R k f).coeff m = if (k : ℤ) ∣ m then f.coeff (m / (k : ℤ)) else 0 := by
  dsimp only [laurentAdams, laurentAdamsRingHom]
  rw [dite_eq_left hk]
  change (HahnSeries.embDomain ⟨⟨mulIntHom k, mulIntHom_injective hk⟩,
    mulIntHom_le_iff hk _ _⟩ f).coeff m = _
  by_cases hdvd : (k : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hdvd
    have hk0 : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left q hk0]
    exact HahnSeries.embDomain_mk_coeff (mulIntHom_injective hk) (mulIntHom_le_iff hk)
  · rw [ite_eq_right hdvd]
    exact HahnSeries.embDomain_of_notMem_range fun ⟨q, hq⟩ ↦ hdvd ⟨q, hq.symm⟩

/-- `laurentAdams R 1` is the identity map. -/
@[simp] theorem laurentAdams_one (R : Type*) [CommRing R] :
    laurentAdams R 1 = AddMonoidHom.id (LaurentSeries R) := by
  ext f m
  rw [coeff_laurentAdams zero_lt_one]
  simp

/-- Multiplicativity `ψ_j ∘ ψ_k = ψ_{j * k}` of `laurentAdams` for `j, k ≥ 1`. -/
theorem laurentAdams_comp (R : Type*) [CommRing R] {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (laurentAdams R j).comp (laurentAdams R k) = laurentAdams R (j * k) := by
  have hj0 : 0 < j := hj
  have hk0 : 0 < k := hk
  have hjk0 : 0 < j * k := mul_pos hj0 hk0
  ext f m
  simp only [AddMonoidHom.comp_apply]
  rw [coeff_laurentAdams hj0, coeff_laurentAdams hjk0]
  by_cases hjm : (j : ℤ) ∣ m
  · obtain ⟨a, rfl⟩ := hjm
    have hj_ne : (j : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hj0.ne'
    rw [ite_eq_left (dvd_mul_right (j : ℤ) a), Int.mul_ediv_cancel_left a hj_ne,
      coeff_laurentAdams hk0]
    by_cases hka : (k : ℤ) ∣ a
    · obtain ⟨b, rfl⟩ := hka
      have hk_ne : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
      have hjk_ne : ((j * k : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hjk0.ne'
      have hmul_eq : (j : ℤ) * ((k : ℤ) * b) = ((j * k : ℕ) : ℤ) * b := by push_cast; ring
      rw [ite_eq_left (dvd_mul_right (k : ℤ) b), hmul_eq,
        ite_eq_left (dvd_mul_right ((j * k : ℕ) : ℤ) b),
        Int.mul_ediv_cancel_left b hk_ne, Int.mul_ediv_cancel_left b hjk_ne]
    · have hnot : ¬ ((j * k : ℕ) : ℤ) ∣ (j : ℤ) * a := by
        rintro ⟨b, hb⟩
        have hmul_eq : ((j * k : ℕ) : ℤ) * b = (j : ℤ) * ((k : ℤ) * b) := by push_cast; ring
        exact hka ⟨b, mul_left_cancel₀ hj_ne (hb.trans hmul_eq)⟩
      rw [ite_eq_right hka, ite_eq_right hnot]
  · have hnot : ¬ ((j * k : ℕ) : ℤ) ∣ m := fun ⟨b, hb⟩ ↦
      hjm ⟨(k : ℤ) * b, by rw [hb]; push_cast; ring⟩
    rw [ite_eq_right hjm, ite_eq_right hnot]

/-- Action of `laurentAdams` on a Laurent monomial `single n r`. -/
@[simp] theorem laurentAdams_single {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k) (n : ℤ) (r : R) :
    laurentAdams R k (HahnSeries.single n r) = HahnSeries.single ((k : ℤ) * n) r := by
  dsimp only [laurentAdams, laurentAdamsRingHom]
  rw [dite_eq_left hk]
  exact HahnSeries.embDomain_single

/-- Scalar linearity of `laurentAdams` over `R`. -/
@[simp] theorem laurentAdams_smul {R : Type*} [CommRing R] (k : ℕ) (c : R)
    (f : LaurentSeries R) :
    laurentAdams R k (c • f) = c • laurentAdams R k f := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [laurentAdams]
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    ext m
    rw [HahnSeries.coeff_smul, coeff_laurentAdams hk, coeff_laurentAdams hk]
    split_ifs <;> simp

/-- Sign involution `q ↦ -q` on `LaurentSeries R`, multiplying `[q^m]` by `(-1)^m`. -/
@[expose] noncomputable def laurentNegQ (R : Type*) [CommRing R] :
    LaurentSeries R →+* LaurentSeries R where
  toFun f :=
    { coeff := fun m ↦ (((-1 : Rˣ) ^ m : Rˣ) : R) * f.coeff m
      isPWO_support' := f.isPWO_support.mono fun m hm ↦ right_ne_zero_of_mul hm }
  map_zero' := by ext; simp
  map_one' := by
    ext m
    change (((-1 : Rˣ) ^ m : Rˣ) : R) * (1 : LaurentSeries R).coeff m =
      (1 : LaurentSeries R).coeff m
    rw [HahnSeries.coeff_one]
    split_ifs with hm
    · subst hm; simp
    · simp
  map_add' f g := by
    ext m
    exact mul_add _ (f.coeff m) (g.coeff m)
  map_mul' f g := by
    ext m
    let φf : LaurentSeries R :=
      { coeff := fun n ↦ (((-1 : Rˣ) ^ n : Rˣ) : R) * f.coeff n
        isPWO_support' := f.isPWO_support.mono fun _ hm ↦ right_ne_zero_of_mul hm }
    let φg : LaurentSeries R :=
      { coeff := fun n ↦ (((-1 : Rˣ) ^ n : Rˣ) : R) * g.coeff n
        isPWO_support' := g.isPWO_support.mono fun _ hm ↦ right_ne_zero_of_mul hm }
    change (((-1 : Rˣ) ^ m : Rˣ) : R) * (f * g).coeff m = (φf * φg).coeff m
    rw [HahnSeries.coeff_mul, Finset.mul_sum, HahnSeries.coeff_mul]
    have hlhs : ∀ pq ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support m,
        (((-1 : Rˣ) ^ m : Rˣ) : R) * (f.coeff pq.1 * g.coeff pq.2) =
          φf.coeff pq.1 * φg.coeff pq.2 := fun pq hpq ↦ by
      rw [Finset.mem_antidiagonal] at hpq
      dsimp only [φf, φg]
      rw [← hpq.2.2, zpow_add, Units.val_mul]
      ring
    rw [Finset.sum_congr rfl hlhs]
    symm
    refine Finset.sum_subset (fun pq hpq ↦ ?_) (fun pq hpq hnot ↦ ?_)
    · rw [Finset.mem_antidiagonal] at hpq ⊢
      exact ⟨right_ne_zero_of_mul hpq.1, right_ne_zero_of_mul hpq.2.1, hpq.2.2⟩
    · rw [Finset.mem_antidiagonal] at hpq hnot
      by_cases h1 : φf.coeff pq.1 = 0
      · rw [h1, zero_mul]
      · have h2 : φg.coeff pq.2 = 0 := by
          by_contra h2; exact hnot ⟨h1, h2, hpq.2.2⟩
        rw [h2, mul_zero]

/-- Coefficient formula `[q^m] (laurentNegQ R f) = (-1)^{|m|} * [q^m] f`. -/
@[simp] theorem coeff_laurentNegQ {R : Type*} [CommRing R] (f : LaurentSeries R) (m : ℤ) :
    (laurentNegQ R f).coeff m = (-1 : R) ^ m.natAbs * f.coeff m := by
  change (((-1 : Rˣ) ^ m : Rˣ) : R) * f.coeff m = _
  congr 1
  cases m with
  | ofNat k => simp
  | negSucc k =>
    have hinv : (-1 : Rˣ)⁻¹ = -1 := by ext; norm_num
    simp [zpow_negSucc, hinv]

/-- Scalar linearity of `laurentNegQ R` over `R`. -/
@[simp] theorem laurentNegQ_smul {R : Type*} [CommRing R] (c : R) (f : LaurentSeries R) :
    laurentNegQ R (c • f) = c • laurentNegQ R f := by
  ext m
  simp only [coeff_laurentNegQ, HahnSeries.coeff_smul, smul_eq_mul]
  ring

/-- `laurentNegQ R` is an involution (`laurentNegQ (laurentNegQ f) = f`). -/
@[simp] theorem laurentNegQ_laurentNegQ {R : Type*} [CommRing R] (f : LaurentSeries R) :
    laurentNegQ R (laurentNegQ R f) = f := by
  ext m
  rw [coeff_laurentNegQ, coeff_laurentNegQ, ← mul_assoc, ← pow_add, ← two_mul,
    Even.neg_one_pow ⟨m.natAbs, two_mul _⟩, one_mul]

/-- Action of `laurentNegQ` on a Laurent monomial `single m r`. -/
@[simp] theorem laurentNegQ_single {R : Type*} [CommRing R] (m : ℤ) (r : R) :
    laurentNegQ R (HahnSeries.single m r) = HahnSeries.single m ((-1 : R) ^ m.natAbs * r) := by
  ext n
  rw [coeff_laurentNegQ, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Compatibility of `laurentNegQ` with `HahnSeries.ofPowerSeries` and
`PowerSeries.rescale (-1)`. -/
theorem laurentNegQ_ofPowerSeries {R : Type*} [CommRing R] (f : PowerSeries R) :
    laurentNegQ R (HahnSeries.ofPowerSeries ℤ R f) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.rescale (-1 : R) f) := by
  ext m
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, coeff_laurentNegQ, Int.natAbs_natCast,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale]
  | negSucc n =>
    have hnot : Int.negSucc n ∉ Set.range (Nat.castOrderEmbedding (α := ℤ)) := by
      rintro ⟨k, hk⟩
      exact (Int.negSucc_not_nonneg n).mp (hk ▸ Nat.cast_nonneg k)
    simp only [coeff_laurentNegQ, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range hnot, mul_zero]

/-- Multiplication by `algebraMap ℚ (LaurentSeries ℚ) q` agrees with `ℚ`-scalar multiplication. -/
theorem algebraMap_laurent_mul_eq_smul (q : ℚ) (f : LaurentSeries ℚ) :
    algebraMap ℚ (LaurentSeries ℚ) q * f = q • f := by
  have h : algebraMap ℚ (LaurentSeries ℚ) q = HahnSeries.single (0 : ℤ) q := by
    change HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C q) = HahnSeries.single 0 q
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  rw [h, HahnSeries.single_zero_mul_eq_smul]

end LaurentPlethysticInfra

/-! ### 2. GV/PT Formula, Castelnuovo Bound, and Erratum 3 (`\eqref{PTGV}`–`\eqref{ZPTOm5}`) -/

section GVPTAndErratum3

/-- Formal Laurent series `(1 - q)⁻² = ∑_{n ≥ 0} (n + 1) q^n` in `LaurentSeries ℚ`. -/
@[expose] noncomputable def laurentInvOneSubSq : LaurentSeries ℚ :=
  HahnSeries.ofPowerSeries ℤ ℚ
    (((PowerSeries.oneSubXPowUnit ℚ 1 one_ne_zero)⁻¹ ^ 2 : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

/-- Definitional unfolding of `laurentInvOneSubSq`. -/
theorem laurentInvOneSubSq_def :
    laurentInvOneSubSq =
      HahnSeries.ofPowerSeries ℤ ℚ
        (((PowerSeries.oneSubXPowUnit ℚ 1 one_ne_zero)⁻¹ ^ 2 : (PowerSeries ℚ)ˣ) :
          PowerSeries ℚ) := rfl

/-- Coefficient formula `[q^m] (1 - q)⁻² = m + 1` for `m ≥ 0` (`0` for `m < 0`). -/
theorem coeff_laurentInvOneSubSq (m : ℤ) :
    laurentInvOneSubSq.coeff m = if 0 ≤ m then (m + 1 : ℚ) else 0 := by
  dsimp only [laurentInvOneSubSq]
  have hp : (((PowerSeries.oneSubXPowUnit ℚ 1 one_ne_zero)⁻¹ ^ 2 : (PowerSeries ℚ)ˣ) :
      PowerSeries ℚ) = PowerSeries.mk fun n ↦ (n + 1 : ℚ) := by
    rw [Units.val_pow_eq_pow_val, PowerSeries.val_inv_oneSubXPowUnit, PowerSeries.expand_one,
      AlgHom.id_apply, PowerSeries.mk_one_sq]
  rw [hp]
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, Int.cast_natCast]
  | negSucc n =>
    have hnot : Int.negSucc n ∉ Set.range (Nat.castOrderEmbedding (α := ℤ)) := by
      rintro ⟨k, hk⟩
      exact (Int.negSucc_not_nonneg n).mp (hk ▸ Nat.cast_nonneg k)
    simp only [Int.negSucc_not_nonneg, ↓reduceIte, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range hnot]

/-- Exact inverse identity `laurentInvOneSubSq * (1 - q)² = 1` in `LaurentSeries ℚ`. -/
theorem laurentInvOneSubSq_mul_one_sub_sq :
    laurentInvOneSubSq * (1 - HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ 2 = 1 := by
  dsimp only [laurentInvOneSubSq]
  have h1 : (1 - HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ 2 =
      HahnSeries.ofPowerSeries ℤ ℚ
        (((PowerSeries.oneSubXPowUnit ℚ 1 one_ne_zero) ^ 2 : (PowerSeries ℚ)ˣ) :
          PowerSeries ℚ) := by
    rw [Units.val_pow_eq_pow_val, PowerSeries.val_oneSubXPowUnit, pow_one,
      (HahnSeries.ofPowerSeries ℤ ℚ).map_pow, (HahnSeries.ofPowerSeries ℤ ℚ).map_sub,
      (HahnSeries.ofPowerSeries ℤ ℚ).map_one, HahnSeries.ofPowerSeries_X]
  have hmul : (PowerSeries.oneSubXPowUnit ℚ 1 one_ne_zero)⁻¹ ^ 2 *
      (PowerSeries.oneSubXPowUnit ℚ 1 one_ne_zero) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel, one_pow]
  rw [h1, ← (HahnSeries.ofPowerSeries ℤ ℚ).map_mul, ← Units.val_mul, hmul, Units.val_one,
    (HahnSeries.ofPowerSeries ℤ ℚ).map_one]

/-- Single-particle genus-`g` Laurent factor `(-1)^{g+1} (1 - q)^{2g - 2} q^{1 - g}` inside
`\eqref{PTGVpleth}` (`-q (1 - q)⁻²` at `g = 0`). -/
@[expose] noncomputable def ptGenusFactor (g : ℕ) : LaurentSeries ℚ :=
  if g = 0 then
    -(HahnSeries.single (1 : ℤ) (1 : ℚ) * laurentInvOneSubSq)
  else
    ((-1 : ℚ) ^ (g + 1)) •
      ((1 - HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (2 * g - 2) *
        HahnSeries.single (1 - (g : ℤ)) (1 : ℚ))

/-- Definitional unfolding of `ptGenusFactor`. -/
theorem ptGenusFactor_def (g : ℕ) :
    ptGenusFactor g =
      if g = 0 then
        -(HahnSeries.single (1 : ℤ) (1 : ℚ) * laurentInvOneSubSq)
      else
        ((-1 : ℚ) ^ (g + 1)) •
          ((1 - HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (2 * g - 2) *
            HahnSeries.single (1 - (g : ℤ)) (1 : ℚ)) := rfl

/-- Single-particle GV–PT series `∑_{d ≥ 1} ∑_{g = 0}^{g_max(d)} GV_d^{(g)} ptGenusFactor g · y^d`
before applying `\PE[·]_{q → -q}` (`\eqref{PTGVpleth}`). -/
@[expose] noncomputable def ptSingleParticle (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.mk fun d ↦ if d = 0 then 0 else
    ∑ g ∈ Finset.range (gmax d + 1), (gv d g : ℚ) • ptGenusFactor g

/-- Halo (`g = 0`) single-particle series inside `\eqref{PTGVpleth}`. -/
@[expose] noncomputable def ptHaloSingleParticle (gv : ℕ → ℕ → ℤ) :
    PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.mk fun d ↦ if d = 0 then 0 else (gv d 0 : ℚ) • ptGenusFactor 0

/-- Coefficient formula for `ptHaloSingleParticle`. -/
@[simp] theorem coeff_ptHaloSingleParticle (gv : ℕ → ℕ → ℤ) (d : ℕ) :
    PowerSeries.coeff d (ptHaloSingleParticle gv) =
      if d = 0 then 0 else (gv d 0 : ℚ) • ptGenusFactor 0 :=
  PowerSeries.coeff_mk d _

/-- Core (`g ≥ 1`) single-particle series inside `\eqref{PTGVpleth}`. -/
@[expose] noncomputable def ptCoreSingleParticle (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.mk fun d ↦ if d = 0 then 0 else
    ∑ g ∈ Finset.Icc 1 (gmax d), (gv d g : ℚ) • ptGenusFactor g

/-- Additive decomposition `ptSingleParticle = ptHaloSingleParticle + ptCoreSingleParticle`. -/
theorem ptSingleParticle_eq_halo_add_core (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    ptSingleParticle gmax gv = ptHaloSingleParticle gv + ptCoreSingleParticle gmax gv := by
  apply PowerSeries.ext; intro d
  simp only [ptSingleParticle, ptHaloSingleParticle, ptCoreSingleParticle, PowerSeries.coeff_mk,
    map_add]
  split_ifs with hd
  · simp
  · rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (gmax d)),
      show Finset.Ico 1 (gmax d + 1) = Finset.Icc 1 (gmax d) by
        ext g; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]

/-- Full MNOP / Pandharipande–Thomas partition function `Z_{PT}(y, q)` defined via the plethystic
exponential `\eqref{PTGVpleth}` (`DTgrowthpap_v1.tex:2622`). -/
@[expose] noncomputable def ptPartitionSeries (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.map (laurentNegQ ℚ)
    (PowerSeries.plethysticExpWith (laurentAdams ℚ) (ptSingleParticle gmax gv))

/-- Definitional unfolding of `ptPartitionSeries`. -/
theorem ptPartitionSeries_def (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    ptPartitionSeries gmax gv =
      PowerSeries.map (laurentNegQ ℚ)
        (PowerSeries.plethysticExpWith (laurentAdams ℚ) (ptSingleParticle gmax gv)) := rfl

/-- Halo partition series `Z_{PT}^{(0)}(y, q)` (`g = 0` states, `\eqref{PTGV}`). -/
@[expose] noncomputable def ptHaloSeries (gv : ℕ → ℕ → ℤ) : PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.map (laurentNegQ ℚ)
    (PowerSeries.plethysticExpWith (laurentAdams ℚ) (ptHaloSingleParticle gv))

/-- Core partition series `Z_{PT}^{(1)}(y, q)` (`g ≥ 1` states, `\eqref{PTGV}`). -/
@[expose] noncomputable def ptCoreSeries (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.map (laurentNegQ ℚ)
    (PowerSeries.plethysticExpWith (laurentAdams ℚ) (ptCoreSingleParticle gmax gv))

/-- Halo-core factorization `Z_{PT}(y, q) = Z_{PT}^{(0)}(y, q) · Z_{PT}^{(1)}(y, q)`
(`\eqref{2594}`, `DTgrowthpap_v1.tex:2594`). -/
theorem ptPartitionSeries_eq_halo_mul_core (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    ptPartitionSeries gmax gv = ptHaloSeries gv * ptCoreSeries gmax gv := by
  rw [ptPartitionSeries, ptSingleParticle_eq_halo_add_core, PowerSeries.plethysticExpWith_add,
    map_mul, ← ptHaloSeries, ← ptCoreSeries]

/-- Pandharipande–Thomas invariant `PT(d, m) = [q^m][y^d] Z_{PT}(y, q)` (`\eqref{2584}`). -/
@[expose] noncomputable def ptInvariant (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) : ℚ :=
  (PowerSeries.coeff d (ptPartitionSeries gmax gv)).coeff m

/-- Degree-zero normalization `PT(0, m) = δ_{m, 0}` (in particular `PT(0, 0) = 1`, used in
`\eqref{PT1}`). -/
@[simp] theorem ptInvariant_zero (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (m : ℤ) :
    ptInvariant gmax gv 0 m = if m = 0 then 1 else 0 := by
  rw [ptInvariant, ptPartitionSeries, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_plethysticExpWith,
    map_one, HahnSeries.coeff_one]
  split_ifs <;> rfl

/-- Single-monomial plethystic factor `\PE[c q^r y^d]_{q → -q} * (1 - (-q)^r y^d)^c = 1`
underlying the infinite product representation `\eqref{PTGV}` (`DTgrowthpap_v1.tex:2600`). -/
theorem plethysticExpWith_monomial_mul_one_sub {d : ℕ} (hd : d ≠ 0) (r : ℤ) (c : ℕ) :
    PowerSeries.map (laurentNegQ ℚ)
        (PowerSeries.plethysticExpWith (laurentAdams ℚ)
          (c • (PowerSeries.C (HahnSeries.single r (1 : ℚ)) * PowerSeries.X ^ d))) *
      (1 - PowerSeries.C (HahnSeries.single r ((-1 : ℚ) ^ r.natAbs)) * PowerSeries.X ^ d) ^ c =
      1 := by
  induction c with
  | zero =>
    rw [zero_nsmul, PowerSeries.plethysticExpWith_zero, map_one, pow_zero, mul_one]
  | succ c ih =>
    let a : LaurentSeries ℚ := HahnSeries.single r (1 : ℚ)
    let g : PowerSeries (LaurentSeries ℚ) :=
      PowerSeries.mk fun k ↦ algebraMap ℚ (LaurentSeries ℚ) ((k : ℚ)⁻¹) * a ^ k
    have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
    have hdiv_eq : PowerSeries.plethysticDivisorTransform (laurentAdams ℚ)
        (PowerSeries.C a * PowerSeries.X ^ d) =
        PowerSeries.subst (PowerSeries.X ^ d) g := by
      apply PowerSeries.ext; intro n
      rw [PowerSeries.coeff_plethysticDivisorTransform, PowerSeries.coeff_subst_X_pow hd]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [g]
      simp only [hn, ↓reduceIte]
      by_cases hdn : d ∣ n
      · obtain ⟨k, rfl⟩ := hdn
        have hk0 : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
        have hd0 : 0 < d := Nat.pos_of_ne_zero hd
        rw [Finset.sum_eq_single k, ite_eq_left (dvd_mul_right d k),
          Nat.mul_div_cancel_left k hd0]
        · dsimp only [g, a]
          rw [Nat.mul_div_cancel d hk0, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl,
            laurentAdams_single hk0, PowerSeries.coeff_mk, HahnSeries.single_pow, one_pow,
            nsmul_eq_mul, one_div, Algebra.algebraMap_self, RingHom.id_apply]
        · intro j hj hjk
          have hne : d * k / j ≠ d := fun heq ↦ hjk <| by
            have hmul := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hj)
            rw [heq] at hmul; exact (Nat.mul_left_cancel hd0 (by linarith)).symm
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hne, map_zero, mul_zero]
        · exact fun hk_not ↦ absurd (Nat.mem_divisors.mpr ⟨dvd_mul_left k d, hn⟩) hk_not
      · rw [ite_eq_right hdn]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : n / j ≠ d := fun heq ↦ hdn ⟨j, by
          have hmul := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hj)
          rw [heq] at hmul; exact hmul.symm⟩
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hne, map_zero, mul_zero]
    have hbase : PowerSeries.map (laurentNegQ ℚ)
        (PowerSeries.plethysticExpWith (laurentAdams ℚ)
          (PowerSeries.C a * PowerSeries.X ^ d)) *
        (1 - PowerSeries.C (HahnSeries.single r ((-1 : ℚ) ^ r.natAbs)) * PowerSeries.X ^ d) =
        1 := by
      let hs : PowerSeries.HasSubst (PowerSeries.X ^ d : PowerSeries (LaurentSeries ℚ)) :=
        PowerSeries.HasSubst.X_pow hd
      let ψ : PowerSeries (LaurentSeries ℚ) →ₐ[LaurentSeries ℚ] PowerSeries (LaurentSeries ℚ) :=
        PowerSeries.substAlgHom hs
      have hbase_id := PowerSeries.subst_exp_mul_one_sub_C_mul_X a
      simp_rw [Algebra.smul_def] at hbase_id
      have h1 := congrArg ψ hbase_id
      have hψC : ψ (PowerSeries.C a) = PowerSeries.C a := ψ.commutes a
      have hψX : ψ PowerSeries.X = PowerSeries.X ^ d := PowerSeries.substAlgHom_X hs
      rw [map_mul, map_sub, map_one, map_mul, hψC, hψX, PowerSeries.coe_substAlgHom] at h1
      rw [PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hg0) hs,
        ← hdiv_eq, ← PowerSeries.plethysticExpWith_def] at h1
      have hmap := congrArg (PowerSeries.map (laurentNegQ ℚ)) h1
      simpa [map_mul, map_sub, map_one, map_pow, a, laurentNegQ_single] using hmap
    rw [succ_nsmul, PowerSeries.plethysticExpWith_add, map_mul, pow_succ]
    calc
      (PowerSeries.map (laurentNegQ ℚ)
            (PowerSeries.plethysticExpWith (laurentAdams ℚ)
              (c • (PowerSeries.C a * PowerSeries.X ^ d))) *
          PowerSeries.map (laurentNegQ ℚ)
            (PowerSeries.plethysticExpWith (laurentAdams ℚ)
              (PowerSeries.C a * PowerSeries.X ^ d))) *
          ((1 - PowerSeries.C (HahnSeries.single r ((-1 : ℚ) ^ r.natAbs)) * PowerSeries.X ^ d) ^ c *
            (1 - PowerSeries.C (HahnSeries.single r ((-1 : ℚ) ^ r.natAbs)) * PowerSeries.X ^ d))
        = (PowerSeries.map (laurentNegQ ℚ)
              (PowerSeries.plethysticExpWith (laurentAdams ℚ)
                (c • (PowerSeries.C a * PowerSeries.X ^ d))) *
            (1 - PowerSeries.C (HahnSeries.single r ((-1 : ℚ) ^ r.natAbs)) *
              PowerSeries.X ^ d) ^ c) *
          (PowerSeries.map (laurentNegQ ℚ)
              (PowerSeries.plethysticExpWith (laurentAdams ℚ)
                (PowerSeries.C a * PowerSeries.X ^ d)) *
            (1 - PowerSeries.C (HahnSeries.single r ((-1 : ℚ) ^ r.natAbs)) *
              PowerSeries.X ^ d)) := by ring
      _ = 1 := by rw [ih, hbase, mul_one]

/-- Superadditivity of `ptMinD0Charge`: `m_min(d₁ + d₂) ≤ m_min(d₁) + m_min(d₂)` (`κ > 0`). -/
theorem ptMinD0Charge_add_le {kappa : ℕ} (hk : 0 < kappa) (d₁ d₂ : ℕ) :
    ptMinD0Charge kappa (d₁ + d₂) ≤ ptMinD0Charge kappa d₁ + ptMinD0Charge kappa d₂ := by
  rw [ptMinD0Charge_def, ptMinD0Charge_def, ptMinD0Charge_def]
  have h2k : 0 < 2 * kappa := by omega
  have hle : (d₁ * d₁ + kappa * d₁) / (2 * kappa) + (d₂ * d₂ + kappa * d₂) / (2 * kappa) ≤
      ((d₁ + d₂) * (d₁ + d₂) + kappa * (d₁ + d₂)) / (2 * kappa) := by
    rw [Nat.le_div_iff_mul_le h2k, add_mul]
    have h1 := Nat.div_mul_le_self (d₁ * d₁ + kappa * d₁) (2 * kappa)
    have h2 := Nat.div_mul_le_self (d₂ * d₂ + kappa * d₂) (2 * kappa)
    nlinarith
  omega

/-- Multiplicative lower-bound scaling `m_min(k * d) ≤ k * m_min(d)` for `k ≥ 1, κ > 0`. -/
theorem ptMinD0Charge_mul_le {kappa k : ℕ} (hk : 0 < kappa) (hk1 : 1 ≤ k) (d : ℕ) :
    ptMinD0Charge kappa (k * d) ≤ (k : ℤ) * ptMinD0Charge kappa d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction j with
  | zero => simp
  | succ j ih =>
    calc ptMinD0Charge kappa ((j + 2) * d)
        = ptMinD0Charge kappa ((j + 1) * d + d) := by
            rw [show (j + 2) * d = (j + 1) * d + d by ring]
      _ ≤ ptMinD0Charge kappa ((j + 1) * d) + ptMinD0Charge kappa d :=
          ptMinD0Charge_add_le hk _ _
      _ ≤ ((j + 1 : ℕ) : ℤ) * ptMinD0Charge kappa d + ptMinD0Charge kappa d :=
          add_le_add_left (ih (by omega)) _
      _ = ((j + 2 : ℕ) : ℤ) * ptMinD0Charge kappa d := by push_cast; ring

/-- Vanishing of `[q^m] (ptGenusFactor g)` for `m < 1 - g`. -/
theorem coeff_ptGenusFactor_eq_zero_of_lt {g : ℕ} {m : ℤ} (hm : m < 1 - (g : ℤ)) :
    (ptGenusFactor g).coeff m = 0 := by
  rw [ptGenusFactor_def]
  split_ifs with hg0
  · subst hg0
    rw [HahnSeries.coeff_neg, HahnSeries.coeff_single_mul, coeff_laurentInvOneSubSq,
      ite_eq_right (by omega), mul_zero, neg_zero]
  · rw [HahnSeries.coeff_smul, HahnSeries.coeff_mul_single]
    have hp : (1 - HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (2 * g - 2) =
        HahnSeries.ofPowerSeries ℤ ℚ ((1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * g - 2)) := by
      rw [(HahnSeries.ofPowerSeries ℤ ℚ).map_pow, (HahnSeries.ofPowerSeries ℤ ℚ).map_sub,
        (HahnSeries.ofPowerSeries ℤ ℚ).map_one, HahnSeries.ofPowerSeries_X]
    have hneg : m - (1 - (g : ℤ)) < 0 := by omega
    obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero hneg
    have hnot : Int.negSucc n ∉ Set.range (Nat.castOrderEmbedding (α := ℤ)) := by
      rintro ⟨k, hk⟩
      exact (Int.negSucc_not_nonneg n).mp (hk ▸ Nat.cast_nonneg k)
    rw [hp, hn, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range hnot,
      zero_mul, smul_zero]

/-- Vanishing of `[q^m] (f₁ * f₂)` below the sum `B₁ + B₂` of lower bounds on `f₁` and `f₂`. -/
theorem laurent_mul_eq_zero_of_lt {B₁ B₂ m : ℤ} {f₁ f₂ : LaurentSeries ℚ}
    (hf₁ : ∀ j < B₁, f₁.coeff j = 0) (hf₂ : ∀ j < B₂, f₂.coeff j = 0) (hm : m < B₁ + B₂) :
    (f₁ * f₂).coeff m = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  by_cases h1 : pq.1 < B₁
  · rw [hf₁ pq.1 h1, zero_mul]
  · rw [hf₂ pq.2 (by omega), mul_zero]

private lemma powerSeries_pow_lowerBound {B : ℕ → ℤ} (hB0 : B 0 = 0)
    (hB_add : ∀ d₁ d₂, B (d₁ + d₂) ≤ B d₁ + B d₂)
    {H : PowerSeries (LaurentSeries ℚ)}
    (hHB : ∀ d m, m < B d → (PowerSeries.coeff d H).coeff m = 0) :
    ∀ (r d : ℕ) (m : ℤ), m < B d → (PowerSeries.coeff d (H ^ r)).coeff m = 0 := by
  intro r
  induction r with
  | zero =>
    intro d m hm
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with hd
    · subst hd; rw [hB0] at hm; simp [HahnSeries.coeff_one, hm.ne]
    · simp
  | succ r ih =>
    intro d m hm
    rw [pow_succ, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    exact laurent_mul_eq_zero_of_lt (ih pq.1) (hHB pq.2)
      (lt_of_lt_of_le hm (hpq ▸ hB_add pq.1 pq.2))

private lemma singleParticle_lowerBound (kappa : ℕ) (gv : ℕ → ℕ → ℤ) (d₁ : ℕ) {m₁ : ℤ}
    (hm₁ : m₁ < ptMinD0Charge kappa d₁) :
    (PowerSeries.coeff d₁ (ptSingleParticle (castelnuovoMaxGenus kappa) gv)).coeff m₁ = 0 := by
  simp only [ptSingleParticle, PowerSeries.coeff_mk]
  split_ifs with hd₁
  · simp
  · rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    rw [Finset.mem_range] at hg
    have hmin : 1 - (castelnuovoMaxGenus kappa d₁ : ℤ) = ptMinD0Charge kappa d₁ := by
      have := neg_ptMinD0Charge_add_one kappa d₁; omega
    rw [HahnSeries.coeff_smul, coeff_ptGenusFactor_eq_zero_of_lt (by omega), smul_zero]

private lemma plethysticDivisor_lowerBound {kappa : ℕ} (hk : 0 < kappa) (gv : ℕ → ℕ → ℤ)
    (d₁ : ℕ) {m₁ : ℤ} (hm₁ : m₁ < ptMinD0Charge kappa d₁) :
    (PowerSeries.coeff d₁
      (PowerSeries.plethysticDivisorTransform (laurentAdams ℚ)
        (ptSingleParticle (castelnuovoMaxGenus kappa) gv))).coeff m₁ = 0 := by
  rw [PowerSeries.coeff_plethysticDivisorTransform]
  split_ifs with hd₁
  · simp
  · rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hkd ↦ ?_
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hkd
    have hk_dvd : k ∣ d₁ := Nat.dvd_of_mem_divisors hkd
    rw [algebraMap_laurent_mul_eq_smul, HahnSeries.coeff_smul, coeff_laurentAdams hk_pos]
    split_ifs with hkm
    · obtain ⟨q, rfl⟩ := hkm
      have hk_ne : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      rw [Int.mul_ediv_cancel_left q hk_ne]
      have hle := ptMinD0Charge_mul_le hk hk_pos (d₁ / k)
      rw [Nat.mul_div_cancel' hk_dvd] at hle
      have hq_lt : q < ptMinD0Charge kappa (d₁ / k) :=
        (mul_lt_mul_iff_of_pos_left (Nat.cast_pos.mpr hk_pos)).mp (lt_of_lt_of_le hm₁ hle)
      rw [singleParticle_lowerBound kappa gv _ hq_lt, smul_zero]
    · rw [smul_zero]

/-- **Castelnuovo lower bound for PT invariants (`\eqref{mCast}`, `DTgrowthpap_v1.tex:2615`)**:
for any `κ > 0`, `PT(d, m) = 0` whenever `m < m_min(d) = -⌊d² / (2κ) + d / 2⌋`. -/
theorem ptInvariant_eq_zero_of_lt_min {kappa : ℕ} (hk : 0 < kappa) (gv : ℕ → ℕ → ℤ)
    (d : ℕ) {m : ℤ} (hm : m < ptMinD0Charge kappa d) :
    ptInvariant (castelnuovoMaxGenus kappa) gv d m = 0 := by
  have hB0 : ptMinD0Charge kappa 0 = 0 := by simp [ptMinD0Charge_def]
  have hpow := powerSeries_pow_lowerBound hB0 (ptMinD0Charge_add_le hk)
    (fun d₁ _ hm₁ ↦ plethysticDivisor_lowerBound hk gv d₁ hm₁)
  have hH0 : PowerSeries.constantCoeff
      (PowerSeries.plethysticDivisorTransform (laurentAdams ℚ)
        (ptSingleParticle (castelnuovoMaxGenus kappa) gv)) = 0 :=
    PowerSeries.constantCoeff_plethysticDivisorTransform _ _
  rw [ptInvariant, ptPartitionSeries, PowerSeries.coeff_map, coeff_laurentNegQ,
    PowerSeries.plethysticExpWith_def, PowerSeries.coeff_subst_eq_sum_range _ hH0,
    HahnSeries.coeff_sum]
  rw [Finset.sum_eq_zero fun r _ ↦ ?_, mul_zero]
  rw [PowerSeries.coeff_exp, smul_eq_mul, algebraMap_laurent_mul_eq_smul,
    HahnSeries.coeff_smul, hpow r d m hm, smul_zero]

/-- Laurent series `(q + q⁻¹ - 2)⁻² = q² (1 - q)⁻⁴` appearing as the Taub-NUT 4D/5D hair ratio
prefactor in `\eqref{ZPTOm5}` (`DTgrowthpap_v1.tex:2637`). -/
@[expose] noncomputable def taubNUTPrefactor : LaurentSeries ℚ :=
  HahnSeries.single (2 : ℤ) (1 : ℚ) * laurentInvOneSubSq ^ 2

/-- Exact inverse identity `taubNUTPrefactor * (q + q⁻¹ - 2)² = 1` in `LaurentSeries ℚ`. -/
theorem taubNUTPrefactor_mul_sq :
    taubNUTPrefactor *
      (HahnSeries.single (1 : ℤ) (1 : ℚ) + HahnSeries.single (-1 : ℤ) (1 : ℚ) - 2) ^ 2 = 1 := by
  set q : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  set qi : LaurentSeries ℚ := HahnSeries.single (-1 : ℤ) (1 : ℚ)
  have hqiq : qi * q = 1 := by simp [q, qi]
  have hqqi : q * qi = 1 := by simp [q, qi]
  have hw : q + qi - 2 = qi * (1 - q) ^ 2 := by
    calc q + qi - 2 = q * (qi * q) + qi - 2 * (qi * q) := by rw [hqiq]; ring
      _ = qi * (1 - q) ^ 2 := by ring
  have hq2 : HahnSeries.single (2 : ℤ) (1 : ℚ) = q ^ 2 := by
    rw [sq, HahnSeries.single_mul_single]; norm_num
  rw [taubNUTPrefactor, hq2, hw, mul_pow, ← pow_mul, show 2 * 2 = 4 by rfl,
    show (1 - q) ^ 4 = ((1 - q) ^ 2) ^ 2 by ring]
  calc (q ^ 2 * laurentInvOneSubSq ^ 2) * (qi ^ 2 * ((1 - q) ^ 2) ^ 2)
      = (q * qi) ^ 2 * (laurentInvOneSubSq * (1 - q) ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hqqi, laurentInvOneSubSq_mul_one_sub_sq]; ring

/-- Exact algebraic identity `(q + q⁻¹ - 2)² · ptGenusFactor g = (2 - q - q⁻¹)^{g + 1}` in
`LaurentSeries ℚ` for every genus `g ≥ 0`. -/
theorem one_sub_laurent_four_mul_ptGenusFactor (g : ℕ) :
    (HahnSeries.single (1 : ℤ) (1 : ℚ) + HahnSeries.single (-1 : ℤ) (1 : ℚ) - 2) ^ 2 *
        ptGenusFactor g =
      (2 - HahnSeries.single (1 : ℤ) (1 : ℚ) - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ (g + 1) := by
  set q : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  set qi : LaurentSeries ℚ := HahnSeries.single (-1 : ℤ) (1 : ℚ)
  have hqiq : qi * q = 1 := by simp [q, qi]
  have hw : 2 - q - qi = -qi * (1 - q) ^ 2 := by
    calc 2 - q - qi = 2 * (qi * q) - q * (qi * q) - qi := by rw [hqiq]; ring
      _ = -qi * (1 - q) ^ 2 := by ring
  have hw_sq : (q + qi - 2) ^ 2 = qi ^ 2 * (1 - q) ^ 4 := by
    rw [show q + qi - 2 = -(2 - q - qi) by ring, neg_sq, hw]; ring
  rw [hw_sq, hw, ptGenusFactor_def]
  split_ifs with hg0
  · subst hg0
    rw [pow_one, show (1 - q) ^ 4 = ((1 - q) ^ 2) * ((1 - q) ^ 2) by ring]
    calc qi ^ 2 * ((1 - q) ^ 2 * (1 - q) ^ 2) * -(q * laurentInvOneSubSq)
        = -(qi * (qi * q)) * (laurentInvOneSubSq * (1 - q) ^ 2) * (1 - q) ^ 2 := by ring
      _ = -qi * (1 - q) ^ 2 := by rw [hqiq, laurentInvOneSubSq_mul_one_sub_sq]; ring
  · have hge1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
    have hsingle_pow : qi ^ (g + 1) = HahnSeries.single (-((g + 1 : ℕ) : ℤ)) (1 : ℚ) := by
      rw [HahnSeries.single_pow]; simp
    have hmul_s : qi ^ 2 * HahnSeries.single (1 - (g : ℤ)) (1 : ℚ) = qi ^ (g + 1) := by
      rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, hsingle_pow]
      have hexp : (-1 : ℤ) + -1 + (1 - (g : ℤ)) = -((g + 1 : ℕ) : ℤ) := by omega
      rw [hexp]; norm_num
    have hpow_1q : (1 - q) ^ 4 * (1 - q) ^ (2 * g - 2) = (1 - q) ^ (2 * g + 2) := by
      rw [← pow_add, show 4 + (2 * g - 2) = 2 * g + 2 by omega]
    have hsmul : ((-1 : ℚ) ^ (g + 1)) • ((1 - q) ^ (2 * g - 2) *
        HahnSeries.single (1 - (g : ℤ)) 1) =
        (-1 : LaurentSeries ℚ) ^ (g + 1) *
          ((1 - q) ^ (2 * g - 2) * HahnSeries.single (1 - (g : ℤ)) 1) := by
      rw [← algebraMap_laurent_mul_eq_smul, map_pow, map_neg, map_one]
    rw [show HahnSeries.single (1 : ℤ) (1 : ℚ) = q from rfl, hsmul, mul_pow,
      ← pow_mul (1 - q) 2 (g + 1), show 2 * (g + 1) = 2 * g + 2 by omega, neg_eq_neg_one_mul qi,
      mul_pow (-1 : LaurentSeries ℚ) qi (g + 1)]
    calc qi ^ 2 * (1 - q) ^ 4 * ((-1) ^ (g + 1) * ((1 - q) ^ (2 * g - 2) *
          HahnSeries.single (1 - (g : ℤ)) 1))
        = (-1) ^ (g + 1) * (qi ^ 2 * HahnSeries.single (1 - (g : ℤ)) 1) *
            ((1 - q) ^ 4 * (1 - q) ^ (2 * g - 2)) := by ring
      _ = (-1) ^ (g + 1) * qi ^ (g + 1) * (1 - q) ^ (2 * g + 2) := by rw [hmul_s, hpow_1q]

/-- Repaired Taub-NUT 5D BPS gas single-particle series inside `\eqref{ZPTOm5}`
(`DTgrowthpap_v1.tex:2638`), summing over `|m| ≤ g_max(d) + 1` rather than `|m| ≤ |m_min(d)|`. -/
@[expose] noncomputable def ptTaubNUTSingleParticle (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.mk fun d ↦ if d = 0 then 0 else
    taubNUTPrefactor *
      ∑ m ∈ Finset.Icc (-((gmax d : ℤ) + 1)) ((gmax d : ℤ) + 1),
        (omega5D gmax gv d m : ℚ) • HahnSeries.single m ((-1 : ℚ) ^ m.natAbs)

/-- Exact single-particle equality `ptSingleParticle = ptTaubNUTSingleParticle`. -/
theorem ptSingleParticle_eq_taubNUT (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    ptSingleParticle gmax gv = ptTaubNUTSingleParticle gmax gv := by
  apply PowerSeries.ext; intro d
  simp only [ptSingleParticle, ptTaubNUTSingleParticle, PowerSeries.coeff_mk]
  split_ifs with hd
  · rfl
  let φ : ℤ[T;T⁻¹] →+* LaurentSeries ℚ :=
    (HahnSeries.mapRingHom (Int.castRingHom ℚ)).comp LaurentPolynomial.toLaurentSeries
  have hφ_T : ∀ n : ℤ, φ (LaurentPolynomial.T n) = HahnSeries.single n (1 : ℚ) := fun n ↦ by
    ext k
    simp [φ, LaurentPolynomial.toLaurentSeries_T, HahnSeries.coeff_single]
  have hφ_zsmul : ∀ (c : ℤ) (p : ℤ[T;T⁻¹]), φ (c • p) = (c : ℚ) • φ p := fun c p ↦ by
    rw [zsmul_eq_mul, map_mul, map_intCast, ← algebraMap_laurent_mul_eq_smul, map_intCast]
  have hφ_lhs : φ (∑ g ∈ Finset.range (gmax d + 1),
      gv d g • (2 - LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ (g + 1)) =
      ∑ g ∈ Finset.range (gmax d + 1),
        (gv d g : ℚ) •
          (2 - HahnSeries.single (1 : ℤ) (1 : ℚ) - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^
            (g + 1) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [hφ_zsmul, map_pow, map_sub, map_sub, map_ofNat, hφ_T, hφ_T]
  have hφ_rhs : φ (∑ m ∈ Finset.Icc (-((gmax d : ℤ) + 1)) ((gmax d : ℤ) + 1),
      omega5D gmax gv d m • ((laurentNegT ^ m : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])) =
      ∑ m ∈ Finset.Icc (-((gmax d : ℤ) + 1)) ((gmax d : ℤ) + 1),
        (omega5D gmax gv d m : ℚ) • HahnSeries.single m ((-1 : ℚ) ^ m.natAbs) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [laurentNegT_zpow, hφ_zsmul, hφ_zsmul, hφ_T, Int.cast_pow, Int.cast_neg, Int.cast_one]
    congr 1
    ext k; simp [HahnSeries.coeff_smul, HahnSeries.coeff_single]
  have hgen := congrArg φ (omega5D_laurentGenerating gmax gv d)
  rw [hφ_lhs, hφ_rhs] at hgen
  rw [← hgen, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [mul_smul_comm, ← one_sub_laurent_four_mul_ptGenusFactor g, ← mul_assoc,
    taubNUTPrefactor_mul_sq, one_mul]

/-- **Repaired Taub-NUT 5D BPS gas plethystic identity (`\eqref{ZPTOm5}`,
`DTgrowthpap_v1.tex:2637`)**: `Z_{PT}(y, q)` equals `\PE[ptTaubNUTSingleParticle]_{q → -q}` with
inner sum over `|m| ≤ g_max(d) + 1`. -/
theorem ptPartitionSeries_eq_taubNUT (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    ptPartitionSeries gmax gv =
      PowerSeries.map (laurentNegQ ℚ)
        (PowerSeries.plethysticExpWith (laurentAdams ℚ) (ptTaubNUTSingleParticle gmax gv)) := by
  rw [ptPartitionSeries, ptSingleParticle_eq_taubNUT]

/-- Unrepaired literal single-particle series from `\eqref{ZPTOm5}` (`DTgrowthpap_v1.tex:2638`)
summing only over `|m| ≤ |m_min(d)| = g_max(d) - 1`. -/
@[expose] noncomputable def ptTaubNUTSingleParticleUnrepaired (kappa : ℕ) (gv : ℕ → ℕ → ℤ) :
    PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.mk fun d ↦ if d = 0 then 0 else
    taubNUTPrefactor *
      ∑ m ∈ Finset.Icc (-|(ptMinD0Charge kappa d)|) |(ptMinD0Charge kappa d)|,
        (omega5D (castelnuovoMaxGenus kappa) gv d m : ℚ) •
          HahnSeries.single m ((-1 : ℚ) ^ m.natAbs)

/-- **Erratum 3 counterexample (`\eqref{ZPTOm5}`, `DTgrowthpap_v1.tex:2638`)**: on the quintic `X₅`
(`κ = 5`) at degree `d = 1` (`m_min(1) = 0`, `GV₁^{(0)} = 2875`, `GV₁^{(1)} = 0`), the `[q¹][y¹]`
coefficient of `\PE[ptTaubNUTSingleParticleUnrepaired]_{q → -q}` is `0`, while `PT(1, 1) = 2875`. -/
theorem erratum_ptTaubNUTUnrepaired_X5_counterexample (gv : ℕ → ℕ → ℤ)
    (hgv0 : gv 1 0 = 2875) (hgv1 : gv 1 1 = 0) :
    (PowerSeries.coeff 1
      (PowerSeries.map (laurentNegQ ℚ)
        (PowerSeries.plethysticExpWith (laurentAdams ℚ)
          (ptTaubNUTSingleParticleUnrepaired X5.kappaNat gv)))).coeff 1 = 0 ∧
    ptInvariant (castelnuovoMaxGenus X5.kappaNat) gv 1 1 = 2875 := by
  have hpe1 : ∀ f : PowerSeries (LaurentSeries ℚ),
      PowerSeries.coeff 1 (PowerSeries.plethysticExpWith (laurentAdams ℚ) f) =
        PowerSeries.coeff 1 f := by
    intro f
    set H := PowerSeries.plethysticDivisorTransform (laurentAdams ℚ) f
    have hH0 : PowerSeries.constantCoeff H = 0 :=
      PowerSeries.constantCoeff_plethysticDivisorTransform _ _
    have hH1 : PowerSeries.coeff 1 H = PowerSeries.coeff 1 f := by
      rw [PowerSeries.coeff_plethysticDivisorTransform]; simp
    rw [PowerSeries.plethysticExpWith_def, PowerSeries.coeff_subst_eq_sum_range _ hH0,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [hH1]
  constructor
  · rw [PowerSeries.coeff_map, hpe1, ptTaubNUTSingleParticleUnrepaired, PowerSeries.coeff_mk,
      ite_eq_right one_ne_zero]
    have hmmin : ptMinD0Charge X5.kappaNat 1 = 0 := by decide
    rw [hmmin, abs_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      Int.natAbs_zero, pow_zero, HahnSeries.single_zero_one, mul_smul_comm, mul_one,
      laurentNegQ_smul, taubNUTPrefactor, HahnSeries.coeff_smul, coeff_laurentNegQ,
      HahnSeries.coeff_single_mul]
    have hneg1 : (laurentInvOneSubSq ^ 2).coeff (1 - 2) = 0 := by
      rw [sq, laurent_mul_eq_zero_of_lt (B₁ := 0) (B₂ := 0)]
      · intro j hj; rw [coeff_laurentInvOneSubSq, ite_eq_right (by omega)]
      · intro j hj; rw [coeff_laurentInvOneSubSq, ite_eq_right (by omega)]
      · omega
    rw [hneg1]; simp
  · rw [ptInvariant, ptPartitionSeries, PowerSeries.coeff_map, hpe1, ptSingleParticle,
      PowerSeries.coeff_mk, ite_eq_right one_ne_zero]
    have hgmax : castelnuovoMaxGenus X5.kappaNat 1 = 1 := by decide
    rw [hgmax, Finset.sum_range_succ, Finset.sum_range_one, hgv0, hgv1, Int.cast_zero, zero_smul,
      add_zero, laurentNegQ_smul, ptGenusFactor_def, ite_eq_left rfl, map_neg,
      HahnSeries.coeff_smul, HahnSeries.coeff_neg, coeff_laurentNegQ, HahnSeries.coeff_single_mul,
      sub_self, coeff_laurentInvOneSubSq, ite_eq_left le_rfl]
    norm_num

end GVPTAndErratum3

/-! ### 3. Before the Plateau (`\eqref{genleft}`–`\eqref{relOmPT}`) -/

section BeforePlateau

/-- Core degree-`d` generating Laurent series
`Z_{≥ 1}^{(d)}(q) = ∑_{g = 1}^{g_max(d)} GV_d^{(g)} (1 + q)^{2g - 2} q^{1 - g}` (`\eqref{genleft}`,
`DTgrowthpap_v1.tex:2758`). -/
@[expose] noncomputable def ptCoreDegreeSeries (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) :
    LaurentSeries ℚ :=
  ∑ g ∈ Finset.Icc 1 (gmax d),
    (gv d g : ℚ) •
      ((1 + HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (2 * g - 2) *
        HahnSeries.single (1 - (g : ℤ)) (1 : ℚ))

/-- `ptCoreDegreeSeries` arises directly by applying `q ↦ -q` (`laurentNegQ`) to the degree-`d`
coefficient of `ptCoreSingleParticle` (`d ≥ 1`). -/
theorem laurentNegQ_coeff_ptCoreSingleParticle_eq_ptCoreDegreeSeries
    (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) {d : ℕ} (hd : d ≠ 0) :
    laurentNegQ ℚ (PowerSeries.coeff d (ptCoreSingleParticle gmax gv)) =
      ptCoreDegreeSeries gmax gv d := by
  rw [ptCoreSingleParticle, PowerSeries.coeff_mk, ite_eq_right hd, map_sum, ptCoreDegreeSeries]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
  have hg0 : g ≠ 0 := by omega
  rw [laurentNegQ_smul, ptGenusFactor_def, ite_eq_right hg0, laurentNegQ_smul, map_mul, map_pow,
    map_sub, map_one, laurentNegQ_single, laurentNegQ_single, Int.natAbs_one, pow_one, neg_one_mul]
  have h1q : (1 : LaurentSeries ℚ) - HahnSeries.single 1 (-1 : ℚ) =
      1 + HahnSeries.single 1 (1 : ℚ) := by
    ext m; simp [HahnSeries.coeff_single]
  have habs : (1 - (g : ℤ)).natAbs = g - 1 := by omega
  have h1s : HahnSeries.single (1 - (g : ℤ)) ((-1 : ℚ) ^ (g - 1) * 1) =
      ((-1 : ℚ) ^ (g - 1)) • HahnSeries.single (1 - (g : ℤ)) (1 : ℚ) := by
    ext m; simp [HahnSeries.coeff_smul, HahnSeries.coeff_single]
  rw [h1q, habs, h1s, mul_smul_comm, smul_smul, smul_smul, mul_assoc, ← pow_add,
    show g + 1 + (g - 1) = 2 * g by omega, Even.neg_one_pow ⟨g, two_mul g⟩]
  simp

/-- **Coefficient formula before the plateau (`\eqref{PTbefore}`, `DTgrowthpap_v1.tex:2765`)**:
`[q^m] Z_{≥ 1}^{(d)}(q) = S_1(d, m)`. -/
theorem coeff_ptCoreDegreeSeries_eq_ptShellSum (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) :
    (ptCoreDegreeSeries gmax gv d).coeff m = (ptShellSum 1 gmax gv d m : ℚ) := by
  rw [ptCoreDegreeSeries, HahnSeries.coeff_sum, ptShellSum_def, Int.cast_sum,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (gmax d))]
  have h0 : (if (m.natAbs : ℤ) + 1 ≤ ((0 : ℕ) : ℤ) then
      gv d 0 * (Nat.choose (Int.toNat (2 * (((0 : ℕ) : ℤ) - 1)))
        (Int.toNat (((0 : ℕ) : ℤ) - 1 - m)) : ℤ) else 0 : ℤ) = 0 :=
    ite_eq_right (by omega)
  rw [h0, Int.cast_zero, zero_add,
    show Finset.Ico 1 (gmax d + 1) = Finset.Icc 1 (gmax d) by
      ext g; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_mul_single, mul_one, smul_eq_mul]
  have hpow : (1 + HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (2 * g - 2) =
      ∑ j ∈ Finset.range (2 * g - 2 + 1),
        HahnSeries.single (j : ℤ) (Nat.choose (2 * g - 2) j : ℚ) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one,
      ← HahnSeries.single_zero_natCast, HahnSeries.single_mul_single, add_zero, one_mul]
  rw [hpow, HahnSeries.coeff_sum]
  by_cases hcond : (m.natAbs : ℤ) + 1 ≤ (g : ℤ)
  · rw [ite_eq_left hcond, Int.cast_mul, Int.cast_natCast]
    congr 1
    set j : ℕ := (m - (1 - (g : ℤ))).toNat
    have hj_le : j ≤ 2 * g - 2 := by omega
    have hj_eq : m - (1 - (g : ℤ)) = (j : ℤ) := by omega
    rw [Finset.sum_eq_single j]
    · rw [hj_eq, HahnSeries.coeff_single_same]
      congr 1
      rw [← Nat.choose_symm hj_le]
      congr 1 <;> omega
    · intro i _ hij
      exact HahnSeries.coeff_single_of_ne (by omega)
    · exact fun hj_not ↦ absurd (Finset.mem_range.mpr (by omega)) hj_not
  · rw [ite_eq_right hcond, Int.cast_zero]
    suffices hzero : ∑ i ∈ Finset.range (2 * g - 2 + 1),
        (HahnSeries.single (i : ℤ) (Nat.choose (2 * g - 2) i : ℚ)).coeff (m - (1 - (g : ℤ))) = 0 by
      rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact HahnSeries.coeff_single_of_ne (by omega)

private lemma powerSeries_pow_ge_two_eq_zero {B : ℕ → ℤ} (hB0 : B 0 = 0)
    (hB_add : ∀ d₁ d₂, B (d₁ + d₂) ≤ B d₁ + B d₂)
    {H : PowerSeries (LaurentSeries ℚ)} (hH0 : PowerSeries.constantCoeff H = 0)
    (hHB : ∀ d₁ m₁, m₁ < B d₁ → (PowerSeries.coeff d₁ H).coeff m₁ = 0)
    {d : ℕ} {m : ℤ}
    (hsplit : ∀ d₁ d₂, 0 < d₁ → 0 < d₂ → d₁ + d₂ = d → m < B d₁ + B d₂)
    {r : ℕ} (hr : 2 ≤ r) :
    (PowerSeries.coeff d (H ^ r)).coeff m = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 2 + s = (s + 1) + 1 by omega, pow_succ, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  rcases eq_or_ne pq.1 0 with hp1 | hp1
  · have hc0 : PowerSeries.coeff 0 (H ^ (s + 1)) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hH0, zero_pow (Nat.succ_ne_zero s)]
    rw [hp1, hc0, zero_mul, HahnSeries.coeff_zero]
  · rcases eq_or_ne pq.2 0 with hp2 | hp2
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hH0, mul_zero, HahnSeries.coeff_zero]
    · exact laurent_mul_eq_zero_of_lt
        (powerSeries_pow_lowerBound hB0 hB_add hHB (s + 1) pq.1)
        (hHB pq.2) (hsplit pq.1 pq.2 (Nat.pos_of_ne_zero hp1) (Nat.pos_of_ne_zero hp2) hpq)

/-- **Exact linearity near the Castelnuovo bound (`DTgrowthpap_v1.tex:2769–2771`)**: for `m ≤ 0`
strictly below every multi-curve threshold `m_min(d₁) + m_min(d₂)` (`d₁ + d₂ = d`, `d₁, d₂ > 0`),
`PT(d, m) = S_1(d, m)` holds identically without approximation. -/
theorem ptInvariant_eq_ptShellSum_of_below_splittings {kappa d : ℕ} (hk : 0 < kappa) (hd : 0 < d)
    (gv : ℕ → ℕ → ℤ) {m : ℤ} (hm0 : m ≤ 0)
    (hsplit : ∀ d₁ d₂, 0 < d₁ → 0 < d₂ → d₁ + d₂ = d →
      m < ptMinD0Charge kappa d₁ + ptMinD0Charge kappa d₂) :
    ptInvariant (castelnuovoMaxGenus kappa) gv d m =
      (ptShellSum 1 (castelnuovoMaxGenus kappa) gv d m : ℚ) := by
  have hB0 : ptMinD0Charge kappa 0 = 0 := by simp [ptMinD0Charge_def]
  have hH0 : PowerSeries.constantCoeff
      (PowerSeries.plethysticDivisorTransform (laurentAdams ℚ)
        (ptSingleParticle (castelnuovoMaxGenus kappa) gv)) = 0 :=
    PowerSeries.constantCoeff_plethysticDivisorTransform _ _
  have hH_ge2 : ∀ r ≥ 2,
      (PowerSeries.coeff d
        ((PowerSeries.plethysticDivisorTransform (laurentAdams ℚ)
          (ptSingleParticle (castelnuovoMaxGenus kappa) gv)) ^ r)).coeff m = 0 :=
    fun _ hr ↦ powerSeries_pow_ge_two_eq_zero hB0 (ptMinD0Charge_add_le hk) hH0
      (fun d₁ _ hm₁ ↦ plethysticDivisor_lowerBound hk gv d₁ hm₁) hsplit hr
  have hd1 : (PowerSeries.coeff d
      (PowerSeries.plethysticDivisorTransform (laurentAdams ℚ)
        (ptSingleParticle (castelnuovoMaxGenus kappa) gv))).coeff m =
      (PowerSeries.coeff d (ptSingleParticle (castelnuovoMaxGenus kappa) gv)).coeff m := by
    rw [PowerSeries.coeff_plethysticDivisorTransform, ite_eq_right hd.ne', HahnSeries.coeff_sum,
      Finset.sum_eq_single 1]
    · simp
    · intro k hkd hk1
      have hk_pos : 0 < k := Nat.pos_of_mem_divisors hkd
      have hk_dvd : k ∣ d := Nat.dvd_of_mem_divisors hkd
      have hdk_pos : 0 < d / k := Nat.div_pos (Nat.le_of_dvd hd hk_dvd) hk_pos
      rw [algebraMap_laurent_mul_eq_smul, HahnSeries.coeff_smul, coeff_laurentAdams hk_pos]
      split_ifs with hkm
      · obtain ⟨q, rfl⟩ := hkm
        have hk_ne : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        rw [Int.mul_ediv_cancel_left q hk_ne]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
        have hsum_d : d / (2 + j) + (j + 1) * (d / (2 + j)) = d := by
          have := Nat.mul_div_cancel' hk_dvd; linarith
        have hsp := hsplit (d / (2 + j)) ((j + 1) * (d / (2 + j))) hdk_pos
          (mul_pos (Nat.succ_pos j) hdk_pos) hsum_d
        have hmul_le := ptMinD0Charge_mul_le hk (Nat.succ_pos j) (d / (2 + j))
        have hlt_k : ((2 + j : ℕ) : ℤ) * q <
            ((2 + j : ℕ) : ℤ) * ptMinD0Charge kappa (d / (2 + j)) := by
          push_cast at hsp hmul_le ⊢; linarith
        have hq_lt : q < ptMinD0Charge kappa (d / (2 + j)) :=
          (mul_lt_mul_iff_of_pos_left (Nat.cast_pos.mpr hk_pos)).mp hlt_k
        rw [singleParticle_lowerBound kappa gv _ hq_lt, smul_zero]
      · rw [smul_zero]
    · exact fun h1_not ↦ absurd (Nat.one_mem_divisors.mpr hd.ne') h1_not
  have hH1_eq : (laurentNegQ ℚ
      (PowerSeries.coeff d
        (PowerSeries.plethysticDivisorTransform (laurentAdams ℚ)
          (ptSingleParticle (castelnuovoMaxGenus kappa) gv)))).coeff m =
      (ptShellSum 1 (castelnuovoMaxGenus kappa) gv d m : ℚ) := by
    rw [coeff_laurentNegQ, hd1, ← coeff_laurentNegQ, ptSingleParticle_eq_halo_add_core, map_add,
      map_add, laurentNegQ_coeff_ptCoreSingleParticle_eq_ptCoreDegreeSeries _ gv hd.ne',
      HahnSeries.coeff_add, coeff_ptCoreDegreeSeries_eq_ptShellSum]
    have hhalo0 : (laurentNegQ ℚ (PowerSeries.coeff d (ptHaloSingleParticle gv))).coeff m = 0 := by
      rw [coeff_laurentNegQ, ptHaloSingleParticle, PowerSeries.coeff_mk, ite_eq_right hd.ne',
        HahnSeries.coeff_smul, coeff_ptGenusFactor_eq_zero_of_lt (by omega), smul_zero, mul_zero]
    rw [hhalo0, zero_add]
  rw [ptInvariant, ptPartitionSeries, PowerSeries.coeff_map, PowerSeries.plethysticExpWith_def,
    PowerSeries.coeff_subst_eq_sum_range _ hH0, map_sum, HahnSeries.coeff_sum]
  rw [Finset.sum_eq_single 1]
  · rw [PowerSeries.coeff_exp, Nat.factorial_one, Nat.cast_one, div_one, map_one, pow_one,
      smul_eq_mul, one_mul, hH1_eq]
  · intro r _ hr1
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [PowerSeries.coeff_one, hd.ne']
    · rw [PowerSeries.coeff_exp, smul_eq_mul, algebraMap_laurent_mul_eq_smul, laurentNegQ_smul,
        HahnSeries.coeff_smul, coeff_laurentNegQ, hH_ge2 r (by omega), mul_zero, smul_zero]
  · intro h1_not
    exact absurd (Finset.mem_range.mpr (by omega : 1 < d + 1)) h1_not

/-- At degree `d = 1`, `PT(1, m) = S_1(1, m)` holds identically for every `m ≤ 0`. -/
theorem ptInvariant_one_eq_ptShellSum_of_nonpos {kappa : ℕ} (hk : 0 < kappa)
    (gv : ℕ → ℕ → ℤ) {m : ℤ} (hm0 : m ≤ 0) :
    ptInvariant (castelnuovoMaxGenus kappa) gv 1 m =
      (ptShellSum 1 (castelnuovoMaxGenus kappa) gv 1 m : ℚ) :=
  ptInvariant_eq_ptShellSum_of_below_splittings hk zero_lt_one gv hm0
    (fun _ _ hd1 hd2 hsum ↦ by omega)

/-- Concrete degree-`4` Castelnuovo-edge witness on `X₅` (`κ = 5, d = 4, m_min(4) = -3`):
`PT(4, -3) = S_1(4, -3) = GV_4^{(4)}`. -/
theorem X5_ptInvariant_four_neg_three_eq_ptShellSum (gv : ℕ → ℕ → ℤ) :
    ptInvariant (castelnuovoMaxGenus X5.kappaNat) gv 4 (-3) =
      (ptShellSum 1 (castelnuovoMaxGenus X5.kappaNat) gv 4 (-3) : ℚ) ∧
    ptShellSum 1 (castelnuovoMaxGenus X5.kappaNat) gv 4 (-3) = gv 4 4 := by
  refine ⟨ptInvariant_eq_ptShellSum_of_below_splittings X5.kappaNat_pos (by decide) gv (by decide)
    ?_, ?_⟩
  · intro d₁ d₂ hd1 hd2 hsum
    have hcases : (d₁ = 1 ∧ d₂ = 3) ∨ (d₁ = 2 ∧ d₂ = 2) ∨ (d₁ = 3 ∧ d₂ = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have hgmax : castelnuovoMaxGenus X5.kappaNat 4 = 4 := by decide
    rw [ptShellSum_def, hgmax]
    simp [Finset.sum_range_succ]

/-- Exact shell representation `Ω_{5D}(d, m) = S_{-1}(d, m)` (`\eqref{OmS}`,
`DTgrowthpap_v1.tex:2793`). -/
theorem omega5D_eq_ptShellSum_neg_one (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) :
    omega5D gmax gv d m = ptShellSum (-1) gmax gv d m := rfl

/-- Spin-inversion symmetry `S_ℓ(d, -m) = S_ℓ(d, m)` for every shell index `ℓ : ℤ`. -/
theorem ptShellSum_neg_eq (l : ℤ) (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) :
    ptShellSum l gmax gv d (-m) = ptShellSum l gmax gv d m := by
  rw [ptShellSum_def, ptShellSum_def]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Int.natAbs_neg]
  split_ifs with h
  · rw [← Nat.choose_symm (show Int.toNat ((g : ℤ) - l - m) ≤
        Int.toNat (2 * ((g : ℤ) - l)) by omega),
      show Int.toNat (2 * ((g : ℤ) - l)) - Int.toNat ((g : ℤ) - l - m) =
        Int.toNat ((g : ℤ) - l - -m) by omega]
  · rfl

/-- **Exact degree-`4` polynomial relation between `Ω_{5D}(d, m)` and `S_1(d, m + 2)` summands**
(`\eqref{relSS}`–`\eqref{relOmPT}`, `DTgrowthpap_v1.tex:2800–2813`): for `m ≤ -2`, both shell sums
start at the same genus `g = -m - 1`, and their binomial coefficients satisfy an exact degree-`4`
polynomial identity in `g`. -/
theorem omega5D_ptShellSum_one_shift_poly_eq {g : ℕ} {m : ℤ} (hm : m ≤ -2)
    (hg : -m - 1 ≤ (g : ℤ)) :
    ((g : ℤ) + 1 - m) * ((g : ℤ) - m) * ((g : ℤ) - 1 - m) * ((g : ℤ) - 2 - m) *
        (Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) + 1 - m)) : ℤ) =
      (2 * (g : ℤ) + 2) * (2 * (g : ℤ) + 1) * (2 * (g : ℤ)) * (2 * (g : ℤ) - 1) *
        (Nat.choose (2 * g - 2) (Int.toNat ((g : ℤ) - 3 - m)) : ℤ) := by
  set n : ℕ := 2 * g - 2
  set r : ℕ := Int.toNat ((g : ℤ) - 3 - m)
  have h1 := Nat.add_one_mul_choose_eq n r
  have h2 := Nat.add_one_mul_choose_eq (n + 1) (r + 1)
  have h3 := Nat.add_one_mul_choose_eq (n + 2) (r + 2)
  have h4 := Nat.add_one_mul_choose_eq (n + 3) (r + 3)
  have hnat : (r + 4) * (r + 3) * (r + 2) * (r + 1) * Nat.choose (n + 4) (r + 4) =
      (n + 4) * (n + 3) * (n + 2) * (n + 1) * Nat.choose n r := by
    calc (r + 4) * (r + 3) * (r + 2) * (r + 1) * Nat.choose (n + 4) (r + 4)
        = (r + 3) * (r + 2) * (r + 1) *
            (Nat.choose ((n + 3) + 1) ((r + 3) + 1) * ((r + 3) + 1)) := by ring
      _ = (n + 4) * ((r + 2) * (r + 1) *
            (Nat.choose ((n + 2) + 1) ((r + 2) + 1) * ((r + 2) + 1))) := by rw [← h4]; ring
      _ = (n + 4) * (n + 3) * ((r + 1) *
            (Nat.choose ((n + 1) + 1) ((r + 1) + 1) * ((r + 1) + 1))) := by rw [← h3]; ring
      _ = (n + 4) * (n + 3) * (n + 2) *
            (Nat.choose (n + 1) (r + 1) * (r + 1)) := by rw [← h2]; ring
      _ = (n + 4) * (n + 3) * (n + 2) * (n + 1) * Nat.choose n r := by rw [← h1]; ring
  have hcast := congrArg (Int.ofNat : ℕ → ℤ) hnat
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    at hcast
  rw [show (n : ℤ) = 2 * (g : ℤ) - 2 by omega, show (r : ℤ) = (g : ℤ) - 3 - m by omega] at hcast
  rw [show 2 * g + 2 = n + 4 by omega, show Int.toNat ((g : ℤ) + 1 - m) = r + 4 by omega]
  linear_combination hcast

/-- At the Castelnuovo edge `m = -g_max(d) - 1`, `Ω_{5D}(d, m) = S_1(d, m + 2) = GV_d^{(g_max(d))}`
holds identically (`\eqref{relOmPT}`, `DTgrowthpap_v1.tex:2810`). -/
theorem omega5D_eq_ptShellSum_one_at_edge (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ)
    (hg : 1 ≤ gmax d) :
    omega5D gmax gv d (-((gmax d : ℤ) + 1)) =
      ptShellSum 1 gmax gv d (-((gmax d : ℤ) + 1) + 2) ∧
    omega5D gmax gv d (-((gmax d : ℤ) + 1)) = gv d (gmax d) := by
  have h1 : omega5D gmax gv d (-((gmax d : ℤ) + 1)) = gv d (gmax d) := by
    rw [omega5D_def, ptShellSum_def, Finset.sum_eq_single (gmax d)]
    · have habs : (-((gmax d : ℤ) + 1)).natAbs = gmax d + 1 := by omega
      simp only [habs, Nat.cast_add, Nat.cast_one, add_neg_cancel_right, le_refl, ↓reduceIte]
      rw [show Int.toNat (2 * ((gmax d : ℤ) - (-1))) = 2 * gmax d + 2 by omega,
        show Int.toNat ((gmax d : ℤ) - (-1) - (-((gmax d : ℤ) + 1))) = 2 * gmax d + 2 by omega,
        Nat.choose_self, Nat.cast_one, mul_one]
    · intro g hg_mem hg_ne
      rw [Finset.mem_range] at hg_mem
      exact ite_eq_right (by omega)
    · simp
  have h2 : ptShellSum 1 gmax gv d (-((gmax d : ℤ) + 1) + 2) = gv d (gmax d) := by
    rw [ptShellSum_def, Finset.sum_eq_single (gmax d)]
    · have habs : (-((gmax d : ℤ) + 1) + 2).natAbs = gmax d - 1 := by omega
      simp only [habs, show ((gmax d - 1 : ℕ) : ℤ) + 1 = (gmax d : ℤ) by omega, le_refl,
        ↓reduceIte]
      rw [show Int.toNat (2 * ((gmax d : ℤ) - 1)) = 2 * gmax d - 2 by omega,
        show Int.toNat ((gmax d : ℤ) - 1 - (-((gmax d : ℤ) + 1) + 2)) = 2 * gmax d - 2 by omega,
        Nat.choose_self, Nat.cast_one, mul_one]
    · intro g hg_mem hg_ne
      rw [Finset.mem_range] at hg_mem
      exact ite_eq_right (by omega)
    · simp
  exact ⟨h1.trans h2.symm, h1⟩

/-- Asymptotic equivalence `(binom(2g + 2, k) : ℝ) ~ (binom(2g - 2, k) : ℝ)` as `g → ∞` for every
fixed offset `k = g + 1 + m` from the Castelnuovo edge (`DTgrowthpap_v1.tex:2805`). -/
theorem shell_shift_choose_isEquivalent (k : ℕ) :
    (fun g : ℕ ↦ (Nat.choose (2 * g + 2) k : ℝ)) ~[atTop]
      (fun g : ℕ ↦ (Nat.choose (2 * g - 2) k : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hpoly : ∀ᶠ g : ℕ in atTop,
        (Nat.choose (2 * g + 2) k : ℝ) / (Nat.choose (2 * g - 2) k : ℝ) =
          ((2 + 2 * (g : ℝ)⁻¹) * (2 + 1 * (g : ℝ)⁻¹) * (2 + 0 * (g : ℝ)⁻¹) *
              (2 + (-1 : ℝ) * (g : ℝ)⁻¹)) /
            ((2 + (2 - (k : ℝ)) * (g : ℝ)⁻¹) * (2 + (1 - (k : ℝ)) * (g : ℝ)⁻¹) *
              (2 + (-(k : ℝ)) * (g : ℝ)⁻¹) * (2 + (-1 - (k : ℝ)) * (g : ℝ)⁻¹)) := by
      filter_upwards [Filter.eventually_ge_atTop (k + 2)] with g hg
      set m : ℤ := (k : ℤ) - (g : ℤ) - 1
      have hid := congrArg (Int.cast (R := ℝ))
        (omega5D_ptShellSum_one_shift_poly_eq (g := g) (m := m) (by omega) (by omega))
      have hch1 : Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) + 1 - m)) =
          Nat.choose (2 * g + 2) k := by
        rw [← Nat.choose_symm (by omega)]; congr 1; omega
      have hch2 : Nat.choose (2 * g - 2) (Int.toNat ((g : ℤ) - 3 - m)) =
          Nat.choose (2 * g - 2) k := by
        rw [← Nat.choose_symm (by omega)]; congr 1; omega
      rw [hch1, hch2] at hid
      push_cast [m] at hid
      have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have hgk : (k : ℝ) + 2 ≤ (g : ℝ) := by exact_mod_cast hg
      have hpos_ch : (0 : ℝ) < (Nat.choose (2 * g - 2) k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hd1 : 0 < 2 * (g : ℝ) + 2 - k := by linarith
      have hd2 : 0 < 2 * (g : ℝ) + 1 - k := by linarith
      have hd3 : 0 < 2 * (g : ℝ) - k := by linarith
      have hd4 : 0 < 2 * (g : ℝ) - 1 - k := by linarith
      have hden_pos : 0 < (2 * (g : ℝ) + 2 - k) * (2 * (g : ℝ) + 1 - k) *
          (2 * (g : ℝ) - k) * (2 * (g : ℝ) - 1 - k) :=
        mul_pos (mul_pos (mul_pos hd1 hd2) hd3) hd4
      have hrat1 : (Nat.choose (2 * g + 2) k : ℝ) / (Nat.choose (2 * g - 2) k : ℝ) =
          ((2 * (g : ℝ) + 2) * (2 * (g : ℝ) + 1) * (2 * (g : ℝ)) * (2 * (g : ℝ) - 1)) /
            ((2 * (g : ℝ) + 2 - k) * (2 * (g : ℝ) + 1 - k) *
              (2 * (g : ℝ) - k) * (2 * (g : ℝ) - 1 - k)) := by
        rw [div_eq_div_iff hpos_ch.ne' hden_pos.ne']
        linear_combination hid
      rw [hrat1]
      have hnum_eq : (2 * (g : ℝ) + 2) * (2 * (g : ℝ) + 1) * (2 * (g : ℝ)) * (2 * (g : ℝ) - 1) =
          (g : ℝ) ^ 4 * ((2 + 2 * (g : ℝ)⁻¹) * (2 + 1 * (g : ℝ)⁻¹) * (2 + 0 * (g : ℝ)⁻¹) *
            (2 + (-1 : ℝ) * (g : ℝ)⁻¹)) := by
        field_simp [hg_pos.ne']; ring
      have hden_eq : (2 * (g : ℝ) + 2 - k) * (2 * (g : ℝ) + 1 - k) *
          (2 * (g : ℝ) - k) * (2 * (g : ℝ) - 1 - k) =
          (g : ℝ) ^ 4 * ((2 + (2 - (k : ℝ)) * (g : ℝ)⁻¹) * (2 + (1 - (k : ℝ)) * (g : ℝ)⁻¹) *
            (2 + (-(k : ℝ)) * (g : ℝ)⁻¹) * (2 + (-1 - (k : ℝ)) * (g : ℝ)⁻¹)) := by
        field_simp [hg_pos.ne']; ring
      rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (pow_ne_zero 4 hg_pos.ne')]
    refine Tendsto.congr' (EventuallyEq.symm hpoly) ?_
    have hinv : Tendsto (fun g : ℕ ↦ (g : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hfactor : ∀ c : ℝ, Tendsto (fun g : ℕ ↦ 2 + c * (g : ℝ)⁻¹) atTop (𝓝 2) := fun c ↦ by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have hnum := (((hfactor 2).mul (hfactor 1)).mul (hfactor 0)).mul (hfactor (-1))
    have hden := (((hfactor (2 - k)).mul (hfactor (1 - k))).mul (hfactor (-k))).mul
      (hfactor (-1 - k))
    have hlim := hnum.div hden (by norm_num)
    rw [div_self (by norm_num)] at hlim
    exact hlim.congr fun _ ↦ rfl
  · filter_upwards [Filter.eventually_ge_atTop (k + 2)] with g hg
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

end BeforePlateau

/-! ### 4. The PT/MSW Relation (`\eqref{PT0}`–`\eqref{PT1}`) -/

section PTMSW

/-- Exact integer divisor Euler characteristic `χ_𝒟 = (2κ + c₂) / 12` (`r = 1` in
`\eqref{2850}`). -/
@[expose] def HypergeometricCYModel.divisorEulerInt (M : HypergeometricCYModel) : ℤ :=
  (2 * M.kappa + M.c2) / 12

/-- `(M.divisorEulerInt : ℚ) = κ / 6 + c₂ / 12` for every `M : HypergeometricCYModel`. -/
theorem HypergeometricCYModel.coe_divisorEulerInt (M : HypergeometricCYModel) :
    (M.divisorEulerInt : ℚ) = (M.kappa : ℚ) / 6 + (M.c2 : ℚ) / 12 := by
  obtain ⟨m, hm, _⟩ := M.existsUnique_int_divisorEuler 1
  rw [M.divisorEuler_apply] at hm
  have h12 : 2 * M.kappa + M.c2 = 12 * m := by
    have hq : ((2 * M.kappa + M.c2 : ℤ) : ℚ) = ((12 * m : ℤ) : ℚ) := by
      push_cast; linear_combination -12 * hm
    exact Int.cast_injective hq
  rw [HypergeometricCYModel.divisorEulerInt, h12,
    Int.mul_ediv_cancel_left m (by norm_num : (12 : ℤ) ≠ 0), hm]
  ring

/-- Wall-crossing Dirac pairing `χ(d', m') = m - m' + d + d' - χ_𝒟` (`\eqref{2850}`). -/
@[expose] def ptMSWEuler (M : HypergeometricCYModel) (d m d' m' : ℤ) : ℤ :=
  m - m' + d + d' - M.divisorEulerInt

/-- Shifted rank-`1` MSW D0-brane charge
`q̂'_0 = m' - m - (d' - d)² / (2κ) - (d + d') / 2 + (κ + c₂) / 24` (`\eqref{2853}`). -/
@[expose] noncomputable def ptMSWQHat0 (M : HypergeometricCYModel) (d m d' m' : ℤ) : ℝ :=
  (m' - m : ℝ) - (d' - d : ℝ) ^ 2 / (2 * (M.kappa : ℝ)) - (d + d' : ℝ) / 2 +
    ((M.kappa : ℝ) + (M.c2 : ℝ)) / 24

/-- At `(d', m') = (0, 0)`, `ptMSWQHat0` coincides identically with `blackRingQHat0` at `r = 1`
(`\eqref{Sbr}` vs `\eqref{2853}`). -/
theorem ptMSWQHat0_zero_eq_blackRingQHat0 (M : HypergeometricCYModel) (d m : ℤ) :
    ptMSWQHat0 M d m 0 0 = blackRingQHat0 (M.kappa : ℝ) (M.c2 : ℝ) 1 (d : ℝ) (m : ℝ) := by
  rw [ptMSWQHat0, blackRingQHat0_def]
  have hk0 : (M.kappa : ℝ) ≠ 0 := Int.cast_ne_zero.mpr M.kappa_pos.ne'
  push_cast
  field_simp
  ring

/-- Recursive PT/MSW wall-crossing sum `\eqref{PT0}` (`DTgrowthpap_v1.tex:2843`) over a finite
chamber index set `S ⊆ ℕ × ℤ`. -/
@[expose] noncomputable def ptMSWRecursiveSum (M : HypergeometricCYModel)
    (pt : ℕ → ℤ → ℚ) (msw1 : ℕ → ℝ → ℚ) (S : Finset (ℕ × ℤ)) (d : ℕ) (m : ℤ) : ℚ :=
  ∑ p ∈ S,
    ((-1 : ℚ) ^ (ptMSWEuler M d m p.1 p.2).natAbs) * (ptMSWEuler M d m p.1 p.2 : ℚ) *
      pt p.1 p.2 * msw1 (d - p.1) (ptMSWQHat0 M d m p.1 p.2)

/-- Optimal single-term PT/MSW approximation
`PT_1(d, m) = (-1)^{m + d - χ_𝒟} (m + d - χ_𝒟) Ω_{1, d}(q̂_0)` (`\eqref{PT1}`,
`DTgrowthpap_v1.tex:2866`). -/
@[expose] noncomputable def ptMSW1 (M : HypergeometricCYModel) (msw1 : ℕ → ℝ → ℚ)
    (d : ℕ) (m : ℤ) : ℚ :=
  let chi := m + (d : ℤ) - M.divisorEulerInt
  ((-1 : ℚ) ^ chi.natAbs) * (chi : ℚ) *
    msw1 d (blackRingQHat0 (M.kappa : ℝ) (M.c2 : ℝ) 1 (d : ℝ) (m : ℝ))

/-- **Reduction of `\eqref{PT0}` to `\eqref{PT1}` (`DTgrowthpap_v1.tex:2861–2866`)**: when the
contributing chamber set is `S = {(0, 0)}`, `PT(0, 0) = 1` reduces `ptMSWRecursiveSum` to
`ptMSW1`. -/
theorem ptMSWRecursiveSum_singleton_zero_eq_ptMSW1 (M : HypergeometricCYModel)
    (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (msw1 : ℕ → ℝ → ℚ) (d : ℕ) (m : ℤ) :
    ptMSWRecursiveSum M (ptInvariant gmax gv) msw1 {(0, 0)} d m = ptMSW1 M msw1 d m := by
  rw [ptMSWRecursiveSum, Finset.sum_singleton]
  dsimp only
  rw [ptInvariant_zero, ite_eq_left rfl, mul_one, Nat.sub_zero, Nat.cast_zero,
    ptMSWQHat0_zero_eq_blackRingQHat0, ptMSW1]
  simp [ptMSWEuler]

end PTMSW

end Papers.arxiv_2605_19552
