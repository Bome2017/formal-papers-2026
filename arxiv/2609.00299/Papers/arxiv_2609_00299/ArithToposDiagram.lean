module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2609_00299.PrimeSpectrumZ
public import Mathlib.Algebra.Order.Hom.Monoid

import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring

/-!
# Arithmetic Topos, Picard Monoid, and Extended Jacobian Diagrams

This module formalizes the Section 1 arithmetic-topos and adelic Picard/Jacobian diagrams of
Alain Connes and Caterina Consani, *The Absolute Twistor Line and the Geometry of
$\overline{\mathrm{Spec}\,\mathbf{Z}}$*, building directly on
`Papers.arxiv_2609_00299.PrimeSpectrumZ`.

Specifically, we construct the $p$-adic localization subgroups $\mathbb{Z}[1/p] \subseteq
\mathbb{Q}$ (`zInvP`) and prove their $p$-divisibility separation, model the Picard monoid
$\mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$ (`PicSpecZ`) via isomorphism classes of nontrivial
rank-one additive subgroups of $\mathbb{Q}$ (`RankOneSubgroup`), formalize oriented rank-one
groups (`OrderedRankOne`) with the orientation-reversing isomorphism $x \mapsto -x$ and the points
of the arithmetic topos $\widehat{\mathbb{N}^\times_0}$ (`ArithToposPoint`), establish the
bijection $\mathrm{Pts}(\widehat{\mathbb{N}^\times}) \simeq \mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$
and the commutative triangle, and construct the Jacobian decomposition
(`JacSpecZBar`, Eq. (2), `CC.tex:196`) and extended commutative diagram (`extArithTheta`,
`jacTheta`, `extArithKappa`) over `GlobalCurveSpace`.

## Main declarations

- `Papers.arxiv_2609_00299.zInvP`, `Papers.arxiv_2609_00299.zInvPZeroEquivInt`,
  `Papers.arxiv_2609_00299.mem_zInvPNonneg_iff_mem_zInvP_and_nonneg`,
  `Papers.arxiv_2609_00299.zInvP_ne_bot`, `Papers.arxiv_2609_00299.zInvP_divisible`,
  `Papers.arxiv_2609_00299.zInvP_not_addEquiv_zero`, and
  `Papers.arxiv_2609_00299.zInvP_addEquiv_iff`: the additive subgroups $\mathbb{Z}[1/p] \subseteq
  \mathbb{Q}$, their link to `zInvPNonneg`, and prime-divisibility separation.
- `Papers.arxiv_2609_00299.RankOneSubgroup`,
  `Papers.arxiv_2609_00299.rankOneSubgroup_isAddTorsionFree`,
  `Papers.arxiv_2609_00299.rankOneSubgroup_commensurable`, `Papers.arxiv_2609_00299.PicSpecZ`,
  `Papers.arxiv_2609_00299.picInt`, `Papers.arxiv_2609_00299.picZInvP`,
  `Papers.arxiv_2609_00299.picZInvP_ne_picInt`, and `Papers.arxiv_2609_00299.picZInvP_inj`:
  rank-one torsion-free subgroups of $\mathbb{Q}$ and the Picard monoid
  $\mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$.
- `Papers.arxiv_2609_00299.OrderedRankOne`, `Papers.arxiv_2609_00299.OrderedRankOneElem`,
  `Papers.arxiv_2609_00299.OrderedRankOne.negOrderIso`,
  `Papers.arxiv_2609_00299.ArithToposPoint`, `Papers.arxiv_2609_00299.basePointZero`,
  `Papers.arxiv_2609_00299.orderedRankOnePoint`,
  `Papers.arxiv_2609_00299.orderedRankOneQuotientEquivPicSpecZ`,
  `Papers.arxiv_2609_00299.zInvPOrderedPoint`,
  `Papers.arxiv_2609_00299.zInvPOrderedPoint_ne_basePointZero`,
  `Papers.arxiv_2609_00299.zInvPOrderedPoint_inj`, and
  `Papers.arxiv_2609_00299.linearOrder_rankOneSubgroup_eq_standard_or_reversed`: ordered
  rank-one groups, classification of translation-invariant linear orders on `RankOneSubgroup`,
  points of $\widehat{\mathbb{N}^\times_0}$, and the canonical bijection
  $\mathrm{Pts}(\widehat{\mathbb{N}^\times}) \simeq \mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$.
- `Papers.arxiv_2609_00299.arithTheta`, `Papers.arxiv_2609_00299.picardTheta`,
  `Papers.arxiv_2609_00299.arithKappa`, `Papers.arxiv_2609_00299.arithKappa_comp_arithTheta`,
  `Papers.arxiv_2609_00299.arithTheta_injective`, and
  `Papers.arxiv_2609_00299.picardTheta_injective`: the affine diagram.
- `Papers.arxiv_2609_00299.JacSpecZBar`, `Papers.arxiv_2609_00299.ExtendedArithToposPoint`,
  `Papers.arxiv_2609_00299.arithToposSection`, `Papers.arxiv_2609_00299.picardSection`,
  `Papers.arxiv_2609_00299.extArithTheta`, `Papers.arxiv_2609_00299.jacTheta`,
  `Papers.arxiv_2609_00299.extArithKappa`,
  `Papers.arxiv_2609_00299.extArithKappa_comp_extArithTheta`,
  `Papers.arxiv_2609_00299.jacTheta_injective`, and section-compatibility lemmas: the Jacobian
  decomposition and extended global curve diagram.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`):
- Section 1 (Eq. (1), `CC.tex:154-170`): `Papers.arxiv_2609_00299.zInvP`,
  `Papers.arxiv_2609_00299.RankOneSubgroup`, `Papers.arxiv_2609_00299.PicSpecZ`,
  `Papers.arxiv_2609_00299.OrderedRankOne`, `Papers.arxiv_2609_00299.ArithToposPoint`,
  `Papers.arxiv_2609_00299.orderedRankOneQuotientEquivPicSpecZ`,
  `Papers.arxiv_2609_00299.arithTheta`, `Papers.arxiv_2609_00299.picardTheta`,
  `Papers.arxiv_2609_00299.arithKappa`, `Papers.arxiv_2609_00299.arithKappa_comp_arithTheta`.
- Section 1 (Eq. (2) and Eq. (3), `CC.tex:172-247`):
  `Papers.arxiv_2609_00299.JacSpecZBar`, `Papers.arxiv_2609_00299.OrderedRankOne.negOrderIso`,
  `Papers.arxiv_2609_00299.linearOrder_rankOneSubgroup_eq_standard_or_reversed`.
- Section 1 (extended diagram, lines 261–310): `Papers.arxiv_2609_00299.ExtendedArithToposPoint`,
  `Papers.arxiv_2609_00299.arithToposSection`, `Papers.arxiv_2609_00299.picardSection`,
  `Papers.arxiv_2609_00299.extArithTheta`, `Papers.arxiv_2609_00299.jacTheta`,
  `Papers.arxiv_2609_00299.extArithKappa`,
  `Papers.arxiv_2609_00299.extArithKappa_comp_extArithTheta`,
  `Papers.arxiv_2609_00299.jacTheta_injective`,
  `Papers.arxiv_2609_00299.extArithTheta_comp_toFin`,
  `Papers.arxiv_2609_00299.jacTheta_comp_toFin`,
  `Papers.arxiv_2609_00299.extArithKappa_comp_arithToposSection`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory Set

/-! ### 1. Additive localization subgroups $\mathbb{Z}[1/p] \subseteq \mathbb{Q}$ -/

/-- The additive subgroup $\mathbb{Z}[1/p] \subseteq \mathbb{Q}$ of rational numbers with
powers of $p$ in the denominator, defined multiplication-first so that at $p = 0$ it evaluates
cleanly to $\mathbb{Z} \subseteq \mathbb{Q}$. -/
@[expose] def zInvP (p : ℕ) : AddSubgroup ℚ where
  carrier := {q : ℚ | ∃ a : ℤ, ∃ k : ℕ, (p : ℚ) ^ k ≠ 0 ∧ q * (p : ℚ) ^ k = (a : ℚ)}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro q₁ q₂ ⟨a₁, k₁, hp₁, hq₁⟩ ⟨a₂, k₂, hp₂, hq₂⟩
    refine ⟨a₁ * (p : ℤ) ^ k₂ + a₂ * (p : ℤ) ^ k₁, k₁ + k₂, ?_, ?_⟩
    · rw [pow_add]
      exact mul_ne_zero hp₁ hp₂
    · push_cast
      calc
        (q₁ + q₂) * (p : ℚ) ^ (k₁ + k₂)
            = (q₁ * (p : ℚ) ^ k₁) * (p : ℚ) ^ k₂ + (q₂ * (p : ℚ) ^ k₂) * (p : ℚ) ^ k₁ := by
              rw [pow_add]; ring
        _ = (a₁ : ℚ) * (p : ℚ) ^ k₂ + (a₂ : ℚ) * (p : ℚ) ^ k₁ := by rw [hq₁, hq₂]
  neg_mem' := by
    rintro q ⟨a, k, hpk, hq⟩
    refine ⟨-a, k, hpk, ?_⟩
    push_cast
    rw [← hq, neg_mul]

/-- Unfolding identity for the underlying set of `zInvP`. -/
theorem zInvP_def (p : ℕ) :
    (zInvP p : Set ℚ) = {q : ℚ | ∃ a : ℤ, ∃ k : ℕ, (p : ℚ) ^ k ≠ 0 ∧ q * (p : ℚ) ^ k = (a : ℚ)} :=
  rfl

/-- Membership characterization for `zInvP`. -/
theorem mem_zInvP_iff (p : ℕ) (q : ℚ) :
    q ∈ zInvP p ↔ ∃ a : ℤ, ∃ k : ℕ, (p : ℚ) ^ k ≠ 0 ∧ q * (p : ℚ) ^ k = (a : ℚ) :=
  Iff.rfl

/-- At $p = 0$, `zInvP 0` coincides with the integers $\mathbb{Z} \subseteq \mathbb{Q}$. -/
@[simp, grind =]
theorem mem_zInvP_zero_iff {q : ℚ} :
    q ∈ zInvP 0 ↔ ∃ a : ℤ, q = (a : ℚ) := by
  rw [mem_zInvP_iff]
  refine ⟨fun ⟨a, k, hk, hq⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨a, 0, by simp, by simp [ha]⟩⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨a, by simpa using hq⟩
  · exact False.elim (hk (by simp [zero_pow hk0]))

/-- Explicit additive group isomorphism `zInvP 0 ≃+ ℤ`. -/
@[expose] def zInvPZeroEquivInt : zInvP 0 ≃+ ℤ where
  toFun x := x.1.num
  invFun a := ⟨(a : ℚ), mem_zInvP_zero_iff.2 ⟨a, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨a, ha⟩ := mem_zInvP_zero_iff.1 x.2
    simp [ha]
  right_inv a := by simp
  map_add' x y := by
    obtain ⟨a, ha⟩ := mem_zInvP_zero_iff.1 x.2
    obtain ⟨b, hb⟩ := mem_zInvP_zero_iff.1 y.2
    change (x.1 + y.1).num = x.1.num + y.1.num
    rw [ha, hb, ← Int.cast_add, Rat.num_intCast, Rat.num_intCast, Rat.num_intCast]

@[simp]
theorem zInvPZeroEquivInt_apply (x : zInvP 0) :
    zInvPZeroEquivInt x = x.1.num :=
  rfl

@[simp]
theorem zInvPZeroEquivInt_symm_apply (a : ℤ) :
    (zInvPZeroEquivInt.symm a : ℚ) = (a : ℚ) :=
  rfl

/-- For every nonzero natural number $p \neq 0$, `zInvP p` consists precisely of all rational
numbers of the form $a / p^k$ with $a \in \mathbb{Z}$ and $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem mem_zInvP_iff_of_ne_zero {p : ℕ} (hp : p ≠ 0) {q : ℚ} :
    q ∈ zInvP p ↔ ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (p : ℚ) ^ k := by
  rw [mem_zInvP_iff]
  refine ⟨fun ⟨a, k, hpk, hq⟩ ↦ ⟨a, k, (eq_div_iff hpk).2 hq⟩, fun ⟨a, k, hq⟩ ↦ ?_⟩
  have hpk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 hp)
  exact ⟨a, k, hpk, (eq_div_iff hpk).1 hq⟩

/-- For every prime $p$, `zInvP p` consists precisely of all rational numbers $a / p^k$ with
$a \in \mathbb{Z}$ and $k \in \mathbb{N}$. -/
theorem mem_zInvP_iff_of_prime {p : ℕ} (hp : p.Prime) {q : ℚ} :
    q ∈ zInvP p ↔ ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (p : ℚ) ^ k :=
  mem_zInvP_iff_of_ne_zero hp.ne_zero

/-- The non-negative submonoid `zInvPNonneg p` consists precisely of the non-negative elements of
`zInvP p`, uniformly for every $p \in \mathbb{N}$ (including $p = 0$). -/
theorem mem_zInvPNonneg_iff_mem_zInvP_and_nonneg (p : ℕ) (q : ℚ) :
    q ∈ zInvPNonneg p ↔ q ∈ zInvP p ∧ 0 ≤ q := by
  constructor
  · intro hq
    refine ⟨?_, nonneg_of_mem_zInvPNonneg hq⟩
    obtain ⟨a, k, hpk, heq⟩ := (mem_zInvPNonneg_iff p q).1 hq
    exact ⟨(a : ℤ), k, hpk, by simpa using heq⟩
  · rintro ⟨⟨a, k, hpk, heq⟩, hnonneg⟩
    have hpk_nonneg : 0 ≤ (p : ℚ) ^ k := pow_nonneg (Nat.cast_nonneg p) k
    have ha_nonneg : (0 : ℤ) ≤ a := by
      have ha_q : (0 : ℚ) ≤ (a : ℚ) := by
        rw [← heq]
        exact mul_nonneg hnonneg hpk_nonneg
      exact_mod_cast ha_q
    refine (mem_zInvPNonneg_iff p q).2 ⟨a.toNat, k, hpk, ?_⟩
    have hcast : ((a.toNat : ℤ) : ℚ) = (a : ℚ) :=
      congrArg Int.cast (Int.toNat_of_nonneg ha_nonneg)
    rw [heq, ← hcast, Int.cast_natCast]

/-- The rational number $1$ belongs to `zInvP p` for every $p \in \mathbb{N}$. -/
theorem one_mem_zInvP (p : ℕ) : (1 : ℚ) ∈ zInvP p :=
  ⟨1, 0, by simp, by simp⟩

/-- Every localization subgroup `zInvP p` is nontrivial. -/
theorem zInvP_ne_bot (p : ℕ) : zInvP p ≠ ⊥ := by
  intro hbot
  have hmem : (1 : ℚ) ∈ (⊥ : AddSubgroup ℚ) := hbot ▸ one_mem_zInvP p
  rw [AddSubgroup.mem_bot] at hmem
  exact one_ne_zero hmem

/-- For every prime $p$, `zInvP p` is $p$-divisible: every $x \in \mathbb{Z}[1/p]$ admits
$y \in \mathbb{Z}[1/p]$ with $p \cdot y = x$. -/
theorem zInvP_divisible {p : ℕ} (hp : p.Prime) (x : zInvP p) :
    ∃ y : zInvP p, (p : ℤ) • y = x := by
  obtain ⟨a, k, hpk, hx⟩ := x.2
  have hpnz : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hy_mem : x.1 / (p : ℚ) ∈ zInvP p := by
    refine ⟨a, k + 1, pow_ne_zero _ hpnz, ?_⟩
    rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hpnz, hx]
  refine ⟨⟨x.1 / (p : ℚ), hy_mem⟩, ?_⟩
  apply Subtype.ext
  change (p : ℤ) • (x.1 / (p : ℚ)) = x.1
  rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hpnz]

/-- For every prime $p$, `zInvP 0` ($\simeq \mathbb{Z}$) is not $p$-divisible. -/
theorem zInvP_zero_not_divisible {p : ℕ} (hp : p.Prime) :
    ¬ ∀ x : zInvP 0, ∃ y : zInvP 0, (p : ℤ) • y = x := by
  intro hdiv
  obtain ⟨y, hy⟩ := hdiv ⟨1, one_mem_zInvP 0⟩
  obtain ⟨b, hb⟩ := mem_zInvP_zero_iff.1 y.2
  have hrat : (p : ℤ) • (b : ℚ) = (1 : ℤ) := by
    have hval := congrArg Subtype.val hy
    simpa [hb] using hval
  rw [zsmul_eq_mul, ← Int.cast_mul] at hrat
  have hint : (p : ℤ) * b = 1 := Int.cast_injective hrat
  have hdvd : (p : ℤ) ∣ 1 := ⟨b, hint.symm⟩
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 hdvd)

/-- For distinct primes $p \neq q$, `zInvP q` is not $p$-divisible. -/
theorem zInvP_not_divisible_of_ne_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ ∀ x : zInvP q, ∃ y : zInvP q, (p : ℤ) • y = x := by
  intro hdiv
  obtain ⟨y, hy⟩ := hdiv ⟨1, one_mem_zInvP q⟩
  obtain ⟨a, k, hy_eq⟩ := (mem_zInvP_iff_of_prime hq).1 y.2
  have hqk : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 hq.ne_zero)
  have hrat : (p : ℚ) * ((a : ℚ) / (q : ℚ) ^ k) = 1 := by
    have hval := congrArg Subtype.val hy
    simpa [hy_eq, zsmul_eq_mul] using hval
  have hmul : (p : ℚ) * (a : ℚ) = (q : ℚ) ^ k := by
    calc
      (p : ℚ) * (a : ℚ) = ((p : ℚ) * ((a : ℚ) / (q : ℚ) ^ k)) * (q : ℚ) ^ k := by
        rw [mul_div_assoc', div_mul_cancel₀ _ hqk]
      _ = 1 * (q : ℚ) ^ k := by rw [hrat]
      _ = (q : ℚ) ^ k := one_mul _
  have hint : ((p : ℤ) * a : ℤ) = (q ^ k : ℕ) := by
    apply Int.cast_injective (α := ℚ)
    simpa using hmul
  have hdvd : (p : ℤ) ∣ ((q ^ k : ℕ) : ℤ) := ⟨a, hint.symm⟩
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1
    (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 hdvd)))

private lemma divisible_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {p : ℕ} (hA : ∀ x : A, ∃ y : A, (p : ℤ) • y = x) :
    ∀ x : B, ∃ y : B, (p : ℤ) • y = x := by
  intro x
  obtain ⟨y, hy⟩ := hA (e.symm x)
  refine ⟨e y, ?_⟩
  rw [← map_zsmul, hy, e.apply_symm_apply]

/-- For every prime $p$, $\mathbb{Z}[1/p]$ is not additively isomorphic to $\mathbb{Z}[1/0] \simeq
\mathbb{Z}$. -/
theorem zInvP_not_addEquiv_zero {p : ℕ} (hp : p.Prime) :
    ¬ Nonempty (zInvP p ≃+ zInvP 0) := by
  rintro ⟨e⟩
  exact zInvP_zero_not_divisible hp (divisible_of_addEquiv e (zInvP_divisible hp))

/-- Two localization subgroups $\mathbb{Z}[1/p]$ and $\mathbb{Z}[1/q]$ at primes $p, q$ are
additively isomorphic if and only if $p = q$. -/
theorem zInvP_addEquiv_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Nonempty (zInvP p ≃+ zInvP q) ↔ p = q := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨AddEquiv.refl _⟩⟩
  by_contra hne
  exact zInvP_not_divisible_of_ne_prime hp hq hne
    (divisible_of_addEquiv e (zInvP_divisible hp))

/-! ### 2. Rank-one torsion-free subgroups of $\mathbb{Q}$ and Picard monoid -/

/-- A nontrivial additive subgroup $H \subseteq \mathbb{Q}$ ($H \neq \{0\}$), hence a rank-one
torsion-free abelian group. -/
@[expose] def RankOneSubgroup : Type :=
  {H : AddSubgroup ℚ // H ≠ ⊥}

/-- Unfolding identity for `RankOneSubgroup`. -/
theorem rankOneSubgroup_def :
    RankOneSubgroup = {H : AddSubgroup ℚ // H ≠ ⊥} :=
  rfl

/-- Coerce a `RankOneSubgroup` to its underlying subgroup type. -/
@[reducible]
instance : CoeSort RankOneSubgroup Type :=
  ⟨fun H ↦ H.1⟩

/-- Extensionality lemma for `RankOneSubgroup`. -/
@[ext]
theorem RankOneSubgroup.ext {H₁ H₂ : RankOneSubgroup} (h : H₁.1 = H₂.1) :
    H₁ = H₂ :=
  Subtype.ext h

/-- Every `H : RankOneSubgroup` is additively torsion-free. -/
theorem rankOneSubgroup_isAddTorsionFree (H : RankOneSubgroup) : IsAddTorsionFree H :=
  inferInstance

/-- Rank-one commensurability: any two nonzero elements of `H : RankOneSubgroup` satisfy a
nontrivial integer relation $m \cdot a = n \cdot b$. -/
theorem rankOneSubgroup_commensurable (H : RankOneSubgroup) :
    ∀ a b : H, a ≠ 0 → b ≠ 0 → ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ m • a = n • b := by
  intro a b ha hb
  have ha0 : (a : ℚ) ≠ 0 := fun h ↦ ha (Subtype.ext h)
  have hb0 : (b : ℚ) ≠ 0 := fun h ↦ hb (Subtype.ext h)
  have han : a.1.num ≠ 0 := Rat.num_ne_zero.2 ha0
  have hbn : b.1.num ≠ 0 := Rat.num_ne_zero.2 hb0
  have had : (a.1.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 a.1.den_nz
  have hbd : (b.1.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 b.1.den_nz
  refine ⟨b.1.num * (a.1.den : ℤ), a.1.num * (b.1.den : ℤ),
    mul_ne_zero hbn had, mul_ne_zero han hbd, ?_⟩
  apply Subtype.ext
  change (b.1.num * (a.1.den : ℤ)) • (a : ℚ) = (a.1.num * (b.1.den : ℤ)) • (b : ℚ)
  rw [zsmul_eq_mul, zsmul_eq_mul]
  have had_q : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.1.den_nz
  have hbd_q : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.1.den_nz
  have ha_mul : (a : ℚ) * (a.1.den : ℚ) = (a.1.num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den a.1]
    exact div_mul_cancel₀ _ had_q
  have hb_mul : (b : ℚ) * (b.1.den : ℚ) = (b.1.num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den b.1]
    exact div_mul_cancel₀ _ hbd_q
  calc
    ((b.1.num * (a.1.den : ℤ) : ℤ) : ℚ) * (a : ℚ)
        = (b.1.num : ℚ) * ((a : ℚ) * (a.1.den : ℚ)) := by push_cast; ring
    _ = (b.1.num : ℚ) * (a.1.num : ℚ) := by rw [ha_mul]
    _ = (a.1.num : ℚ) * (b.1.num : ℚ) := mul_comm _ _
    _ = (a.1.num : ℚ) * ((b : ℚ) * (b.1.den : ℚ)) := by rw [hb_mul]
    _ = ((a.1.num * (b.1.den : ℤ) : ℤ) : ℚ) * (b : ℚ) := by push_cast; ring

/-- Every `H : RankOneSubgroup` contains a strictly positive rational element. -/
theorem exists_pos_mem_rankOneSubgroup (H : RankOneSubgroup) :
    ∃ a : H, (0 : ℚ) < a.1 := by
  have hne : ∃ x : H, x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply H.2
    rw [AddSubgroup.eq_bot_iff_forall]
    intro q hq
    exact congrArg Subtype.val (hnone ⟨q, hq⟩)
  obtain ⟨x, hx⟩ := hne
  have hx0 : (x : ℚ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · exact ⟨-x, neg_pos.2 hlt⟩
  · exact ⟨x, hgt⟩

/-- Positive rank-one commensurability: any two strictly positive elements of `H : RankOneSubgroup`
satisfy $m \cdot a = n \cdot b$ with $m, n > 0$. -/
theorem rankOneSubgroup_pos_commensurable (H : RankOneSubgroup) {a b : H}
    (ha : (0 : ℚ) < a.1) (hb : (0 : ℚ) < b.1) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m : ℤ) • a = (n : ℤ) • b := by
  obtain ⟨m, n, hm0, hn0, hrel⟩ :=
    rankOneSubgroup_commensurable H a b (fun h ↦ ha.ne' (congrArg Subtype.val h))
      (fun h ↦ hb.ne' (congrArg Subtype.val h))
  have hq : (m : ℚ) * (a : ℚ) = (n : ℚ) * (b : ℚ) := by
    have hval := congrArg Subtype.val hrel
    simpa [zsmul_eq_mul] using hval
  rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
  · have hn_neg : n < 0 := by
      have hm_q : (m : ℚ) < 0 := Int.cast_lt_zero.2 hm_neg
      have hlhs : (m : ℚ) * (a : ℚ) < 0 := mul_neg_of_neg_of_pos hm_q ha
      rw [hq] at hlhs
      exact Int.cast_lt_zero.1 (neg_of_mul_neg_left hlhs hb.le)
    refine ⟨(-m).toNat, (-n).toNat, Int.lt_toNat.2 (by simpa using neg_pos.2 hm_neg),
      Int.lt_toNat.2 (by simpa using neg_pos.2 hn_neg), ?_⟩
    rw [Int.toNat_of_nonneg (neg_nonneg.2 hm_neg.le),
      Int.toNat_of_nonneg (neg_nonneg.2 hn_neg.le), neg_smul, neg_smul, hrel]
  · have hn_pos : 0 < n := by
      have hm_q : (0 : ℚ) < m := Int.cast_pos.2 hm_pos
      have hlhs : 0 < (m : ℚ) * (a : ℚ) := mul_pos hm_q ha
      rw [hq] at hlhs
      exact Int.cast_pos.1 (pos_of_mul_pos_left hlhs hb.le)
    refine ⟨m.toNat, n.toNat, Int.lt_toNat.2 (by simpa using hm_pos),
      Int.lt_toNat.2 (by simpa using hn_pos), ?_⟩
    rw [Int.toNat_of_nonneg hm_pos.le, Int.toNat_of_nonneg hn_pos.le, hrel]

/-- Isomorphism equivalence relation on `RankOneSubgroup`. -/
@[expose] def rankOneSubgroupSetoid : Setoid RankOneSubgroup where
  r H₁ H₂ := Nonempty (H₁.1 ≃+ H₂.1)
  iseqv :=
    ⟨fun _ ↦ ⟨AddEquiv.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Unfolding identity for `rankOneSubgroupSetoid`. -/
theorem rankOneSubgroupSetoid_r_iff (H₁ H₂ : RankOneSubgroup) :
    rankOneSubgroupSetoid.r H₁ H₂ ↔ Nonempty (H₁.1 ≃+ H₂.1) :=
  Iff.rfl

/-- The Picard monoid $\mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$, realized as isomorphism classes of
rank-one torsion-free abelian groups `RankOneSubgroup`. -/
@[expose] def PicSpecZ : Type :=
  Quotient rankOneSubgroupSetoid

/-- The localization subgroup `zInvP p` packaged as a `RankOneSubgroup`. -/
@[expose] def zInvPRankOne (p : ℕ) : RankOneSubgroup :=
  ⟨zInvP p, zInvP_ne_bot p⟩

/-- Unfolding identity for `zInvPRankOne`. -/
theorem zInvPRankOne_def (p : ℕ) :
    zInvPRankOne p = ⟨zInvP p, zInvP_ne_bot p⟩ :=
  rfl

@[simp, grind =]
theorem zInvPRankOne_val (p : ℕ) : (zInvPRankOne p).1 = zInvP p :=
  rfl

/-- The generic point $[\mathbb{Z}] \in \mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$ represented by
`zInvP 0`. -/
@[expose] def picInt : PicSpecZ :=
  Quotient.mk rankOneSubgroupSetoid (zInvPRankOne 0)

/-- Unfolding identity for `picInt`. -/
theorem picInt_def :
    picInt = Quotient.mk rankOneSubgroupSetoid (zInvPRankOne 0) :=
  rfl

/-- The prime point $[\mathbb{Z}[1/p]] \in \mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$ attached to
a prime natural number $p$. -/
@[expose] def picZInvP (p : ℕ) (_hp : p.Prime) : PicSpecZ :=
  Quotient.mk rankOneSubgroupSetoid (zInvPRankOne p)

/-- Unfolding identity for `picZInvP`. -/
theorem picZInvP_def (p : ℕ) (hp : p.Prime) :
    picZInvP p hp = Quotient.mk rankOneSubgroupSetoid (zInvPRankOne p) :=
  rfl

/-- For every prime $p$, $[\mathbb{Z}[1/p]] \neq [\mathbb{Z}]$ in
$\mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$. -/
@[simp]
theorem picZInvP_ne_picInt (p : ℕ) (hp : p.Prime) :
    picZInvP p hp ≠ picInt := by
  intro h
  exact zInvP_not_addEquiv_zero hp (Quotient.exact h)

/-- Distinct prime numbers determine distinct classes in
$\mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$. -/
@[simp, grind =]
theorem picZInvP_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    picZInvP p hp = picZInvP q hq ↔ p = q := by
  refine ⟨fun h ↦ (zInvP_addEquiv_iff hp hq).1 (Quotient.exact h), fun h ↦ ?_⟩
  subst h
  rfl

/-! ### 3. Ordered rank-one groups and points of $\widehat{\mathbb{N}^\times_0}$ -/

/-- An ordered rank-one torsion-free abelian group, pairing `subgroup : RankOneSubgroup` with an
orientation flag `sign : Bool`: `true` indicates the standard rational ordering `≤` (positive cone
$\{x \in H \mid 0 \le x\}$), while `false` indicates the reversed ordering `≥` (positive cone
$\{x \in H \mid x \le 0\}$). -/
@[ext]
structure OrderedRankOne : Type where
  /-- Underlying nonzero additive subgroup of $\mathbb{Q}$. -/
  subgroup : RankOneSubgroup
  /-- Orientation flag: `true` for standard `≤`, `false` for reversed `≥`. -/
  sign : Bool := true

/-- Wrapper carrier type for an oriented rank-one group `G : OrderedRankOne`, equipped with its
orientation-dependent linear order. -/
@[ext]
structure OrderedRankOneElem (G : OrderedRankOne) : Type where
  /-- Underlying element of `G.subgroup`. -/
  val : G.subgroup

/-- Coerce an `OrderedRankOne` to its oriented element carrier `OrderedRankOneElem`. -/
@[reducible]
instance : CoeSort OrderedRankOne Type :=
  ⟨OrderedRankOneElem⟩

/-- Zero element of `OrderedRankOneElem G`. -/
instance (G : OrderedRankOne) : Zero (OrderedRankOneElem G) := ⟨⟨0⟩⟩

/-- Addition on `OrderedRankOneElem G`. -/
instance (G : OrderedRankOne) : Add (OrderedRankOneElem G) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `OrderedRankOneElem G`. -/
instance (G : OrderedRankOne) : Neg (OrderedRankOneElem G) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `OrderedRankOneElem G`. -/
instance (G : OrderedRankOne) : Sub (OrderedRankOneElem G) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Natural-number scalar multiplication on `OrderedRankOneElem G`. -/
instance (G : OrderedRankOne) : SMul ℕ (OrderedRankOneElem G) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- Integer scalar multiplication on `OrderedRankOneElem G`. -/
instance (G : OrderedRankOne) : SMul ℤ (OrderedRankOneElem G) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- `OrderedRankOneElem G` inherits an `AddCommGroup` structure from `G.subgroup`. -/
instance (G : OrderedRankOne) : AddCommGroup (OrderedRankOneElem G) :=
  Function.Injective.addCommGroup OrderedRankOneElem.val
    (fun _ _ h ↦ OrderedRankOneElem.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
theorem OrderedRankOneElem.val_zero (G : OrderedRankOne) :
    (0 : OrderedRankOneElem G).val = 0 :=
  rfl

@[simp]
theorem OrderedRankOneElem.val_add {G : OrderedRankOne} (x y : OrderedRankOneElem G) :
    (x + y).val = x.val + y.val :=
  rfl

@[simp]
theorem OrderedRankOneElem.val_neg {G : OrderedRankOne} (x : OrderedRankOneElem G) :
    (-x).val = -x.val :=
  rfl

@[simp]
theorem OrderedRankOneElem.val_sub {G : OrderedRankOne} (x y : OrderedRankOneElem G) :
    (x - y).val = x.val - y.val :=
  rfl

@[simp]
theorem OrderedRankOneElem.val_zsmul {G : OrderedRankOne} (n : ℤ) (x : OrderedRankOneElem G) :
    (n • x).val = n • x.val :=
  rfl

/-- `OrderedRankOneElem G` is additively torsion-free. -/
instance (G : OrderedRankOne) : IsAddTorsionFree (OrderedRankOneElem G) where
  eq_of_nsmul_eq_nsmul_of_addCommute _n hn a b _ h :=
    OrderedRankOneElem.ext
      (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all a.val b.val)
        (congrArg OrderedRankOneElem.val h))

/-- Orientation-dependent linear order on `OrderedRankOneElem G`. -/
instance (G : OrderedRankOne) : LinearOrder (OrderedRankOneElem G) where
  le a b := if G.sign then a.val.1 ≤ b.val.1 else b.val.1 ≤ a.val.1
  le_refl a := by cases G.sign <;> simp
  le_trans a b c hab hbc := by
    cases hs : G.sign <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hab hbc ⊢
    · exact hbc.trans hab
    · exact hab.trans hbc
  le_antisymm a b hab hba := by
    cases hs : G.sign <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hab hba
    · exact OrderedRankOneElem.ext (Subtype.ext (le_antisymm hba hab))
    · exact OrderedRankOneElem.ext (Subtype.ext (le_antisymm hab hba))
  le_total a b := by
    cases hs : G.sign <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact le_total b.val.1 a.val.1
    · exact le_total a.val.1 b.val.1
  toDecidableLE := Classical.decRel _

/-- Translation invariance of the oriented linear order on `OrderedRankOneElem G`. -/
instance (G : OrderedRankOne) : IsOrderedAddMonoid (OrderedRankOneElem G) where
  add_le_add_left a b hab c := by
    change (if G.sign then (a + c).val.1 ≤ (b + c).val.1 else (b + c).val.1 ≤ (a + c).val.1)
    have hab' : if G.sign then a.val.1 ≤ b.val.1 else b.val.1 ≤ a.val.1 := hab
    cases hs : G.sign
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hab' ⊢
      simpa [OrderedRankOneElem.val_add, add_comm] using add_le_add_right hab' (c.val : ℚ)
    · simp only [hs, ↓reduceIte] at hab' ⊢
      simpa [OrderedRankOneElem.val_add, add_comm] using add_le_add_right hab' (c.val : ℚ)

/-- Order relation in `OrderedRankOneElem G` in terms of `G.sign` and the rational order. -/
theorem OrderedRankOneElem.le_iff {G : OrderedRankOne} (a b : G) :
    a ≤ b ↔ if G.sign then a.val.1 ≤ b.val.1 else b.val.1 ≤ a.val.1 :=
  Iff.rfl

@[simp, grind =]
theorem OrderedRankOneElem.le_iff_of_true {G : OrderedRankOne} (hs : G.sign = true) (a b : G) :
    a ≤ b ↔ a.val.1 ≤ b.val.1 := by
  simp [OrderedRankOneElem.le_iff, hs]

@[simp, grind =]
theorem OrderedRankOneElem.le_iff_of_false {G : OrderedRankOne} (hs : G.sign = false) (a b : G) :
    a ≤ b ↔ b.val.1 ≤ a.val.1 := by
  simp [OrderedRankOneElem.le_iff, hs]

/-- Positive cone $H_+ = \{x \in H \mid 0 \le_G x\}$ associated to `G : OrderedRankOne`. -/
@[expose] def OrderedRankOne.positiveCone (G : OrderedRankOne) : AddSubmonoid G.subgroup where
  carrier := {x : G.subgroup | if G.sign then 0 ≤ x.1 else x.1 ≤ 0}
  zero_mem' := by cases G.sign <;> simp
  add_mem' := by
    intro a b ha hb
    cases hs : G.sign <;> simp only [hs, Bool.false_eq_true, ↓reduceIte,
      AddSubgroup.coe_add, Set.mem_ofPred_eq] at ha hb ⊢
    · exact add_nonpos ha hb
    · exact add_nonneg ha hb

/-- Membership in `G.positiveCone` coincides with `0 ≤ x` in `G`. -/
theorem OrderedRankOne.nonneg_iff_mem_positiveCone {G : OrderedRankOne} (x : G) :
    0 ≤ x ↔ x.val ∈ G.positiveCone := by
  cases hs : G.sign <;> simp [OrderedRankOne.positiveCone, hs]

/-- Positive cone of a standardly ordered rank-one group (`sign = true`). -/
theorem OrderedRankOne.positiveCone_true {G : OrderedRankOne} (hs : G.sign = true) :
    (G.positiveCone : Set G.subgroup) = {x : G.subgroup | 0 ≤ x.1} := by
  ext x
  simp [OrderedRankOne.positiveCone, hs]

/-- Positive cone of a reverse-ordered rank-one group (`sign = false`). -/
theorem OrderedRankOne.positiveCone_false {G : OrderedRankOne} (hs : G.sign = false) :
    (G.positiveCone : Set G.subgroup) = {x : G.subgroup | x.1 ≤ 0} := by
  ext x
  simp [OrderedRankOne.positiveCone, hs]

/-- The standard ordering (`≤`) on `H : RankOneSubgroup`. -/
@[expose] def OrderedRankOne.standard (H : RankOneSubgroup) : OrderedRankOne :=
  ⟨H, true⟩

/-- The reversed ordering (`≥`) on `H : RankOneSubgroup`. -/
@[expose] def OrderedRankOne.reversed (H : RankOneSubgroup) : OrderedRankOne :=
  ⟨H, false⟩

/-- Flipping the orientation sign of an `OrderedRankOne`. -/
@[expose] def OrderedRankOne.flip (G : OrderedRankOne) : OrderedRankOne :=
  ⟨G.subgroup, !G.sign⟩

@[simp]
theorem OrderedRankOne.flip_subgroup (G : OrderedRankOne) :
    G.flip.subgroup = G.subgroup :=
  rfl

@[simp]
theorem OrderedRankOne.flip_sign (G : OrderedRankOne) :
    G.flip.sign = !G.sign :=
  rfl

/-- The sign-reversal map $x \mapsto -x$ gives an order-preserving additive isomorphism
`G ≃+o G.flip` between the two orientations on a rank-one subgroup. -/
@[expose] def OrderedRankOne.negOrderIso (G : OrderedRankOne) : G ≃+o G.flip where
  toFun x := ⟨-x.val⟩
  invFun x := ⟨-x.val⟩
  left_inv x := OrderedRankOneElem.ext (neg_neg x.val)
  right_inv x := OrderedRankOneElem.ext (neg_neg x.val)
  map_add' x y := OrderedRankOneElem.ext (by
    rw [OrderedRankOneElem.val_add, neg_add_rev, add_comm]
    rfl)
  map_le_map_iff' {a b} := by
    cases hs : G.sign <;> simp [hs]

@[simp]
theorem OrderedRankOne.negOrderIso_apply (G : OrderedRankOne) (x : G) :
    (G.negOrderIso x).val = -x.val :=
  rfl

/-- Flipping `OrderedRankOne.standard H` produces `OrderedRankOne.reversed H`. -/
@[simp]
theorem OrderedRankOne.flip_standard (H : RankOneSubgroup) :
    (OrderedRankOne.standard H).flip = OrderedRankOne.reversed H :=
  rfl

/-- The sign-reversal map $x \mapsto -x$ gives an order-preserving additive isomorphism between
the standard ordering and the reversed ordering on `H : RankOneSubgroup`. -/
@[expose] def OrderedRankOne.negOrderIsoStandardToReversed (H : RankOneSubgroup) :
    OrderedRankOne.standard H ≃+o OrderedRankOne.reversed H :=
  (OrderedRankOne.standard H).negOrderIso

/-- Canonical order-preserving isomorphism from `G : OrderedRankOne` to `standard G.subgroup`. -/
def OrderedRankOne.toStandardIso (G : OrderedRankOne) : G ≃+o OrderedRankOne.standard G.subgroup :=
  if hs : G.sign then
    { toFun x := ⟨x.val⟩
      invFun x := ⟨x.val⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_le_map_iff' {a b} := by
        change a.val.1 ≤ b.val.1 ↔ a ≤ b
        simp [hs] }
  else
    have hsf : G.sign = false := Bool.eq_false_iff.2 hs
    { toFun x := ⟨-x.val⟩
      invFun x := ⟨-x.val⟩
      left_inv x := OrderedRankOneElem.ext (neg_neg x.val)
      right_inv x := OrderedRankOneElem.ext (neg_neg x.val)
      map_add' x y := OrderedRankOneElem.ext (by
        rw [OrderedRankOneElem.val_add, neg_add_rev, add_comm]
        rfl)
      map_le_map_iff' {a b} := by
        change (-a.val : ℚ) ≤ (-b.val : ℚ) ↔ a ≤ b
        simp [hsf] }

/-- Forgetting the order of an `OrderAddMonoidIso` between `OrderedRankOne` groups yields an
`AddEquiv` between their underlying rank-one subgroups. -/
theorem addEquiv_of_orderAddMonoidIso {G₁ G₂ : OrderedRankOne} (e : G₁ ≃+o G₂) :
    Nonempty (G₁.subgroup.1 ≃+ G₂.subgroup.1) :=
  ⟨{ toFun x := (e ⟨x⟩).val
     invFun y := (e.symm ⟨y⟩).val
     left_inv x := congrArg OrderedRankOneElem.val (e.symm_apply_apply ⟨x⟩)
     right_inv y := congrArg OrderedRankOneElem.val (e.apply_symm_apply ⟨y⟩)
     map_add' x y := congrArg OrderedRankOneElem.val (e.map_add ⟨x⟩ ⟨y⟩) }⟩

private lemma monotone_of_addEquiv_pos {H₁ H₂ : RankOneSubgroup} (e : H₁.1 ≃+ H₂.1)
    {a : H₁.1} (ha : (0 : ℚ) < a.1) (hea : (0 : ℚ) < (e a).1) :
    ∀ x y : H₁.1, x.1 ≤ y.1 → (e x).1 ≤ (e y).1 := by
  suffices hnonneg : ∀ b : H₁.1, 0 ≤ b.1 → 0 ≤ (e b).1 by
    intro x y hxy
    have hsub : 0 ≤ (y - x).1 := sub_nonneg.2 hxy
    have hesub := hnonneg (y - x) hsub
    rw [map_sub, AddSubgroup.coe_sub, sub_nonneg] at hesub
    exact hesub
  intro b hb
  rcases eq_or_lt_of_le hb with hb0 | hb_pos
  · have hb_zero : b = 0 := Subtype.ext hb0.symm
    rw [hb_zero, map_zero]
    exact le_rfl
  · obtain ⟨m, n, hm, hn, hrel⟩ := rankOneSubgroup_pos_commensurable H₁ ha hb_pos
    have hrel_e : (m : ℤ) • e a = (n : ℤ) • e b := by
      rw [← map_zsmul, hrel, map_zsmul]
    have hq : (m : ℚ) * (e a).1 = (n : ℚ) * (e b).1 := by
      have hval := congrArg Subtype.val hrel_e
      simpa [zsmul_eq_mul] using hval
    have hmq : (0 : ℚ) < m := Nat.cast_pos.2 hm
    have hnq : (0 : ℚ) < n := Nat.cast_pos.2 hn
    have hpos : 0 < (n : ℚ) * (e b).1 := by
      rw [← hq]
      exact mul_pos hmq hea
    exact (pos_of_mul_pos_right hpos hnq.le).le

private lemma standard_iso_of_addEquiv_pos {H₁ H₂ : RankOneSubgroup} (e : H₁.1 ≃+ H₂.1)
    {a : H₁.1} (ha : (0 : ℚ) < a.1) (hea : (0 : ℚ) < (e a).1) :
    Nonempty (OrderedRankOne.standard H₁ ≃+o OrderedRankOne.standard H₂) := by
  have hea_inv : (0 : ℚ) < (e.symm (e a)).1 := by simpa using ha
  have hfwd := monotone_of_addEquiv_pos e ha hea
  have hbwd := monotone_of_addEquiv_pos e.symm hea hea_inv
  refine ⟨{ toFun x := ⟨e x.val⟩
            invFun y := ⟨e.symm y.val⟩
            left_inv x := OrderedRankOneElem.ext (e.symm_apply_apply x.val)
            right_inv y := OrderedRankOneElem.ext (e.apply_symm_apply y.val)
            map_add' x y := OrderedRankOneElem.ext (e.map_add x.val y.val)
            map_le_map_iff' {x y} := by
              change (e x.val).1 ≤ (e y.val).1 ↔ x.val.1 ≤ y.val.1
              refine ⟨fun h ↦ ?_, hfwd x.val y.val⟩
              have h' : (e.symm (e x.val)).1 ≤ (e.symm (e y.val)).1 := hbwd (e x.val) (e y.val) h
              have hx : (e.symm (e x.val)).1 = x.val.1 :=
                congrArg Subtype.val (e.symm_apply_apply x.val)
              have hy : (e.symm (e y.val)).1 = y.val.1 :=
                congrArg Subtype.val (e.symm_apply_apply y.val)
              rw [hx, hy] at h'
              exact h' }⟩

/-- Every additive isomorphism between underlying rank-one subgroups lifts (up to sign) to an
order-preserving isomorphism between any two `OrderedRankOne` orientations. -/
theorem orderAddMonoidIso_of_addEquiv {G₁ G₂ : OrderedRankOne}
    (e : G₁.subgroup.1 ≃+ G₂.subgroup.1) :
    Nonempty (G₁ ≃+o G₂) := by
  obtain ⟨a, ha⟩ := exists_pos_mem_rankOneSubgroup G₁.subgroup
  have ha0 : a ≠ 0 := fun h ↦ ha.ne' (congrArg Subtype.val h)
  have hea0 : (e a : ℚ) ≠ 0 := by
    intro h
    apply ha0
    apply e.injective
    apply Subtype.ext
    simpa using h
  have hstd :
      Nonempty (OrderedRankOne.standard G₁.subgroup ≃+o OrderedRankOne.standard G₂.subgroup) := by
    rcases lt_or_gt_of_ne hea0 with hneg | hpos
    · let negE : G₁.subgroup.1 ≃+ G₂.subgroup.1 := e.trans (AddEquiv.neg G₂.subgroup.1)
      have hnegE : (0 : ℚ) < (negE a).1 := neg_pos.2 hneg
      exact standard_iso_of_addEquiv_pos negE ha hnegE
    · exact standard_iso_of_addEquiv_pos e ha hpos
  obtain ⟨φ⟩ := hstd
  exact ⟨(G₁.toStandardIso.trans φ).trans G₂.toStandardIso.symm⟩

/-- Two `OrderedRankOne` groups are order-isomorphic if and only if their underlying rank-one
subgroups are additively isomorphic. -/
theorem nonempty_orderAddMonoidIso_iff (G₁ G₂ : OrderedRankOne) :
    Nonempty (G₁ ≃+o G₂) ↔ Nonempty (G₁.subgroup.1 ≃+ G₂.subgroup.1) :=
  ⟨fun ⟨e⟩ ↦ addEquiv_of_orderAddMonoidIso e, fun ⟨e⟩ ↦ orderAddMonoidIso_of_addEquiv e⟩

/-- Order-preserving additive isomorphism equivalence relation on `OrderedRankOne`. -/
@[expose] def orderedRankOneSetoid : Setoid OrderedRankOne where
  r G₁ G₂ := Nonempty (G₁ ≃+o G₂)
  iseqv :=
    ⟨fun _ ↦ ⟨OrderAddMonoidIso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Unfolding identity for `orderedRankOneSetoid`. -/
theorem orderedRankOneSetoid_r_iff (G₁ G₂ : OrderedRankOne) :
    orderedRankOneSetoid.r G₁ G₂ ↔ Nonempty (G₁ ≃+o G₂) :=
  Iff.rfl

/-- Points of the arithmetic topos $\widehat{\mathbb{N}^\times_0}$: either the base point $\{0\}$
(`none`) or an order-isomorphism class of ordered rank-one torsion-free abelian groups
(`some [H, ≤]`). -/
@[expose] def ArithToposPoint : Type :=
  Option (Quotient orderedRankOneSetoid)

/-- The base point $\{0\} \in \widehat{\mathbb{N}^\times_0}$. -/
@[expose] def basePointZero : ArithToposPoint :=
  none

/-- Unfolding identity for `basePointZero`. -/
theorem basePointZero_def : basePointZero = (none : ArithToposPoint) :=
  rfl

/-- Point of $\widehat{\mathbb{N}^\times_0}$ determined by an ordered rank-one group `G`. -/
@[expose] def orderedRankOnePoint (G : OrderedRankOne) : ArithToposPoint :=
  some (Quotient.mk orderedRankOneSetoid G)

/-- Unfolding identity for `orderedRankOnePoint`. -/
theorem orderedRankOnePoint_def (G : OrderedRankOne) :
    orderedRankOnePoint G = some (Quotient.mk orderedRankOneSetoid G) :=
  rfl

/-- Reversing the orientation on `G` defines the same point in $\widehat{\mathbb{N}^\times_0}$ via
the sign-reversal isomorphism `x ↦ -x`. -/
@[simp]
theorem orderedRankOnePoint_flip (G : OrderedRankOne) :
    orderedRankOnePoint G.flip = orderedRankOnePoint G :=
  congrArg some (Quotient.sound ⟨G.negOrderIso.symm⟩)

/-- Canonical bijection $\mathrm{Pts}(\widehat{\mathbb{N}^\times}) \stackrel{\sim}{\longrightarrow}
\mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$ between non-zero points of the arithmetic topos and
isomorphism classes of rank-one subgroups. -/
@[expose] def orderedRankOneQuotientEquivPicSpecZ : Quotient orderedRankOneSetoid ≃ PicSpecZ where
  toFun := Quotient.lift (fun G ↦ Quotient.mk rankOneSubgroupSetoid G.subgroup) fun G₁ G₂ h ↦
    Quotient.sound ((nonempty_orderAddMonoidIso_iff G₁ G₂).1 h)
  invFun := Quotient.lift (fun H ↦ Quotient.mk orderedRankOneSetoid (OrderedRankOne.standard H))
    fun H₁ H₂ h ↦ Quotient.sound ((nonempty_orderAddMonoidIso_iff _ _).2 h)
  left_inv q := by
    refine Quotient.inductionOn q fun G ↦ ?_
    exact Quotient.sound ⟨G.toStandardIso.symm⟩
  right_inv c := by
    refine Quotient.inductionOn c fun H ↦ ?_
    rfl

@[simp]
theorem orderedRankOneQuotientEquivPicSpecZ_mk (G : OrderedRankOne) :
    orderedRankOneQuotientEquivPicSpecZ (Quotient.mk orderedRankOneSetoid G) =
      Quotient.mk rankOneSubgroupSetoid G.subgroup :=
  rfl

@[simp]
theorem orderedRankOneQuotientEquivPicSpecZ_symm_mk (H : RankOneSubgroup) :
    orderedRankOneQuotientEquivPicSpecZ.symm (Quotient.mk rankOneSubgroupSetoid H) =
      Quotient.mk orderedRankOneSetoid (OrderedRankOne.standard H) :=
  rfl

/-- The standardly ordered localization group $(\mathbb{Z}[1/p], \mathbb{Z}[1/p]_{\ge 0})$ as an
`OrderedRankOne`. -/
@[expose] def zInvPOrdered (p : ℕ) : OrderedRankOne :=
  OrderedRankOne.standard (zInvPRankOne p)

/-- Unfolding identity for `zInvPOrdered`. -/
theorem zInvPOrdered_def (p : ℕ) :
    zInvPOrdered p = OrderedRankOne.standard (zInvPRankOne p) :=
  rfl

/-- The positive cone of `zInvPOrdered p` agrees with the non-negative localization submonoid
`zInvPNonneg p` from `PrimeSpectrumZ`. -/
theorem mem_zInvPNonneg_iff_nonneg_zInvPOrdered (p : ℕ) (x : zInvPOrdered p) :
    x.val.1 ∈ zInvPNonneg p ↔ 0 ≤ x := by
  rw [mem_zInvPNonneg_iff_mem_zInvP_and_nonneg]
  have hs : (zInvPOrdered p).sign = true := rfl
  rw [OrderedRankOneElem.le_iff_of_true hs, OrderedRankOneElem.val_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.val.2, h⟩⟩

/-- The point of $\widehat{\mathbb{N}^\times_0}$ attached to a prime $p$, given by
$(\mathbb{Z}[1/p], \mathbb{Z}[1/p]_{\ge 0})$. -/
@[expose] def zInvPOrderedPoint (p : ℕ) (_hp : p.Prime) : ArithToposPoint :=
  orderedRankOnePoint (zInvPOrdered p)

/-- Unfolding identity for `zInvPOrderedPoint`. -/
theorem zInvPOrderedPoint_def (p : ℕ) (hp : p.Prime) :
    zInvPOrderedPoint p hp = orderedRankOnePoint (zInvPOrdered p) :=
  rfl

/-- No prime point `zInvPOrderedPoint p hp` equals the base point `basePointZero` ($\{0\}$). -/
@[simp]
theorem zInvPOrderedPoint_ne_basePointZero (p : ℕ) (hp : p.Prime) :
    zInvPOrderedPoint p hp ≠ basePointZero := by
  intro h
  rw [zInvPOrderedPoint_def, orderedRankOnePoint_def, basePointZero_def] at h
  exact Option.some_ne_none _ h

/-- Distinct prime numbers determine distinct points `zInvPOrderedPoint` in
$\widehat{\mathbb{N}^\times_0}$. -/
@[simp, grind =]
theorem zInvPOrderedPoint_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    zInvPOrderedPoint p hp = zInvPOrderedPoint q hq ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hqot : Quotient.mk orderedRankOneSetoid (zInvPOrdered p) =
      Quotient.mk orderedRankOneSetoid (zInvPOrdered q) :=
    Option.some.inj h
  have hadd := (nonempty_orderAddMonoidIso_iff (zInvPOrdered p) (zInvPOrdered q)).1
    (Quotient.exact hqot)
  exact (zInvP_addEquiv_iff hp hq).1 hadd

/-- No prime point `zInvPOrderedPoint p hp` equals the ordered integer point
`orderedRankOnePoint (zInvPOrdered 0)`. -/
@[simp]
theorem zInvPOrderedPoint_ne_int (p : ℕ) (hp : p.Prime) :
    zInvPOrderedPoint p hp ≠ orderedRankOnePoint (zInvPOrdered 0) := by
  intro h
  have hqot : Quotient.mk orderedRankOneSetoid (zInvPOrdered p) =
      Quotient.mk orderedRankOneSetoid (zInvPOrdered 0) :=
    Option.some.inj h
  have hadd := (nonempty_orderAddMonoidIso_iff (zInvPOrdered p) (zInvPOrdered 0)).1
    (Quotient.exact hqot)
  exact zInvP_not_addEquiv_zero hp hadd

/-- Example instantiation showing that `OrderedRankOne.negOrderIsoStandardToReversed` gives an
order-preserving isomorphism on `zInvPRankOne 0` ($\mathbb{Z}$). -/
theorem zInvP_zero_standard_iso_reversed :
    Nonempty (OrderedRankOne.standard (zInvPRankOne 0) ≃+o
      OrderedRankOne.reversed (zInvPRankOne 0)) :=
  ⟨OrderedRankOne.negOrderIsoStandardToReversed (zInvPRankOne 0)⟩

private lemma linearOrder_eq_standard_of_nonneg (H : RankOneSubgroup)
    (lo : LinearOrder H) (ho : @IsOrderedAddMonoid H _ lo.toPreorder)
    {a : H} (ha : (0 : ℚ) < a.1) (hla : lo.le 0 a) :
    ∀ x y : H, lo.le x y ↔ (x : ℚ) ≤ (y : ℚ) := by
  have hsub : ∀ x y : H, lo.le x y ↔ lo.le 0 (y - x) := fun x y ↦
    ⟨fun h ↦ by simpa [add_neg_cancel, sub_eq_add_neg] using ho.add_le_add_left x y h (-x),
     fun h ↦ by simpa [zero_add, sub_add_cancel] using ho.add_le_add_left 0 (y - x) h x⟩
  have hadd : ∀ u v : H, lo.le 0 u → lo.le 0 v → lo.le 0 (u + v) := fun u v hu hv ↦
    lo.le_trans _ _ _ hu (by simpa using ho.add_le_add_right 0 v hv u)
  have hnsmul : ∀ (n : ℕ) (u : H), lo.le 0 u → lo.le 0 (n • u) := fun n u hu ↦ by
    induction n with
    | zero => rw [zero_nsmul]; exact lo.le_refl 0
    | succ n ih => rw [succ_nsmul]; exact hadd _ _ ih hu
  have hnonneg_of_rat : ∀ b : H, (0 : ℚ) ≤ b.1 → lo.le 0 b := by
    intro b hb
    rcases eq_or_lt_of_le hb with hb0 | hb_pos
    · have : b = 0 := Subtype.ext hb0.symm
      exact this ▸ lo.le_refl 0
    · obtain ⟨m, n, _hm, hn, hrel⟩ := rankOneSubgroup_pos_commensurable H ha hb_pos
      have h0nb : lo.le 0 (n • b) := (by simpa [natCast_zsmul] using hrel) ▸ hnsmul m a hla
      rcases lo.le_total 0 b with h0b | hb0
      · exact h0b
      · have hnb0 : lo.le (n • b) 0 := (hsub (n • b) 0).2 <| by
          simpa [nsmul_neg] using hnsmul n (-b) (by simpa using (hsub b 0).1 hb0)
        have hq : (n : ℚ) * b.1 = 0 := by
          simpa [nsmul_eq_mul] using congrArg Subtype.val (lo.le_antisymm _ _ hnb0 h0nb)
        exact False.elim ((mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') hb_pos.ne') hq)
  have hzero_iff : ∀ b : H, lo.le 0 b ↔ (0 : ℚ) ≤ b.1 := fun b ↦ by
    refine ⟨fun h0b ↦ ?_, hnonneg_of_rat b⟩
    by_contra hlt; rw [not_le] at hlt
    have hb0 : lo.le b 0 := (hsub b 0).2 (by simpa using hnonneg_of_rat (-b) (neg_pos.2 hlt).le)
    exact hlt.ne (congrArg Subtype.val (lo.le_antisymm _ _ hb0 h0b))
  intro x y
  rw [hsub x y, hzero_iff (y - x), AddSubgroup.coe_sub, sub_nonneg]

/-- **Two-orderings classification** for any rank-one subgroup `H : RankOneSubgroup`: every
translation-invariant linear order `lo` on `H` coincides with either the standard rational order
(`OrderedRankOne.standard H`, e.g. $\mathbb{Z}_{\ge 0}$) or the reversed rational order
(`OrderedRankOne.reversed H`, e.g. $\mathbb{Z}_{\le 0}$). -/
theorem linearOrder_rankOneSubgroup_eq_standard_or_reversed (H : RankOneSubgroup)
    (lo : LinearOrder H) (ho : @IsOrderedAddMonoid H _ lo.toPreorder) :
    (∀ x y : H, lo.le x y ↔ (x : ℚ) ≤ (y : ℚ)) ∨
      (∀ x y : H, lo.le x y ↔ (y : ℚ) ≤ (x : ℚ)) := by
  obtain ⟨a, ha⟩ := exists_pos_mem_rankOneSubgroup H
  rcases lo.le_total 0 a with hla | hla
  · exact Or.inl (linearOrder_eq_standard_of_nonneg H lo ho ha hla)
  · let lo' : LinearOrder H := @OrderDual.instLinearOrder H lo
    have ho' : @IsOrderedAddMonoid H _ lo'.toPreorder :=
      @IsOrderedAddMonoid.mk H _ lo'.toPreorder
        (fun x y hxy c ↦ ho.add_le_add_left y x hxy c)
        (fun x y hxy c ↦ ho.add_le_add_right y x hxy c)
    have hdual := linearOrder_eq_standard_of_nonneg H lo' ho' ha hla
    exact Or.inr fun x y ↦ hdual y x

/-- Corollary of `linearOrder_rankOneSubgroup_eq_standard_or_reversed` phrased directly in terms
of `OrderedRankOne.standard H` and `OrderedRankOne.reversed H`. -/
theorem linearOrder_rankOneSubgroup_eq_orderedRankOne (H : RankOneSubgroup)
    (lo : LinearOrder H) (ho : @IsOrderedAddMonoid H _ lo.toPreorder) :
    (∀ x y : H, lo.le x y ↔ (⟨x⟩ : OrderedRankOne.standard H) ≤ ⟨y⟩) ∨
      (∀ x y : H, lo.le x y ↔ (⟨x⟩ : OrderedRankOne.reversed H) ≤ ⟨y⟩) := by
  have ht : (OrderedRankOne.standard H).sign = true := rfl
  have hf : (OrderedRankOne.reversed H).sign = false := rfl
  simpa only [OrderedRankOneElem.le_iff_of_true ht, OrderedRankOneElem.le_iff_of_false hf] using
    linearOrder_rankOneSubgroup_eq_standard_or_reversed H lo ho

/-! ### 4. Arithmetic-topos, Picard, and extended Jacobian diagrams -/

/-- The map $\Theta : \mathrm{Spec}\,\mathbf{Z} \to \widehat{\mathbb{N}^\times_0}$ sending the
generic point $(0)$ to $\{0\}$ (`basePointZero`) and each closed prime point $(p)$ to
$(\mathbb{Z}[1/p], \mathbb{Z}[1/p]_{\ge 0})$ (`zInvPOrderedPoint p hp`). -/
@[expose] def arithTheta (x : PrimeSpectrum ℤ) : ArithToposPoint := by
  classical
  exact if h : x = botPoint then basePointZero
    else
      let hEx := (eq_bot_or_exists_prime x).resolve_left h
      zInvPOrderedPoint hEx.choose hEx.choose_spec.choose

/-- Unfolding identity for `arithTheta`. -/
theorem arithTheta_def (x : PrimeSpectrum ℤ) :
    arithTheta x = by
      classical
      exact if h : x = botPoint then basePointZero
      else
        let hEx := (eq_bot_or_exists_prime x).resolve_left h
        zInvPOrderedPoint hEx.choose hEx.choose_spec.choose := by
  classical
  rfl

@[simp, grind =]
theorem arithTheta_botPoint : arithTheta botPoint = basePointZero := by
  classical
  simp [arithTheta_def]

@[simp, grind =]
theorem arithTheta_primePoint (p : ℕ) (hp : p.Prime) :
    arithTheta (primePoint p hp) = zInvPOrderedPoint p hp := by
  classical
  have hne : primePoint p hp ≠ botPoint := primePoint_ne_bot p hp
  rw [arithTheta_def, dite_eq_right_of_eq_false (eq_false hne)]
  have hEx := (eq_bot_or_exists_prime (primePoint p hp)).resolve_left hne
  have heq_pt : primePoint p hp = primePoint hEx.choose hEx.choose_spec.choose :=
    hEx.choose_spec.choose_spec
  have hpq : hEx.choose = p := ((primePoint_inj hp hEx.choose_spec.choose).1 heq_pt).symm
  simp only [zInvPOrderedPoint_def]
  exact congrArg orderedRankOnePoint (congrArg zInvPOrdered hpq)

/-- The map $\theta : \mathrm{Spec}\,\mathbf{Z} \to \mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$
sending the generic point $(0)$ to $[\mathbb{Z}]$ (`picInt`) and each closed prime point $(p)$ to
$[\mathbb{Z}[1/p]]$ (`picZInvP p hp`). -/
@[expose] def picardTheta (x : PrimeSpectrum ℤ) : PicSpecZ := by
  classical
  exact if h : x = botPoint then picInt
    else
      let hEx := (eq_bot_or_exists_prime x).resolve_left h
      picZInvP hEx.choose hEx.choose_spec.choose

/-- Unfolding identity for `picardTheta`. -/
theorem picardTheta_def (x : PrimeSpectrum ℤ) :
    picardTheta x = by
      classical
      exact if h : x = botPoint then picInt
      else
        let hEx := (eq_bot_or_exists_prime x).resolve_left h
        picZInvP hEx.choose hEx.choose_spec.choose := by
  classical
  rfl

@[simp, grind =]
theorem picardTheta_botPoint : picardTheta botPoint = picInt := by
  classical
  simp [picardTheta_def]

@[simp, grind =]
theorem picardTheta_primePoint (p : ℕ) (hp : p.Prime) :
    picardTheta (primePoint p hp) = picZInvP p hp := by
  classical
  have hne : primePoint p hp ≠ botPoint := primePoint_ne_bot p hp
  rw [picardTheta_def, dite_eq_right_of_eq_false (eq_false hne)]
  have hEx := (eq_bot_or_exists_prime (primePoint p hp)).resolve_left hne
  have heq_pt : primePoint p hp = primePoint hEx.choose hEx.choose_spec.choose :=
    hEx.choose_spec.choose_spec
  have hpq : hEx.choose = p := ((primePoint_inj hp hEx.choose_spec.choose).1 heq_pt).symm
  simp only [picZInvP_def]
  exact congrArg (Quotient.mk rankOneSubgroupSetoid) (congrArg zInvPRankOne hpq)

/-- The canonical map $\theta : \mathrm{Spec}\,\mathbf{Z} \to
\mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$ is injective. -/
theorem picardTheta_injective : Function.Injective picardTheta := by
  intro x y hxy
  rcases eq_bot_or_exists_prime x with rfl | ⟨p, hp, rfl⟩ <;>
    rcases eq_bot_or_exists_prime y with rfl | ⟨q, hq, rfl⟩
  · rfl
  · simp only [picardTheta_botPoint, picardTheta_primePoint] at hxy
    exact False.elim (picZInvP_ne_picInt q hq hxy.symm)
  · simp only [picardTheta_botPoint, picardTheta_primePoint] at hxy
    exact False.elim (picZInvP_ne_picInt p hp hxy)
  · simp only [picardTheta_primePoint, picZInvP_inj] at hxy
    subst hxy
    rfl

/-- The map $\kappa : \widehat{\mathbb{N}^\times_0} \to \mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$
extending `orderedRankOneQuotientEquivPicSpecZ` by sending `basePointZero` ($\{0\}$) to `picInt`
($[\mathbb{Z}]$). -/
@[expose] def arithKappa : ArithToposPoint → PicSpecZ
  | none => picInt
  | some q => orderedRankOneQuotientEquivPicSpecZ q

/-- Unfolding identity for `arithKappa`. -/
theorem arithKappa_def (x : ArithToposPoint) :
    arithKappa x = match x with
      | none => picInt
      | some q => orderedRankOneQuotientEquivPicSpecZ q :=
  rfl

@[simp, grind =]
theorem arithKappa_basePointZero : arithKappa basePointZero = picInt :=
  rfl

@[simp, grind =]
theorem arithKappa_orderedRankOnePoint (G : OrderedRankOne) :
    arithKappa (orderedRankOnePoint G) = Quotient.mk rankOneSubgroupSetoid G.subgroup :=
  rfl

@[simp]
theorem arithKappa_zInvPOrderedPoint (p : ℕ) (hp : p.Prime) :
    arithKappa (zInvPOrderedPoint p hp) = picZInvP p hp :=
  rfl

/-- Commutativity of the affine arithmetic-topos diagram:
$\kappa \circ \Theta = \theta$. -/
theorem arithKappa_comp_arithTheta : arithKappa ∘ arithTheta = picardTheta := by
  funext x
  rcases eq_bot_or_exists_prime x with rfl | ⟨p, hp, rfl⟩ <;> simp

/-- Pointwise form of `arithKappa_comp_arithTheta`. -/
theorem arithKappa_arithTheta (x : PrimeSpectrum ℤ) :
    arithKappa (arithTheta x) = picardTheta x :=
  congrFun arithKappa_comp_arithTheta x

/-- The map $\Theta : \mathrm{Spec}\,\mathbf{Z} \to \widehat{\mathbb{N}^\times_0}$ is injective. -/
theorem arithTheta_injective : Function.Injective arithTheta := by
  intro x y hxy
  apply picardTheta_injective
  rw [← arithKappa_arithTheta x, ← arithKappa_arithTheta y, hxy]

/-- The map $\kappa : \widehat{\mathbb{N}^\times_0} \to \mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z})$
is surjective, restricting on `some` to the bijection `orderedRankOneQuotientEquivPicSpecZ`. -/
theorem arithKappa_surjective : Function.Surjective arithKappa := by
  intro c
  refine ⟨some (orderedRankOneQuotientEquivPicSpecZ.symm c), ?_⟩
  change orderedRankOneQuotientEquivPicSpecZ (orderedRankOneQuotientEquivPicSpecZ.symm c) = c
  exact orderedRankOneQuotientEquivPicSpecZ.apply_symm_apply c

/-- The Jacobian decomposition $\mathrm{Jac}(\overline{\mathrm{Spec}\,\mathbf{Z}}) =
\mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z}) \times \{\|\cdot\| = 0,\; \|\cdot\| \neq 0\}$, where
`True` represents the nontrivial archimedean seminorm ($\|\cdot\| \neq 0$)
and `False` represents the trivial archimedean seminorm ($\|\cdot\| = 0$). -/
abbrev JacSpecZBar : Type :=
  PicSpecZ × Prop

/-- Unfolding identity for `JacSpecZBar`. -/
theorem jacSpecZBar_def : JacSpecZBar = (PicSpecZ × Prop) :=
  rfl

/-- Points of the extended arithmetic topos $\mathscr{S}_0 = \widehat{\mathbb{N}^\times_0} \times
[\mathbb{P}^1_{\mathbf{F}_1} / \langle \alpha \rangle]$, where `True` records the orbifold
generic point $\eta_\infty$ ($\|\cdot\| \neq 0$) and `False` records the closed point $\gamma$
($\|\cdot\| = 0$). -/
abbrev ExtendedArithToposPoint : Type :=
  ArithToposPoint × Prop

/-- Unfolding identity for `ExtendedArithToposPoint`. -/
theorem extendedArithToposPoint_def : ExtendedArithToposPoint = (ArithToposPoint × Prop) :=
  rfl

/-- Canonical horizontal section $\widehat{\mathbb{N}^\times_0} \hookrightarrow
\widehat{\mathbb{N}^\times_0} \times [\mathbb{P}^1_{\mathbf{F}_1}/\langle\alpha\rangle]$ at
archimedean coordinate `b : Prop` (`True` = $\eta_\infty$, `False` = $\gamma$). -/
@[expose] def arithToposSection (b : Prop) (x : ArithToposPoint) : ExtendedArithToposPoint :=
  (x, b)

@[simp]
theorem arithToposSection_apply (b : Prop) (x : ArithToposPoint) :
    arithToposSection b x = (x, b) :=
  rfl

/-- Canonical horizontal section $\mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z}) \hookrightarrow
\mathrm{Jac}(\overline{\mathrm{Spec}\,\mathbf{Z}})$ at archimedean coordinate `b : Prop`
(`True` = nontrivial seminorm, `False` = trivial seminorm). -/
@[expose] def picardSection (b : Prop) (c : PicSpecZ) : JacSpecZBar :=
  (c, b)

@[simp]
theorem picardSection_apply (b : Prop) (c : PicSpecZ) :
    picardSection b c = (c, b) :=
  rfl

private lemma globalCurveSetoid_eq_cases {a b : PrimeSpectrum ℤ ⊕ Prop}
    (h : globalCurveSetoid.r a b) :
    a = b ∨ (a = Sum.inl botPoint ∧ b = Sum.inr True) ∨
      (a = Sum.inr True ∧ b = Sum.inl botPoint) := by
  have hq : Quotient.mk globalCurveSetoid a = Quotient.mk globalCurveSetoid b := Quotient.sound h
  rcases a with x | p <;> rcases b with y | q
  · rw [← toFin_def, ← toFin_def] at hq
    exact Or.inl (congrArg Sum.inl (toFin_injective hq))
  · rw [← toFin_def, ← toInf_def] at hq
    by_cases hqt : q
    · have hqT : q = True := eq_true hqt
      subst hqT
      rw [toInf_true, ← toFin_botPoint] at hq
      exact Or.inr (Or.inl ⟨congrArg Sum.inl (toFin_injective hq), rfl⟩)
    · have hqF : q = False := eq_false hqt
      subst hqF
      rw [toInf_false] at hq
      exact False.elim (toFin_ne_inftyPoint x hq)
  · rw [← toInf_def, ← toFin_def] at hq
    by_cases hpt : p
    · have hpT : p = True := eq_true hpt
      subst hpT
      rw [toInf_true, ← toFin_botPoint] at hq
      exact Or.inr (Or.inr ⟨rfl, congrArg Sum.inl (toFin_injective hq.symm)⟩)
    · have hpF : p = False := eq_false hpt
      subst hpF
      rw [toInf_false] at hq
      exact False.elim (toFin_ne_inftyPoint y hq.symm)
  · rw [← toInf_def, ← toInf_def] at hq
    exact Or.inl (congrArg Sum.inr (toInf_injective hq))

/-- The extended map $\tilde{\Theta} : \overline{\mathrm{Spec}\,\mathbf{Z}} \to
\widehat{\mathbb{N}^\times_0} \times [\mathbb{P}^1_{\mathbf{F}_1}/\langle\alpha\rangle]$ sending
each finite point `toFin x` to `(arithTheta x, True)` and the archimedean point `inftyPoint` to
`(basePointZero, False)`, glued cleanly along `toFin botPoint = toInf True`. -/
@[expose] def extArithTheta : GlobalCurveSpace → ExtendedArithToposPoint :=
  Quotient.lift
    (Sum.elim (fun x ↦ (arithTheta x, True)) (fun q ↦ (basePointZero, q)))
    (by
      rintro a b hab
      rcases globalCurveSetoid_eq_cases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp [arithTheta_botPoint]
      · simp [arithTheta_botPoint])

/-- Unfolding identity for `extArithTheta`. -/
theorem extArithTheta_def :
    extArithTheta =
      Quotient.lift
        (Sum.elim (fun x ↦ (arithTheta x, True)) (fun q ↦ (basePointZero, q)))
        (by
          rintro a b hab
          rcases globalCurveSetoid_eq_cases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · simp [arithTheta_botPoint]
          · simp [arithTheta_botPoint]) :=
  rfl

@[simp, grind =]
theorem extArithTheta_toFin (x : PrimeSpectrum ℤ) :
    extArithTheta (toFin x) = (arithTheta x, True) := by
  rw [extArithTheta_def, toFin_def]
  rfl

@[simp, grind =]
theorem extArithTheta_toInf (q : Prop) :
    extArithTheta (toInf q) = (basePointZero, q) := by
  rw [extArithTheta_def, toInf_def]
  rfl

@[simp, grind =]
theorem extArithTheta_inftyPoint :
    extArithTheta inftyPoint = (basePointZero, False) := by
  rw [inftyPoint_def, extArithTheta_toInf]

/-- Compatibility of `extArithTheta` with the gluing relation `toFin botPoint = toInf True`. -/
theorem extArithTheta_toFin_botPoint_eq_toInf_true :
    extArithTheta (toFin botPoint) = extArithTheta (toInf True) := by
  simp

/-- Image of the global generic point under `extArithTheta`. -/
@[simp]
theorem extArithTheta_etaGlobal :
    extArithTheta etaGlobal = (basePointZero, True) := by
  rw [etaGlobal_def, extArithTheta_toFin, arithTheta_botPoint]

/-- The extended Jacobian map $\tilde{\theta} : \overline{\mathrm{Spec}\,\mathbf{Z}} \to
\mathrm{Jac}(\overline{\mathrm{Spec}\,\mathbf{Z}})$ sending `toFin x` to `(picardTheta x, True)`
and `inftyPoint` to `(picInt, False)`. -/
@[expose] def jacTheta : GlobalCurveSpace → JacSpecZBar :=
  Quotient.lift
    (Sum.elim (fun x ↦ (picardTheta x, True)) (fun q ↦ (picInt, q)))
    (by
      rintro a b hab
      rcases globalCurveSetoid_eq_cases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp [picardTheta_botPoint]
      · simp [picardTheta_botPoint])

/-- Unfolding identity for `jacTheta`. -/
theorem jacTheta_def :
    jacTheta =
      Quotient.lift
        (Sum.elim (fun x ↦ (picardTheta x, True)) (fun q ↦ (picInt, q)))
        (by
          rintro a b hab
          rcases globalCurveSetoid_eq_cases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · simp [picardTheta_botPoint]
          · simp [picardTheta_botPoint]) :=
  rfl

@[simp, grind =]
theorem jacTheta_toFin (x : PrimeSpectrum ℤ) :
    jacTheta (toFin x) = (picardTheta x, True) := by
  rw [jacTheta_def, toFin_def]
  rfl

@[simp, grind =]
theorem jacTheta_toInf (q : Prop) :
    jacTheta (toInf q) = (picInt, q) := by
  rw [jacTheta_def, toInf_def]
  rfl

@[simp, grind =]
theorem jacTheta_inftyPoint :
    jacTheta inftyPoint = (picInt, False) := by
  rw [inftyPoint_def, jacTheta_toInf]

/-- Compatibility of `jacTheta` with the gluing relation `toFin botPoint = toInf True`. -/
theorem jacTheta_toFin_botPoint_eq_toInf_true :
    jacTheta (toFin botPoint) = jacTheta (toInf True) := by
  simp

/-- Image of the global generic point under `jacTheta`. -/
@[simp]
theorem jacTheta_etaGlobal :
    jacTheta etaGlobal = (picInt, True) := by
  rw [etaGlobal_def, jacTheta_toFin, picardTheta_botPoint]

/-- The extended map $\tilde{\theta} : \overline{\mathrm{Spec}\,\mathbf{Z}} \to
\mathrm{Jac}(\overline{\mathrm{Spec}\,\mathbf{Z}})$ is injective. -/
theorem jacTheta_injective : Function.Injective jacTheta := by
  intro z₁ z₂ h
  rcases eq_etaGlobal_or_inftyPoint_or_exists_prime z₁ with rfl | rfl | ⟨p, hp, rfl⟩ <;>
    rcases eq_etaGlobal_or_inftyPoint_or_exists_prime z₂ with rfl | rfl | ⟨q, hq, rfl⟩
  · rfl
  · have htf : True = False := by simpa using congrArg Prod.snd h
    exact False.elim (htf ▸ trivial)
  · simp only [jacTheta_etaGlobal, jacTheta_toFin, picardTheta_primePoint,
      Prod.mk.injEq] at h
    exact False.elim (picZInvP_ne_picInt q hq h.1.symm)
  · have hft : False = True := by simpa using congrArg Prod.snd h
    exact False.elim (hft.symm ▸ trivial)
  · rfl
  · have hft : False = True := by simpa using congrArg Prod.snd h
    exact False.elim (hft.symm ▸ trivial)
  · simp only [jacTheta_etaGlobal, jacTheta_toFin, picardTheta_primePoint,
      Prod.mk.injEq] at h
    exact False.elim (picZInvP_ne_picInt p hp h.1)
  · have htf : True = False := by simpa using congrArg Prod.snd h
    exact False.elim (htf ▸ trivial)
  · simp only [jacTheta_toFin, picardTheta_primePoint, Prod.mk.injEq, picZInvP_inj] at h
    exact congrArg toFin ((primePoint_inj hp hq).2 h.1)

/-- The extended projection $\tilde{\kappa} = \kappa \times \pi : \mathscr{S}_0 \to
\mathrm{Jac}(\overline{\mathrm{Spec}\,\mathbf{Z}})$. -/
@[expose] def extArithKappa : ExtendedArithToposPoint → JacSpecZBar :=
  Prod.map arithKappa id

/-- Unfolding identity for `extArithKappa`. -/
theorem extArithKappa_def : extArithKappa = Prod.map arithKappa id :=
  rfl

@[simp, grind =]
theorem extArithKappa_apply (x : ArithToposPoint) (q : Prop) :
    extArithKappa (x, q) = (arithKappa x, q) :=
  rfl

/-- Commutativity of the right vertical triangle in the extended diagram:
$\tilde{\kappa} \circ \tilde{\Theta} = \tilde{\theta}$. -/
theorem extArithKappa_comp_extArithTheta :
    extArithKappa ∘ extArithTheta = jacTheta := by
  funext z
  rcases eq_etaGlobal_or_inftyPoint_or_exists_prime z with rfl | rfl | ⟨p, hp, rfl⟩ <;> simp

/-- Pointwise form of `extArithKappa_comp_extArithTheta`. -/
theorem extArithKappa_extArithTheta (z : GlobalCurveSpace) :
    extArithKappa (extArithTheta z) = jacTheta z :=
  congrFun extArithKappa_comp_extArithTheta z

/-- The extended map $\tilde{\Theta} : \overline{\mathrm{Spec}\,\mathbf{Z}} \to \mathscr{S}_0$
is injective. -/
theorem extArithTheta_injective : Function.Injective extArithTheta := by
  intro z₁ z₂ h
  apply jacTheta_injective
  rw [← extArithKappa_extArithTheta z₁, ← extArithKappa_extArithTheta z₂, h]

/-- Upper square of the extended diagram: $\tilde{\Theta}$ restricts on finite points to $\Theta$
composed with the nontrivial-seminorm section `arithToposSection True`. -/
theorem extArithTheta_comp_toFin :
    extArithTheta ∘ toFin = arithToposSection True ∘ arithTheta := by
  funext x
  simp

/-- Outer right-hand square of the extended diagram: $\tilde{\theta}$ restricts on finite points to
$\theta$ composed with `picardSection True`. -/
theorem jacTheta_comp_toFin :
    jacTheta ∘ toFin = picardSection True ∘ picardTheta := by
  funext x
  simp

/-- Lower square of the extended diagram: $\tilde{\kappa}$ intertwines the canonical sections of
$\widehat{\mathbb{N}^\times_0} \rightrightarrows \mathscr{S}_0$ and
$\mathrm{Pic}(\mathrm{Spec}\,\mathbf{Z}) \rightrightarrows
\mathrm{Jac}(\overline{\mathrm{Spec}\,\mathbf{Z}})$ for both archimedean coordinates
`b : Prop`. -/
theorem extArithKappa_comp_arithToposSection (b : Prop) :
    extArithKappa ∘ arithToposSection b = picardSection b ∘ arithKappa :=
  rfl

/-- Lower-square compatibility on the nontrivial-seminorm ($\eta_\infty$, `True`) horizontal
inclusion. -/
theorem extArithKappa_comp_arithToposSection_true :
    extArithKappa ∘ arithToposSection True = picardSection True ∘ arithKappa :=
  rfl

/-- Lower-square compatibility on the trivial-seminorm ($\gamma$, `False`) horizontal
inclusion. -/
theorem extArithKappa_comp_arithToposSection_false :
    extArithKappa ∘ arithToposSection False = picardSection False ∘ arithKappa :=
  rfl

/-- The archimedean closed point `inftyPoint` maps under $\tilde{\Theta}$ to the trivial-seminorm
section at `arithTheta botPoint = basePointZero`. -/
theorem extArithTheta_inftyPoint_eq_section :
    extArithTheta inftyPoint = arithToposSection False (arithTheta botPoint) := by
  simp

/-- The archimedean closed point `inftyPoint` maps under $\tilde{\theta}$ to the trivial-seminorm
section at `picardTheta botPoint = picInt`. -/
theorem jacTheta_inftyPoint_eq_section :
    jacTheta inftyPoint = picardSection False (picardTheta botPoint) := by
  simp

/-- Projecting `extArithTheta ∘ toFin` onto the finite arithmetic-topos factor recovers
`arithTheta`. -/
theorem fst_comp_extArithTheta_comp_toFin :
    Prod.fst ∘ extArithTheta ∘ toFin = arithTheta := by
  funext x
  simp

/-- Projecting `jacTheta ∘ toFin` onto the Picard factor recovers `picardTheta`. -/
theorem fst_comp_jacTheta_comp_toFin :
    Prod.fst ∘ jacTheta ∘ toFin = picardTheta := by
  funext x
  simp

end Papers.arxiv_2609_00299

end
