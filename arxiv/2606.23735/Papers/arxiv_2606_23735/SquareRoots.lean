module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "N-ary groups of
   panmagic permutations from the Post coset theorem", arXiv:2606.23735,
   https://arxiv.org/abs/2606.23735, DOI: https://doi.org/10.1016/j.disc.2025.114467. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Modular Square Roots of Unity and CRT Panmagic-Preserving Criteria

This module formalizes the modular square roots of unity and panmagic-unit stabilizer criteria
from Section 5 (`\label{PMagPres}`) of Sergiy Koshkin and Jaeho Lee, *$N$-ary groups of panmagic
permutations from the Post coset theorem* (`arXiv:2606.23735`):
1. **Square roots and lifted square roots of unity**: `sqHom`, `unitSqrtOne` ($\sqrt{1}_n$),
   `liftedUnitSqrtOne` ($\sqrt{1}_n^\#$), prime-power root classification ($\{\pm 1\}$ for odd prime
   powers), squarefree collapse, and exact cardinalities $2^{\omega(n)}$ and
   $(n / \mathrm{rad}(n)) \cdot 2^{\omega(n)}$.
2. **CRT criteria for panmagic units and stabilizers**: prime-factor characterization of
   $a^2 - 1 \in (\mathbb{Z}/n\mathbb{Z})^\times$, `\label{PmagStab}`, `\label{PanRad}`, and power
   descent `(a^i)^2 - 1` invertible $\implies$ `a^2 - 1` invertible.

## Main declarations

- `Papers.«arxiv-2606.23735».sqHom`, `Papers.«arxiv-2606.23735».unitSqrtOne`,
  `Papers.«arxiv-2606.23735».liftedUnitSqrtOne`,
  `Papers.«arxiv-2606.23735».unitSqrtOne_le_liftedUnitSqrtOne`,
  `Papers.«arxiv-2606.23735».liftedUnitSqrtOne_eq_unitSqrtOne_of_squarefree`,
  `Papers.«arxiv-2606.23735».mem_unitSqrtOne_prime_pow_iff`,
  `Papers.«arxiv-2606.23735».natCard_unitSqrtOne`,
  `Papers.«arxiv-2606.23735».natCard_liftedUnitSqrtOne`.
- `Papers.«arxiv-2606.23735».isUnit_sq_sub_one_iff_forall_primeFactors`,
  `Papers.«arxiv-2606.23735».mem_liftedUnitSqrtOne_iff_forall_primeFactors`,
  `Papers.«arxiv-2606.23735».forall_isUnit_mul_sq_sub_one_iff`,
  `Papers.«arxiv-2606.23735».forall_isUnit_mul_sq_sub_one_iff_mem_liftedUnitSqrtOne`,
  `Papers.«arxiv-2606.23735».isUnit_sq_sub_one_of_pow`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 5
  (`\label{PMagPres}`):
  - `\label{PmagStab}`: `forall_isUnit_mul_sq_sub_one_iff`.
  - `\label{PanRad}`: `forall_isUnit_mul_sq_sub_one_iff_mem_liftedUnitSqrtOne`.
  - Modular and lifted square roots of unity (lines 322–331): `sqHom`, `unitSqrtOne`,
    `liftedUnitSqrtOne`, `unitSqrtOne_le_liftedUnitSqrtOne`,
    `liftedUnitSqrtOne_eq_unitSqrtOne_of_squarefree`, `mem_unitSqrtOne_prime_pow_iff`,
    `natCard_unitSqrtOne`, `natCard_liftedUnitSqrtOne`.
  - Section 6 (`\eqref{a^2k-1}`): `isUnit_sq_sub_one_of_pow`.
-/

public section

namespace Papers.arxiv_2606_23735

private lemma castHom_eq_val_cast {d n : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    ZMod.castHom hd (ZMod d) x = (x.val : ZMod d) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  simp

private lemma coe_unitsMap_eq_val_cast {d n : ℕ} [NeZero n] (hd : d ∣ n) (a : (ZMod n)ˣ) :
    ((ZMod.unitsMap hd a : (ZMod d)ˣ) : ZMod d) = ((a : ZMod n).val : ZMod d) := by
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, castHom_eq_val_cast]

private noncomputable def unitsEquivPi {n : ℕ} (hn : n ≠ 0) :
    (ZMod n)ˣ ≃* ((p : n.primeFactors) → (ZMod (p.1 ^ n.factorization p.1))ˣ) :=
  (Units.mapEquiv (ZMod.equivPi n hn).toMulEquiv).trans MulEquiv.piUnits

private lemma unitsEquivPi_apply {n : ℕ} (hn : n ≠ 0) (a : (ZMod n)ˣ) (p : n.primeFactors) :
    unitsEquivPi hn a p = ZMod.unitsMap (Nat.ordProj_dvd n p.1) a := by
  ext
  have hhom : (Pi.evalRingHom (fun q : n.primeFactors ↦ ZMod (q.1 ^ n.factorization q.1)) p).comp
      (ZMod.equivPi n hn).toRingHom =
      ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) :=
    Subsingleton.elim _ _
  exact DFunLike.congr_fun hhom (a : ZMod n)

private lemma totient_eq_div_radical_mul_totient_radical (n : ℕ) :
    n.totient = (n / UniqueFactorizationMonoid.radical n) *
      (UniqueFactorizationMonoid.radical n).totient := by
  set R := UniqueFactorizationMonoid.radical n
  rw [Nat.totient_eq_div_primeFactors_mul n, Nat.totient_eq_div_primeFactors_mul R,
    Nat.primeFactors_radical, ← Nat.radical_eq_prod_primeFactors,
    Nat.div_self (Nat.pos_of_ne_zero UniqueFactorizationMonoid.radical_ne_zero), one_mul]

private lemma odd_radical_of_odd {n : ℕ} (hn : Odd n) :
    Odd (UniqueFactorizationMonoid.radical n) :=
  hn.of_dvd_nat UniqueFactorizationMonoid.radical_dvd_self

private lemma odd_of_not_two_dvd {n : ℕ} (h2 : ¬ 2 ∣ n) : Odd n :=
  Nat.not_even_iff_odd.mp fun he ↦ h2 (even_iff_two_dvd.mp he)

private lemma prime_ne_two_of_odd {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : p ≠ 2 := by
  rintro rfl
  exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))

private lemma factorization_ne_zero_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n.factorization p ≠ 0 := by
  obtain ⟨hprime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have := (hprime.dvd_iff_one_le_factorization hn0).mp hdvd; omega

private lemma neg_one_ne_one_units {n : ℕ} (hn : 3 ≤ n) : (-1 : (ZMod n)ˣ) ≠ 1 := by
  intro h
  have hval : (-1 : ZMod n) = 1 := congr_arg Units.val h
  have h20 : (2 : ZMod n) = 0 := by
    calc (2 : ZMod n) = 1 + 1 := by ring
      _ = -1 + 1 := by nth_rw 1 [← hval]
      _ = 0 := neg_add_cancel 1
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h20); omega

/-! ### Modular square roots and lifted square roots of unity -/

/-- The squaring endomorphism $a \mapsto a^2$ of $(\mathbb{Z}/n\mathbb{Z})^\times$. -/
def sqHom (n : ℕ) : (ZMod n)ˣ →* (ZMod n)ˣ := powMonoidHom 2

lemma sqHom_def (n : ℕ) : sqHom n = powMonoidHom 2 := by rfl

@[simp, grind =]
lemma sqHom_apply {n : ℕ} (a : (ZMod n)ˣ) : sqHom n a = a ^ 2 := by rfl

/-- The subgroup $\sqrt{1}_n = \{a \in (\mathbb{Z}/n\mathbb{Z})^\times \mid a^2 = 1\}$ of modular
square roots of unity, defined as the kernel of `sqHom n`. -/
def unitSqrtOne (n : ℕ) : Subgroup (ZMod n)ˣ := (sqHom n).ker

lemma unitSqrtOne_def (n : ℕ) : unitSqrtOne n = (sqHom n).ker := by rfl

@[simp, grind =]
lemma mem_unitSqrtOne_iff {n : ℕ} {a : (ZMod n)ˣ} : a ∈ unitSqrtOne n ↔ a ^ 2 = 1 := by rfl

/-- The subgroup $\sqrt{1}_n^\# = \{a \in (\mathbb{Z}/n\mathbb{Z})^\times \mid
a^2 \equiv 1 \pmod{\mathrm{rad}(n)}\}$ of lifted modular square roots of unity, defined as the
preimage of `unitSqrtOne (UniqueFactorizationMonoid.radical n)` along reduction modulo the
radical. -/
noncomputable def liftedUnitSqrtOne (n : ℕ) : Subgroup (ZMod n)ˣ :=
  (unitSqrtOne (UniqueFactorizationMonoid.radical n)).comap
    (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self)

lemma liftedUnitSqrtOne_def (n : ℕ) :
    liftedUnitSqrtOne n =
      (unitSqrtOne (UniqueFactorizationMonoid.radical n)).comap
        (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self) := by rfl

@[simp, grind =]
lemma mem_liftedUnitSqrtOne_iff {n : ℕ} {a : (ZMod n)ˣ} :
    a ∈ liftedUnitSqrtOne n ↔
      (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2 = 1 := by rfl

/-- Every modular square root of unity is a lifted modular square root of unity:
$\sqrt{1}_n \le \sqrt{1}_n^\#$. -/
theorem unitSqrtOne_le_liftedUnitSqrtOne (n : ℕ) : unitSqrtOne n ≤ liftedUnitSqrtOne n := fun _ h ↦
  mem_liftedUnitSqrtOne_iff.mpr (by rw [← map_pow, mem_unitSqrtOne_iff.mp h, map_one])

/-- When $n$ is squarefree, $\sqrt{1}_n^\# = \sqrt{1}_n$. -/
theorem liftedUnitSqrtOne_eq_unitSqrtOne_of_squarefree {n : ℕ} (hn : Squarefree n) :
    liftedUnitSqrtOne n = unitSqrtOne n := by
  have hrad : UniqueFactorizationMonoid.radical n = n :=
    Nat.dvd_antisymm UniqueFactorizationMonoid.radical_dvd_self
      (((isRadical_iff_squarefree_of_ne_zero hn.ne_zero).mpr hn).dvd_radical hn.ne_zero)
  have hgen : ∀ (d : ℕ) (hd : d ∣ n), d = n → ∀ a : (ZMod n)ˣ,
      (ZMod.unitsMap hd a) ^ 2 = 1 ↔ a ^ 2 = 1 := by rintro d hd rfl a; simp
  exact Subgroup.ext (hgen _ UniqueFactorizationMonoid.radical_dvd_self hrad)

/-- Modulo any power $p^\alpha$ of an odd prime $p$, the only square roots of unity in
$(\mathbb{Z}/p^\alpha\mathbb{Z})^\times$ are $1$ and $-1$. -/
theorem mem_unitSqrtOne_prime_pow_iff {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a : (ZMod (p ^ α))ˣ} :
    a ∈ unitSqrtOne (p ^ α) ↔ a = 1 ∨ a = -1 := by
  rw [mem_unitSqrtOne_iff]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  rcases eq_or_ne α 0 with rfl | hα
  · have : Subsingleton (ZMod (p ^ 0))ˣ := by rw [pow_zero]; infer_instance
    exact Or.inl (Subsingleton.elim a 1)
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  set z : ℤ := ((a : ZMod (p ^ α)).val : ℤ)
  have hsq : (((z - 1) * (z + 1) : ℤ) : ZMod (p ^ α)) = 0 := by
    dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    calc ((a : ZMod (p ^ α)) - 1) * ((a : ZMod (p ^ α)) + 1)
        = ((a ^ 2 : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) - 1 := by simp; ring
      _ = 0 := by rw [h]; simp
  have hdvd : ((p : ℤ) ^ α) ∣ (z - 1) * (z + 1) := by
    simpa [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsq
  have hnotboth : ¬ ((p : ℤ) ∣ z - 1 ∧ (p : ℤ) ∣ z + 1) := fun ⟨h1, h2⟩ ↦ by
    have hp_le : (p : ℤ) ≤ 2 :=
      Int.le_of_dvd (by decide : (0 : ℤ) < 2) (by simpa using dvd_sub h2 h1)
    have := hp.two_le; omega
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hpz1 : (p : ℤ) ∣ z - 1
  · have hcop : IsCoprime ((p : ℤ) ^ α) (z + 1) :=
      (hp_int.coprime_iff_not_dvd.mpr fun h2 ↦ hnotboth ⟨hpz1, h2⟩).pow_left
    have hz1 : ((z - 1 : ℤ) : ZMod (p ^ α)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]; exact hcop.dvd_of_dvd_mul_right hdvd
    exact Or.inl (Units.ext (sub_eq_zero.mp (by simpa [z, ZMod.natCast_zmod_val] using hz1)))
  · have hcop : IsCoprime ((p : ℤ) ^ α) (z - 1) := (hp_int.coprime_iff_not_dvd.mpr hpz1).pow_left
    have hz2 : ((z + 1 : ℤ) : ZMod (p ^ α)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]; exact hcop.dvd_of_dvd_mul_left hdvd
    exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left
      (by simpa [z, ZMod.natCast_zmod_val] using hz2)))

private lemma natCard_unitSqrtOne_prime_pow {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hα : α ≠ 0) :
    Nat.card (unitSqrtOne (p ^ α)) = 2 := by
  have hp3 : 3 ≤ p ^ α := le_trans (by have := hp.two_le; omega) (Nat.le_self_pow hα p)
  have hne : (-1 : (ZMod (p ^ α))ˣ) ≠ 1 := neg_one_ne_one_units hp3
  let e : Bool ≃ unitSqrtOne (p ^ α) :=
    { toFun := fun b ↦ if b then ⟨1, by simp⟩ else ⟨-1, by simp⟩
      invFun := fun x ↦ decide (x.1 = 1)
      left_inv := fun b ↦ by cases b <;> simp [hne]
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases (mem_unitSqrtOne_prime_pow_iff hp hp2).mp hx with rfl | rfl <;> simp [hne] }
  simpa using (Nat.card_congr e).symm

/-- For every odd natural number $n$, $\sqrt{1}_n$ has cardinality $2^{\omega(n)}$. -/
theorem natCard_unitSqrtOne {n : ℕ} (hn : Odd n) :
    Nat.card (unitSqrtOne n) = 2 ^ n.primeFactors.card := by
  let e := unitsEquivPi hn.pos.ne'
  let f : unitSqrtOne n ≃* ((p : n.primeFactors) → unitSqrtOne (p.1 ^ n.factorization p.1)) :=
    { toFun := fun x p ↦ ⟨e x.1 p, by
        have hx2 : (e x.1) ^ 2 = 1 := by rw [← map_pow, mem_unitSqrtOne_iff.mp x.2, map_one]
        simpa using congr_fun hx2 p⟩
      invFun := fun y ↦ ⟨e.symm (fun p ↦ (y p).1), by
        rw [mem_unitSqrtOne_iff, ← map_pow]
        have hy : (fun p ↦ (y p).1) ^ 2 = 1 := funext fun p ↦ mem_unitSqrtOne_iff.mp (y p).2
        rw [hy, map_one]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ funext fun p ↦ Subtype.ext (congr_fun (e.apply_symm_apply _) p)
      map_mul' := fun x y ↦ funext fun p ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr f.toEquiv, Nat.card_pi]
  calc ∏ p : n.primeFactors, Nat.card (unitSqrtOne (p.1 ^ n.factorization p.1))
      = ∏ _p : n.primeFactors, 2 := Finset.prod_congr rfl fun ⟨p, hp⟩ _ ↦
          natCard_unitSqrtOne_prime_pow (Nat.prime_of_mem_primeFactors hp)
            (prime_ne_two_of_odd hn hp) (factorization_ne_zero_of_mem_primeFactors hp)
    _ = 2 ^ n.primeFactors.card := by simp

/-- For every odd natural number $n$, $\sqrt{1}_n^\#$ has cardinality
$(n / \mathrm{rad}(n)) \cdot 2^{\omega(n)}$. -/
theorem natCard_liftedUnitSqrtOne {n : ℕ} (hn : Odd n) :
    Nat.card (liftedUnitSqrtOne n) =
      (n / UniqueFactorizationMonoid.radical n) * 2 ^ n.primeFactors.card := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  set R := UniqueFactorizationMonoid.radical n
  have hRodd : Odd R := odd_radical_of_odd hn
  have : NeZero R := ⟨hRodd.pos.ne'⟩
  have hidx : (liftedUnitSqrtOne n).index = (unitSqrtOne R).index :=
    Subgroup.index_comap_of_surjective (unitSqrtOne R)
      (ZMod.unitsMap_surjective UniqueFactorizationMonoid.radical_dvd_self)
  have hmul1 := Subgroup.card_mul_index (liftedUnitSqrtOne n)
  have hmul2 := Subgroup.card_mul_index (unitSqrtOne R)
  have hcardG : Nat.card (ZMod n)ˣ = n.totient :=
    Nat.card_eq_fintype_card.trans (ZMod.card_units_eq_totient n)
  have hcardR : Nat.card (ZMod R)ˣ = R.totient :=
    Nat.card_eq_fintype_card.trans (ZMod.card_units_eq_totient R)
  have hidx_pos : 0 < (unitSqrtOne R).index :=
    Nat.pos_of_mul_pos_left (hmul2.symm ▸ hcardR.symm ▸ Nat.totient_pos.mpr hRodd.pos)
  have heq : Nat.card (liftedUnitSqrtOne n) * (unitSqrtOne R).index =
      ((n / R) * Nat.card (unitSqrtOne R)) * (unitSqrtOne R).index := by
    rw [← hidx, hmul1, hcardG, totient_eq_div_radical_mul_totient_radical n]
    dsimp [R]; rw [← hcardR, ← hmul2, hidx, mul_assoc]
  rw [Nat.mul_right_cancel hidx_pos heq, natCard_unitSqrtOne hRodd, Nat.primeFactors_radical]

/-! ### CRT prime-factor criteria for panmagic units and their stabilizer -/

/-- For $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ ($n \neq 0$), $a^2 - 1$ is a unit modulo $n$ iff
$a^2 \not\equiv 1 \pmod p$ for every prime factor $p$ of $n$. -/
theorem isUnit_sq_sub_one_iff_forall_primeFactors {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    IsUnit ((a : ZMod n) ^ 2 - 1) ↔
      ∀ p ∈ n.primeFactors, ((a : ZMod n).val : ZMod p) ^ 2 ≠ 1 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  set x : ZMod n := (a : ZMod n) ^ 2 - 1
  have hx_mod : ∀ {p : ℕ} (hd : p ∣ n), (x.val : ZMod p) = ((a : ZMod n).val : ZMod p) ^ 2 - 1 :=
    fun hd ↦ by
      rw [← castHom_eq_val_cast hd x, show x = (a : ZMod n) ^ 2 - 1 from rfl, map_sub, map_pow,
        map_one, castHom_eq_val_cast hd]
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  refine ⟨fun hcop p hp heq ↦ ?_, fun hall ↦ ?_⟩
  · have hdvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hx0 : (x.val : ZMod p) = 0 := by rw [hx_mod hdvd_n, heq, sub_self]
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactors hp, (ZMod.natCast_eq_zero_iff x.val p).mp hx0, hdvd_n⟩ hcop
  · rw [Nat.Coprime, ← Nat.dvd_one]
    by_contra hnot
    obtain ⟨p, hprime, hp_gcd⟩ := Nat.exists_prime_and_dvd (mt Nat.dvd_one.mpr hnot)
    have hdvd_x : p ∣ x.val := dvd_trans hp_gcd (Nat.gcd_dvd_left x.val n)
    have hdvd_n : p ∣ n := dvd_trans hp_gcd (Nat.gcd_dvd_right x.val n)
    have hx0 : (x.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x.val p).mpr hdvd_x
    rw [hx_mod hdvd_n, sub_eq_zero] at hx0
    exact hall p (Nat.mem_primeFactors.mpr ⟨hprime, hdvd_n, hn0⟩) hx0

/-- A unit $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ ($n \neq 0$) belongs to $\sqrt{1}_n^\#$ iff
$u^2 \equiv 1 \pmod p$ for every prime factor $p$ of $n$. -/
theorem mem_liftedUnitSqrtOne_iff_forall_primeFactors {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    u ∈ liftedUnitSqrtOne n ↔
      ∀ p ∈ n.primeFactors, ((u : ZMod n).val : ZMod p) ^ 2 = 1 := by
  set R := UniqueFactorizationMonoid.radical n
  have : NeZero R := ⟨UniqueFactorizationMonoid.radical_ne_zero⟩
  rw [mem_liftedUnitSqrtOne_iff, Units.ext_iff]; push_cast; rw [coe_unitsMap_eq_val_cast]
  refine ⟨fun h p hp ↦ ?_, fun hall ↦ ?_⟩
  · have hpR : p ∣ R :=
      (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible
        (Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)).irreducible (NeZero.ne n)).mpr
        (Nat.dvd_of_mem_primeFactors hp)
    have hhom := congr_arg (ZMod.castHom hpR (ZMod p)) h
    rwa [map_pow, map_natCast, map_one] at hhom
  · have hsub : (((((u : ZMod n).val : ℤ) ^ 2 : ℤ)) : ZMod R) = ((1 : ℤ) : ZMod R) := by
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      dsimp [R]; rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod]
      refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq).cast) fun p hp ↦ ?_
      have hmod : (((((u : ZMod n).val : ℤ) ^ 2 : ℤ)) : ZMod p) = ((1 : ℤ) : ZMod p) := by
        simpa using hall p hp
      exact Int.ModEq.dvd ((ZMod.intCast_eq_intCast_iff _ _ p).mp hmod)
    simpa using hsub

/-- When $2 \nmid n$ and $3 \nmid n$, $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ preserves the
invertibility of $a^2 - 1$ on all units $a$ iff $u^2 \equiv 1 \pmod p$ for all $p \mid n$. -/
theorem forall_isUnit_mul_sq_sub_one_iff {n : ℕ} (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) (u : (ZMod n)ˣ) :
    (∀ a : (ZMod n)ˣ, IsUnit ((a : ZMod n) ^ 2 - 1) →
      IsUnit (((u * a : (ZMod n)ˣ) : ZMod n) ^ 2 - 1)) ↔
      ∀ p ∈ n.primeFactors, ((u : ZMod n).val : ZMod p) ^ 2 = 1 := by
  have hn0 : n ≠ 0 := (odd_of_not_two_dvd h2).pos.ne'
  have : NeZero n := ⟨hn0⟩
  have hmul_cast : ∀ (v w : (ZMod n)ˣ) {p : ℕ} (hp : p ∈ n.primeFactors),
      (((v * w : (ZMod n)ˣ) : ZMod n).val : ZMod p) =
        ((v : ZMod n).val : ZMod p) * ((w : ZMod n).val : ZMod p) := fun v w _ hp ↦ by
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [← castHom_eq_val_cast hd, Units.val_mul, map_mul, castHom_eq_val_cast, castHom_eq_val_cast]
  have hinv_cast : ∀ {p : ℕ} (hp : p ∈ n.primeFactors),
      ((u : ZMod n).val : ZMod p) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ZMod p) = 1 :=
    fun {p} hp ↦ by
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [← castHom_eq_val_cast hd, ← castHom_eq_val_cast hd, ← map_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, map_one]
  refine ⟨fun hpres q hq ↦ ?_, fun hu a ha ↦ ?_⟩
  · by_contra hq_ne
    let e := unitsEquivPi hn0
    have h2cop : ∀ p : n.primeFactors, Nat.Coprime 2 (p.1 ^ n.factorization p.1) := fun ⟨p, hp⟩ ↦
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2p ↦
        h2 (dvd_trans h2p (Nat.dvd_of_mem_primeFactors hp))).pow_right _
    let b : (p : n.primeFactors) → (ZMod (p.1 ^ n.factorization p.1))ˣ := fun p ↦
      if p.1 = q then (ZMod.unitsMap (Nat.ordProj_dvd n p.1) u)⁻¹
      else ZMod.unitOfCoprime 2 (h2cop p)
    let a : (ZMod n)ˣ := e.symm b
    have ha_mod_p : ∀ p : n.primeFactors, ((a : ZMod n).val : ZMod p.1) =
        if p.1 = q then (((u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ZMod p.1) else (2 : ZMod p.1) := by
      intro ⟨p, hp⟩; dsimp only
      have hdiv1 : p ∣ p ^ n.factorization p :=
        dvd_pow_self p (factorization_ne_zero_of_mem_primeFactors hp)
      have hdiv2 : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
      have ha_c : ZMod.unitsMap hdiv2 a = b ⟨p, hp⟩ := by
        rw [← unitsEquivPi_apply hn0 a ⟨p, hp⟩]; exact congr_fun (e.apply_symm_apply b) ⟨p, hp⟩
      have hu_eq := congr_arg (fun x : (ZMod p)ˣ ↦ (x : ZMod p))
        (congr_arg (ZMod.unitsMap hdiv1) ha_c)
      rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp hdiv1 hdiv2,
        coe_unitsMap_eq_val_cast (dvd_trans hdiv1 hdiv2)] at hu_eq
      dsimp [b] at hu_eq
      split_ifs at hu_eq ⊢ with hpq
      · rw [map_inv, ← MonoidHom.comp_apply, ZMod.unitsMap_comp] at hu_eq
        rw [hu_eq, ← map_inv, coe_unitsMap_eq_val_cast]
      · rw [hu_eq, ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.coe_unitOfCoprime,
          map_natCast]; rfl
    have ha_pan : IsUnit ((a : ZMod n) ^ 2 - 1) := by
      rw [isUnit_sq_sub_one_iff_forall_primeFactors]; intro p hp
      have hmod := ha_mod_p ⟨p, hp⟩; dsimp at hmod
      split_ifs at hmod with hpq
      · subst hpq; rw [hmod]; intro hsq1; refine hq_ne ?_
        calc ((u : ZMod n).val : ZMod p) ^ 2
            = (((u : ZMod n).val : ZMod p) *
                (((u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ZMod p)) ^ 2 := by rw [mul_pow, hsq1, mul_one]
          _ = 1 := by rw [hinv_cast hp, one_pow]
      · rw [hmod]; intro h41
        have h30 : (3 : ZMod p) = 0 := by
          calc (3 : ZMod p) = (2 : ZMod p) ^ 2 - 1 := by ring
            _ = 0 := by rw [h41, sub_self]
        have hp_eq_3 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
          Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h30)
        exact h3 (hp_eq_3 ▸ Nat.dvd_of_mem_primeFactors hp)
    have hua_pan := (isUnit_sq_sub_one_iff_forall_primeFactors (u * a)).mp (hpres a ha_pan)
    have hqa := ha_mod_p ⟨q, hq⟩; simp only [↓reduceIte] at hqa
    exact hua_pan q hq (by rw [hmul_cast u a hq, hqa, hinv_cast hq, one_pow])
  · rw [isUnit_sq_sub_one_iff_forall_primeFactors] at ha ⊢
    intro p hp; rw [hmul_cast u a hp, mul_pow, hu p hp, one_mul]; exact ha p hp

/-- When $2 \nmid n$ and $3 \nmid n$, $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ preserves the
invertibility of $a^2 - 1$ on all units $a$ iff $u \in \sqrt{1}_n^\#$. -/
theorem forall_isUnit_mul_sq_sub_one_iff_mem_liftedUnitSqrtOne {n : ℕ} (h2 : ¬ 2 ∣ n)
    (h3 : ¬ 3 ∣ n) (u : (ZMod n)ˣ) :
    (∀ a : (ZMod n)ˣ, IsUnit ((a : ZMod n) ^ 2 - 1) →
      IsUnit (((u * a : (ZMod n)ˣ) : ZMod n) ^ 2 - 1)) ↔
      u ∈ liftedUnitSqrtOne n := by
  have : NeZero n := ⟨(odd_of_not_two_dvd h2).pos.ne'⟩
  rw [forall_isUnit_mul_sq_sub_one_iff h2 h3, mem_liftedUnitSqrtOne_iff_forall_primeFactors]

/-- If $(a^i)^2 - 1$ is a unit in $\mathbb{Z}/n\mathbb{Z}$, then $a^2 - 1$ is also a unit. -/
theorem isUnit_sq_sub_one_of_pow {n : ℕ} {a : (ZMod n)ˣ} {i : ℕ}
    (h : IsUnit (((a ^ i : (ZMod n)ˣ) : ZMod n) ^ 2 - 1)) :
    IsUnit ((a : ZMod n) ^ 2 - 1) := by
  refine isUnit_of_dvd_unit ?_ h
  rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul]
  simpa using sub_dvd_pow_sub_pow ((a : ZMod n) ^ 2) 1 i

end Papers.arxiv_2606_23735
