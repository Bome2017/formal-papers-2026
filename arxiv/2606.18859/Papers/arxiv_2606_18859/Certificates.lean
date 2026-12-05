module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassane Bakkaoui, "Unconditional Primality
   Certificates for the Hexagonal 3-smooth Family p = 3m(m+1) + 1: Deterministic Pocklington
   Witnesses and Arithmetic Filters", arXiv:2606.18859 (v1), https://arxiv.org/abs/2606.18859.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18859.CubicCharacter
public import Papers.arxiv_2606_18859.Defs
public import Papers.arxiv_2606_18859.PocklingtonFilters
public import Papers.arxiv_2606_18859.WitnessTwo

import PaperLib.NumberTheory.Pseudoprime.Pocklington
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-!
# Deterministic Witness Selection and Certificate Verification

This module formalizes the deterministic witness-selection rule (Corollary 4.9) for the hexagonal
$3$-smooth Pocklington family $p(a, b) = 3m(m + 1) + 1$ with $m(a, b) = 2^a 3^b - 1$, proves that
the fixed pair $(w_2, w_3) = (5, 7)$ is not universally valid across all primes of the subfamily,
establishes the exact count $2(p - 1)/3$ of cubic non-residues in $(\mathbb{Z}/p\mathbb{Z})^\times$
for primes $p \equiv 1 \pmod{3}$, constructs the least cubic non-residue selector $w_3(a, b)$,
certifies small primes in the subfamily, and verifies the congruence conditions, logarithmic
decimal digit counts, and Table 4 discrepancy for $(a, b) = (6213, 6740)$.

## Main declarations

- `Papers.«arxiv-2606.18859».fixed_witnesses_valid_iff`: exact congruence criterion for
  $(w_2, w_3) = (5, 7)$ to certify a prime $p(a, b)$.
- `Papers.«arxiv-2606.18859».fixed_witnesses_not_universal`: counterexamples showing $(5, 7)$ is
  not valid for all primes of the subfamily ($p(1, 2) = 919$ and $p(3, 1) = 1657$).
- `Papers.«arxiv-2606.18859».cubeUnitsHom`,
  `Papers.«arxiv-2606.18859».card_cubicResidues_units_zmod`,
  `Papers.«arxiv-2606.18859».card_cubicNonResidues_units_zmod`: exact counts $(p - 1)/3$ and
  $2(p - 1)/3$ of cubic residues and non-residues in $(\mathbb{Z}/p\mathbb{Z})^\times$ for primes
  $p \equiv 1 \pmod{3}$.
- `Papers.«arxiv-2606.18859».leastCubicNonResidue`, `Papers.«arxiv-2606.18859».selectW3`,
  `Papers.«arxiv-2606.18859».isPocklingtonWitness_selectW3`: deterministic witness selection for
  $q = 3$.
- `Papers.«arxiv-2606.18859».subfamilyP_prime_of_deterministic_witnesses`: combined deterministic
  primality certificate validity for $(w_2(a, b), w_3(a, b))$.
- `Papers.«arxiv-2606.18859».cert_pairs_witness_congruences`,
  `Papers.«arxiv-2606.18859».cert_pair_6213_6740_composite`,
  `Papers.«arxiv-2606.18859».cert_pairs_digit_counts`: exact congruence, compositeness, and
  digit-count verification for the four Table 4 parameter pairs.

## Source correspondence

- `paper_IV.tex` (`\label{cor:det}`):
  `fixed_witnesses_valid_iff`, `fixed_witnesses_not_universal`, `cubeUnitsHom`,
  `card_cubicResidues_units_zmod`, `card_cubicNonResidues_units_zmod`, `leastCubicNonResidue`,
  `selectW3`, `isPocklingtonWitness_selectW3`, `subfamilyP_prime_of_deterministic_witnesses`.
- `paper_IV.tex` (`\label{sec:results}`, `\label{tab:certs}`):
  `cert_pairs_witness_congruences`, `cert_pair_6213_6740_composite`,
  `cert_pairs_digit_counts`, `subfamilyP_prime_of_five_seven_modexp`.
-/

public section

namespace Papers.arxiv_2606_18859

/-! ### 1. Exact Criterion and Non-Universality of $(w_2, w_3) = (5, 7)$ -/

/-- The fixed witness pair $(w_2, w_3) = (5, 7)$ is valid for a prime $p(a, b)$ ($a, b \ge 1$) if
and only if $a - b \equiv 1 \text{ or } 2 \pmod{4}$ and $m(a, b) \not\equiv 2 \pmod{7}$. -/
theorem fixed_witnesses_valid_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : (subfamilyP a b).Prime) :
    IsPocklingtonWitness (subfamilyP a b) 2 5 ∧ IsPocklingtonWitness (subfamilyP a b) 3 7 ↔
      (((a : ℤ) - (b : ℤ) ≡ 1 [ZMOD 4]) ∨ ((a : ℤ) - (b : ℤ) ≡ 2 [ZMOD 4])) ∧
        subfamilyM a b % 7 ≠ 2 :=
  and_congr (isPocklingtonWitness_subfamilyP_two_five_iff ha hb hp)
    (isPocklingtonWitness_subfamilyP_three_seven_iff_mod_seven ha hb hp)

/-- For $(a, b) = (1, 2)$, $m(1, 2) = 17$ and $p(1, 2) = 919$ is prime. -/
theorem prime_subfamilyP_one_two : (subfamilyP 1 2).Prime := by
  have heq : subfamilyP 1 2 = 919 := by decide
  rw [heq]
  norm_num

/-- At $(a, b) = (1, 2)$, $w_2 = 7$ and $w_3 = 7$ are valid Pocklington witnesses for
$p(1, 2) = 919$. -/
theorem isPocklingtonWitness_one_two_seven :
    IsPocklingtonWitness (subfamilyP 1 2) 2 7 ∧ IsPocklingtonWitness (subfamilyP 1 2) 3 7 := by
  have hp : (subfamilyP 1 2).Prime := prime_subfamilyP_one_two
  refine ⟨?_, ?_⟩
  · have h919 : Fact (919 : ℕ).Prime := ⟨by norm_num⟩
    have hleg : legendreSym 919 7 = -1 := by norm_num
    have heq : subfamilyP 1 2 = 919 := by decide
    rw [heq, isPocklingtonWitness_two_iff_legendreSym (by decide)]
    exact hleg
  · rw [isPocklingtonWitness_subfamilyP_three_seven_iff_mod_seven (by decide) (by decide) hp]
    decide

/-- At $(a, b) = (1, 2)$, $a - b = -1 \equiv 3 \pmod{4}$, so $w_2 = 5$ is not a valid Pocklington
witness for the prime $p(1, 2) = 919$. -/
theorem not_isPocklingtonWitness_one_two_two_five :
    ¬ IsPocklingtonWitness (subfamilyP 1 2) 2 5 := by
  rw [isPocklingtonWitness_subfamilyP_two_five_iff (by decide) (by decide)
    prime_subfamilyP_one_two]
  decide

/-- For $(a, b) = (3, 1)$, $m(3, 1) = 23$ and $p(3, 1) = 1657$ is prime. -/
theorem prime_subfamilyP_three_one : (subfamilyP 3 1).Prime := by
  have heq : subfamilyP 3 1 = 1657 := by decide
  rw [heq]
  norm_num

/-- At $(a, b) = (3, 1)$, $w_2 = 5$ and $w_3 = 3$ are valid Pocklington witnesses for
$p(3, 1) = 1657$. -/
theorem isPocklingtonWitness_three_one_five_three :
    IsPocklingtonWitness (subfamilyP 3 1) 2 5 ∧ IsPocklingtonWitness (subfamilyP 3 1) 3 3 := by
  have hp : (subfamilyP 3 1).Prime := prime_subfamilyP_three_one
  refine ⟨?_, ?_⟩
  · rw [isPocklingtonWitness_subfamilyP_two_five_iff (by decide) (by decide) hp]
    decide
  · have heq : subfamilyP 3 1 = 1657 := by decide
    rw [heq, isPocklingtonWitness_iff]
    refine ⟨?_, ?_⟩
    · have hpow : Nat.powMod 3 (1657 - 1) 1657 = 1 := by decide
      rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Nat.powMod_def, hpow, Nat.cast_one]
    · have hgcd : Nat.gcd (Nat.powMod 3 ((1657 - 1) / 3) 1657 + 1657 - 1) 1657 = 1 := by
        decide
      rw [← Nat.cast_powMod_add_sub_one (by decide : 1 ≤ 1657) 3 ((1657 - 1) / 3)]
      exact (ZMod.isUnit_iff_coprime _ 1657).mpr hgcd

/-- At $(a, b) = (3, 1)$, $m(3, 1) = 23 \equiv 2 \pmod{7}$, so $w_3 = 7$ is not a valid
Pocklington witness for the prime $p(3, 1) = 1657$. -/
theorem not_isPocklingtonWitness_three_one_three_seven :
    ¬ IsPocklingtonWitness (subfamilyP 3 1) 3 7 := by
  rw [isPocklingtonWitness_subfamilyP_three_seven_iff_mod_seven (by decide) (by decide)
    prime_subfamilyP_three_one]
  decide

/-- The fixed pair $(w_2, w_3) = (5, 7)$ is not valid for all primes of the subfamily
$p(a, b)$ ($a, b \ge 1$). -/
theorem fixed_witnesses_not_universal :
    ¬ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (subfamilyP a b).Prime →
      IsPocklingtonWitness (subfamilyP a b) 2 5 ∧ IsPocklingtonWitness (subfamilyP a b) 3 7 := by
  intro hall
  exact not_isPocklingtonWitness_one_two_two_five
    (hall 1 2 (by decide) (by decide) prime_subfamilyP_one_two).1

/-! ### 2. Cubic Non-Residue Count and Deterministic $w_3$ Selection -/

/-- The cubing endomorphism $u \mapsto u^3$ on $(\mathbb{Z}/p\mathbb{Z})^\times$. -/
@[expose] def cubeUnitsHom (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* (ZMod p)ˣ where
  toFun u := u ^ 3
  map_one' := one_pow 3
  map_mul' u v := mul_pow u v 3

/-- Evaluation of `cubeUnitsHom`. -/
@[simp]
theorem cubeUnitsHom_apply {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    cubeUnitsHom p u = u ^ 3 := rfl

private lemma card_ker_cubeUnitsHom {p : ℕ} [hpFact : Fact p.Prime] (hp : p % 3 = 1) :
    Nat.card (cubeUnitsHom p).ker = 3 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have h3dvd : 3 ∣ p - 1 := by omega
  have hp2 : 2 ≤ p := hpFact.out.two_le
  have hp1_ne : p - 1 ≠ 0 := by omega
  let ζ : (ZMod p)ˣ := g ^ ((p - 1) / 3)
  have hζ3 : ζ ^ 3 = 1 := by
    dsimp only [ζ]
    rw [← pow_mul, Nat.div_mul_cancel h3dvd, ← hord, pow_orderOf_eq_one]
  have hζ_ord : orderOf ζ = 3 := by
    dsimp only [ζ]
    rw [orderOf_pow, hord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd h3dvd),
      Nat.div_div_self h3dvd hp1_ne]
  have hcard_zpowers : Nat.card (Subgroup.zpowers ζ) = 3 := by
    rw [Nat.card_zpowers, hζ_ord]
  have hle : Subgroup.zpowers ζ ≤ (cubeUnitsHom p).ker := by
    rintro x ⟨k, rfl⟩
    rw [MonoidHom.mem_ker, cubeUnitsHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hζ3, one_zpow]
  have hpoly : Nat.card (cubeUnitsHom p).ker ≤ 3 := by
    classical
    let f : Polynomial (ZMod p) := Polynomial.X ^ 3 - 1
    have hf : f ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff 3) h0
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
        Polynomial.coeff_one, show (3 : ℕ) ≠ 0 by decide, sub_zero, Polynomial.coeff_zero] at hcoeff
      exact one_ne_zero hcoeff
    have hdeg : f.natDegree ≤ 3 := by
      dsimp only [f]
      compute_degree!
    have hroots : ∀ u : (cubeUnitsHom p).ker, (u.1 : ZMod p) ∈ f.roots.toFinset := by
      intro u
      have hu := u.2
      rw [MonoidHom.mem_ker, cubeUnitsHom_apply] at hu
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← Units.val_pow_eq_pow_val,
        hu, Units.val_one, sub_self]
    let emb : (cubeUnitsHom p).ker ↪ f.roots.toFinset :=
      ⟨fun u ↦ ⟨(u.1 : ZMod p), hroots u⟩, fun u v h ↦
        Subtype.ext (Units.ext (Subtype.ext_iff.mp h))⟩
    calc
      Nat.card (cubeUnitsHom p).ker = Fintype.card (cubeUnitsHom p).ker := Nat.card_eq_fintype_card
      _ ≤ Fintype.card f.roots.toFinset := Fintype.card_le_of_injective _ emb.2
      _ = f.roots.toFinset.card := Fintype.card_coe _
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ ≤ 3 := hdeg
  have heq : Subgroup.zpowers ζ = (cubeUnitsHom p).ker :=
    Subgroup.eq_of_le_of_card_ge hle (by omega)
  rw [← heq, hcard_zpowers]

/-- For a prime $p \equiv 1 \pmod{3}$, the subgroup of cubic residues in
$(\mathbb{Z}/p\mathbb{Z})^\times$ has cardinality $(p - 1)/3$. -/
theorem card_cubicResidues_units_zmod {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    Nat.card (cubeUnitsHom p).range = (p - 1) / 3 := by
  have hmul := Subgroup.card_mul_index (cubeUnitsHom p).ker
  simp only [card_ker_cubeUnitsHom hp, Subgroup.index_ker, Nat.card_eq_fintype_card,
    ZMod.card_units] at hmul
  rw [Nat.card_eq_fintype_card]
  omega

/-- For a prime $p \equiv 1 \pmod{3}$, the cubic non-residues in $(\mathbb{Z}/p\mathbb{Z})^\times$
have cardinality $2(p - 1)/3$ (two-thirds of the unit group). -/
theorem card_cubicNonResidues_units_zmod {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    ((Finset.univ : Finset (ZMod p)ˣ).filter (fun u ↦ u ∉ (cubeUnitsHom p).range)).card =
      2 * ((p - 1) / 3) := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod p)ˣ)) (p := fun u ↦ u ∈ (cubeUnitsHom p).range)
  have hmem : ((Finset.univ : Finset (ZMod p)ˣ).filter (fun u ↦ u ∈ (cubeUnitsHom p).range)).card =
      Nat.card (cubeUnitsHom p).range := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  rw [hmem, card_cubicResidues_units_zmod hp, Finset.card_univ, ZMod.card_units] at hsum
  omega

/-- Every prime $p \equiv 1 \pmod{3}$ admits a cubic non-residue $w$ with $2 \le w < p$. -/
theorem exists_cubicNonResidue {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ w : ℕ, 2 ≤ w ∧ w < p ∧ ¬ ∃ x : ZMod p, x ^ 3 = (w : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < ((Finset.univ : Finset (ZMod p)ˣ).filter
      (fun u ↦ u ∉ (cubeUnitsHom p).range)).card := by
    rw [card_cubicNonResidues_units_zmod hp3]
    have := hp.two_le
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hu
  refine ⟨(u : ZMod p).val, ?_, ZMod.val_lt _, ?_⟩
  · have hne0 : (u : ZMod p).val ≠ 0 := by
      intro h0
      apply u.ne_zero
      rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero]
    have hne1 : (u : ZMod p).val ≠ 1 := by
      intro h1
      apply hu.2
      refine ⟨1, ?_⟩
      ext
      rw [← ZMod.natCast_zmod_val (u : ZMod p), h1, Nat.cast_one, map_one, Units.val_one]
    omega
  · rintro ⟨x, hx⟩
    apply hu.2
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 3 ≠ 0), ZMod.natCast_zmod_val] at hx
      exact u.ne_zero hx.symm
    refine ⟨Units.mk0 x hx0, ?_⟩
    ext
    rw [cubeUnitsHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, hx, ZMod.natCast_zmod_val]

/-- The least cubic non-residue in $\{2, \dots, p - 1\}$ for a prime $p \equiv 1 \pmod{3}$ (and $2$
otherwise). -/
noncomputable def leastCubicNonResidue (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ w : ℕ, 2 ≤ w ∧ w < p ∧ ¬ ∃ x : ZMod p, x ^ 3 = (w : ZMod p) then Nat.find h else 2

/-- For a prime $p \equiv 1 \pmod{3}$, `leastCubicNonResidue p` lies in $[2, p)$ and is not a
cubic residue modulo $p$. -/
theorem leastCubicNonResidue_spec {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    2 ≤ leastCubicNonResidue p ∧ leastCubicNonResidue p < p ∧
      ¬ ∃ x : ZMod p, x ^ 3 = (leastCubicNonResidue p : ZMod p) := by
  classical
  have hex := exists_cubicNonResidue hp hp3
  dsimp only [leastCubicNonResidue]
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

/-- Minimality of `leastCubicNonResidue p`: any cubic non-residue $w \ge 2$ with $w < p$ satisfies
`leastCubicNonResidue p ≤ w`. -/
theorem leastCubicNonResidue_le {p w : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hw2 : 2 ≤ w) (hwp : w < p) (hnc : ¬ ∃ x : ZMod p, x ^ 3 = (w : ZMod p)) :
    leastCubicNonResidue p ≤ w := by
  classical
  have hex := exists_cubicNonResidue hp hp3
  dsimp only [leastCubicNonResidue]
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨hw2, hwp, hnc⟩

/-- For a prime $p \equiv 1 \pmod{6}$, `leastCubicNonResidue p` is a valid Pocklington witness
for $q = 3$. -/
theorem isPocklingtonWitness_three_leastCubicNonResidue {p : ℕ} (hp : p.Prime) (hp6 : p % 6 = 1) :
    IsPocklingtonWitness p 3 (leastCubicNonResidue p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : p % 3 = 1 := by omega
  obtain ⟨h2, hlt, hnc⟩ := leastCubicNonResidue_spec hp hp3
  rw [isPocklingtonWitness_three_iff hp6]
  refine ⟨?_, hnc⟩
  intro h0
  have hdvd : p ∣ leastCubicNonResidue p := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hle : p ≤ leastCubicNonResidue p := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Deterministic witness selection rule for $q = 3$ (Corollary 4.9): choose $w_3 = 7$ whenever
$m(a, b) \not\equiv 2 \pmod{7}$, and the least cubic non-residue modulo $p(a, b)$ otherwise. -/
noncomputable def selectW3 (a b : ℕ) : ℕ :=
  if subfamilyM a b % 7 ≠ 2 then 7 else leastCubicNonResidue (subfamilyP a b)

/-- When $m(a, b) \not\equiv 2 \pmod{7}$, `selectW3 a b = 7`. -/
theorem selectW3_eq_seven_of_mod_seven {a b : ℕ} (hm : subfamilyM a b % 7 ≠ 2) :
    selectW3 a b = 7 :=
  ite_eq_left hm

/-- When $m(a, b) \equiv 2 \pmod{7}$, `selectW3 a b = leastCubicNonResidue (subfamilyP a b)`. -/
theorem selectW3_eq_leastCubicNonResidue_of_mod_seven {a b : ℕ} (hm : subfamilyM a b % 7 = 2) :
    selectW3 a b = leastCubicNonResidue (subfamilyP a b) :=
  ite_eq_right (by omega)

/-- For every prime $p(a, b)$ with $a, b \ge 1$, the deterministically chosen witness `selectW3 a b`
is valid for $q = 3$. -/
theorem isPocklingtonWitness_selectW3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : (subfamilyP a b).Prime) :
    IsPocklingtonWitness (subfamilyP a b) 3 (selectW3 a b) := by
  by_cases hm : subfamilyM a b % 7 ≠ 2
  · rw [selectW3_eq_seven_of_mod_seven hm]
    exact (isPocklingtonWitness_subfamilyP_three_seven_iff_mod_seven ha hb hp).mpr hm
  · push Not at hm
    rw [selectW3_eq_leastCubicNonResidue_of_mod_seven hm]
    exact isPocklingtonWitness_three_leastCubicNonResidue hp (subfamilyP_mod_six ha hb)

/-- **Combined deterministic witness certification (Corollary 4.9)**: for every prime $p(a, b)$
with $a, b \ge 1$, the deterministically selected witnesses `(selectW2 a b, selectW3 a b)` are both
valid Pocklington witnesses. -/
theorem subfamilyP_prime_of_deterministic_witnesses {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (subfamilyP a b).Prime ↔
      IsPocklingtonWitness (subfamilyP a b) 2 (selectW2 a b) ∧
        IsPocklingtonWitness (subfamilyP a b) 3 (selectW3 a b) :=
  ⟨fun hp ↦ ⟨isPocklingtonWitness_selectW2 ha hb hp, isPocklingtonWitness_selectW3 ha hb hp⟩,
    fun ⟨hw₂, hw₃⟩ ↦ subfamilyP_prime_of_witnesses ha hb hw₂ hw₃⟩

/-! ### 3. Computational Certificates and Exact Arithmetic Checks (Section 6 & Table 4) -/

/-- For $(a, b) = (2, 1)$, $m(2, 1) = 11$ and $p(2, 1) = 397$ is unconditionally prime, with
deterministic witnesses $(w_2, w_3) = (5, 7)$. -/
theorem prime_subfamilyP_two_one : (subfamilyP 2 1).Prime := by
  have heq : subfamilyP 2 1 = 397 := by decide
  rw [heq]
  norm_num

/-- At $(a, b) = (2, 1)$, $(w_2, w_3) = (5, 7)$ are valid Pocklington witnesses for
$p(2, 1) = 397$. -/
theorem isPocklingtonWitness_two_one_five_seven :
    IsPocklingtonWitness (subfamilyP 2 1) 2 5 ∧ IsPocklingtonWitness (subfamilyP 2 1) 3 7 := by
  rw [fixed_witnesses_valid_iff (by decide) (by decide) prime_subfamilyP_two_one]
  decide

private lemma subfamilyM_mod_seven_eq (a b : ℕ) :
    subfamilyM a b % 7 = (2 ^ (a % 3) * 3 ^ (b % 6) + 6) % 7 := by
  have hm1 : subfamilyM a b + 1 = 2 ^ a * 3 ^ b := subfamilyM_add_one a b
  have hpow2 : (2 : ZMod 7) ^ a = (2 : ZMod 7) ^ (a % 3) := by
    calc
      (2 : ZMod 7) ^ a = (2 : ZMod 7) ^ (3 * (a / 3) + a % 3) := by rw [Nat.div_add_mod]
      _ = ((2 : ZMod 7) ^ 3) ^ (a / 3) * (2 : ZMod 7) ^ (a % 3) := by rw [pow_add, pow_mul]
      _ = (2 : ZMod 7) ^ (a % 3) := by
        rw [show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul]
  have hpow3 : (3 : ZMod 7) ^ b = (3 : ZMod 7) ^ (b % 6) := by
    calc
      (3 : ZMod 7) ^ b = (3 : ZMod 7) ^ (6 * (b / 6) + b % 6) := by rw [Nat.div_add_mod]
      _ = ((3 : ZMod 7) ^ 6) ^ (b / 6) * (3 : ZMod 7) ^ (b % 6) := by rw [pow_add, pow_mul]
      _ = (3 : ZMod 7) ^ (b % 6) := by
        rw [show (3 : ZMod 7) ^ 6 = 1 by decide, one_pow, one_mul]
  have hcast : ((subfamilyM a b + 1 : ℕ) : ZMod 7) =
      (((2 ^ (a % 3) * 3 ^ (b % 6) : ℕ)) : ZMod 7) := by
    rw [hm1]
    push_cast
    rw [hpow2, hpow3]
  have hmod : (subfamilyM a b + 1) % 7 = (2 ^ (a % 3) * 3 ^ (b % 6)) % 7 :=
    (ZMod.natCast_eq_natCast_iff' _ _ 7).mp hcast
  omega

/-- All four Table 4 parameter pairs $(6212, 6738)$, $(6213, 6740)$, $(12228, 13242)$, and
$(19435, 19173)$ satisfy $a - b \equiv 1, 2 \pmod{4}$ and $m(a, b) \not\equiv 2 \pmod{7}$, and the
three prime pairs avoid the forbidden mod-$7$ set $\mathcal{F}_7$. -/
theorem cert_pairs_witness_congruences :
    ∀ pair ∈ ([(6212, 6738), (6213, 6740), (12228, 13242), (19435, 19173)] : List (ℕ × ℕ)),
      1 ≤ pair.1 ∧ 1 ≤ pair.2 ∧
        (((pair.1 : ℤ) - (pair.2 : ℤ) ≡ 1 [ZMOD 4]) ∨
          ((pair.1 : ℤ) - (pair.2 : ℤ) ≡ 2 [ZMOD 4])) ∧
        subfamilyM pair.1 pair.2 % 7 ≠ 2 ∧
        (pair ≠ (6213, 6740) → ((pair.1 : ZMod 3), (pair.2 : ZMod 6)) ∉ forbiddenMod7Set) := by
  intro pair hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, ?_, fun _ ↦ by decide⟩
    rw [subfamilyM_mod_seven_eq]; decide
  · refine ⟨by decide, by decide, by decide, ?_, fun h ↦ absurd rfl h⟩
    rw [subfamilyM_mod_seven_eq]; decide
  · refine ⟨by decide, by decide, by decide, ?_, fun _ ↦ by decide⟩
    rw [subfamilyM_mod_seven_eq]; decide
  · refine ⟨by decide, by decide, by decide, ?_, fun _ ↦ by decide⟩
    rw [subfamilyM_mod_seven_eq]; decide

/-- In Table 4 (`\label{tab:certs}`), the second entry $(a, b) = (6213, 6740)$ satisfies
$(6213 \bmod 3, 6740 \bmod 6) = (0, 2) \in \mathcal{F}_7$, so $7 \mid p(6213, 6740)$ and
$p(6213, 6740)$ is composite. -/
theorem cert_pair_6213_6740_composite :
    ((6213 : ZMod 3), (6740 : ZMod 6)) ∈ forbiddenMod7Set ∧
      7 ∣ subfamilyP 6213 6740 ∧ ¬ (subfamilyP 6213 6740).Prime := by
  have hmem : ((6213 : ZMod 3), (6740 : ZMod 6)) ∈ forbiddenMod7Set := by decide
  have hdvd : 7 ∣ subfamilyP 6213 6740 := (seven_dvd_subfamilyP_iff 6213 6740).mpr hmem
  refine ⟨hmem, hdvd, fun hp ↦ ?_⟩
  have heq : 7 = subfamilyP 6213 6740 := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hdvd
  exact subfamilyP_ne_seven (by decide) (by decide) heq.symm

private lemma logb_ten_two_bounds :
    (643 : ℝ) / 2136 ≤ Real.logb 10 2 ∧ Real.logb 10 2 ≤ (789 : ℝ) / 2621 := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  constructor
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2136),
      show (643 : ℝ) = ((643 : ℕ) : ℝ) by norm_num, mul_comm,
      show (2136 : ℝ) = ((2136 : ℕ) : ℝ) by norm_num,
      ← Real.logb_pow, Real.le_logb_iff_rpow_le h10 (by positivity), Real.rpow_natCast]
    have hlo : (10 : ℕ) ^ 643 ≤ 2 ^ 2136 := by
      rw [show (643 : ℕ) = 160 * 4 + 3 by decide, show (2136 : ℕ) = 213 * 10 + 6 by decide,
        pow_add, pow_mul, pow_add, pow_mul]
      norm_num
    exact_mod_cast hlo
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2621),
      show (789 : ℝ) = ((789 : ℕ) : ℝ) by norm_num, mul_comm,
      show (2621 : ℝ) = ((2621 : ℕ) : ℝ) by norm_num,
      ← Real.logb_pow, Real.logb_le_iff_le_rpow h10 (by positivity), Real.rpow_natCast]
    have hhi : (2 : ℕ) ^ 2621 ≤ 10 ^ 789 := by
      rw [show (2621 : ℕ) = 218 * 12 + 5 by decide, show (789 : ℕ) = 197 * 4 + 1 by decide,
        pow_add, pow_mul, pow_add, pow_mul, pow_one]
      norm_num
    exact_mod_cast hhi

private lemma logb_ten_three_bounds :
    (1001 : ℝ) / 2098 ≤ Real.logb 10 3 ∧ Real.logb 10 3 ≤ (1074 : ℝ) / 2251 := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  constructor
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2098),
      show (1001 : ℝ) = ((1001 : ℕ) : ℝ) by norm_num, mul_comm,
      show (2098 : ℝ) = ((2098 : ℕ) : ℝ) by norm_num,
      ← Real.logb_pow, Real.le_logb_iff_rpow_le h10 (by positivity), Real.rpow_natCast]
    have hlo : (10 : ℕ) ^ 1001 ≤ 3 ^ 2098 := by
      rw [show (1001 : ℕ) = 250 * 4 + 1 by decide, show (2098 : ℕ) = 209 * 10 + 8 by decide,
        pow_add, pow_mul, pow_one, pow_add, pow_mul]
      norm_num
    exact_mod_cast hlo
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2251),
      show (1074 : ℝ) = ((1074 : ℕ) : ℝ) by norm_num, mul_comm,
      show (2251 : ℝ) = ((2251 : ℕ) : ℝ) by norm_num,
      ← Real.logb_pow, Real.logb_le_iff_le_rpow h10 (by positivity), Real.rpow_natCast]
    have hhi : (3 : ℕ) ^ 2251 ≤ 10 ^ 1074 := by
      rw [show (2251 : ℕ) = 225 * 10 + 1 by decide, show (1074 : ℕ) = 214 * 5 + 4 by decide,
        pow_add, pow_mul, pow_one, pow_add, pow_mul]
      norm_num
    exact_mod_cast hhi

private lemma digitCountEstimate_eq_of_rat_bounds {a b D : ℕ} (hD : 1 ≤ D)
    (hlo : ((D - 1 : ℕ) : ℝ) ≤
      2 * (a : ℝ) * (643 / 2136) + (2 * (b : ℝ) + 1) * (1001 / 2098))
    (hhi : 2 * (a : ℝ) * (789 / 2621) + (2 * (b : ℝ) + 1) * (1074 / 2251) < (D : ℝ)) :
    digitCountEstimate a b = D := by
  rw [digitCountEstimate_def]
  obtain ⟨hl2, hu2⟩ := logb_ten_two_bounds
  obtain ⟨hl3, hu3⟩ := logb_ten_three_bounds
  have ha0 : (0 : ℝ) ≤ 2 * (a : ℝ) := by positivity
  have hb0 : (0 : ℝ) ≤ 2 * (b : ℝ) + 1 := by positivity
  have hle : ((D - 1 : ℕ) : ℝ) ≤
      2 * (a : ℝ) * Real.logb 10 2 + (2 * (b : ℝ) + 1) * Real.logb 10 3 := by
    nlinarith
  have hlt : 2 * (a : ℝ) * Real.logb 10 2 + (2 * (b : ℝ) + 1) * Real.logb 10 3 < (D : ℝ) := by
    nlinarith
  have hfloor : ⌊2 * (a : ℝ) * Real.logb 10 2 + (2 * (b : ℝ) + 1) * Real.logb 10 3⌋₊ = D - 1 := by
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hle)]
    refine ⟨hle, ?_⟩
    cases D with
    | zero => omega
    | succ d => simpa using hlt
  omega

/-- Exact logarithmic decimal digit counts $D(a, b) = \lfloor 2a\log_{10} 2 + (2b + 1)\log_{10} 3
\rfloor + 1$ for the four Table 4 parameter pairs: $D(6212, 6738) = 10171$,
$D(6213, 6740) = 10173$, $D(12228, 13242) = 19999$, and $D(19435, 19173) = 29998$. -/
theorem cert_pairs_digit_counts :
    digitCountEstimate 6212 6738 = 10171 ∧
      digitCountEstimate 6213 6740 = 10173 ∧
      digitCountEstimate 12228 13242 = 19999 ∧
      digitCountEstimate 19435 19173 = 29998 :=
  ⟨digitCountEstimate_eq_of_rat_bounds (by decide) (by norm_num) (by norm_num),
    digitCountEstimate_eq_of_rat_bounds (by decide) (by norm_num) (by norm_num),
    digitCountEstimate_eq_of_rat_bounds (by decide) (by norm_num) (by norm_num),
    digitCountEstimate_eq_of_rat_bounds (by decide) (by norm_num) (by norm_num)⟩

/-- Unconditional Pocklington certification theorem for $(w_2, w_3) = (5, 7)$ (Section 6): for any
$a, b \ge 1$, if the four modular arithmetic conditions for $w_2 = 5$ and $w_3 = 7$ hold, then
$p(a, b) = 3m(m + 1) + 1$ is prime. -/
theorem subfamilyP_prime_of_five_seven_modexp {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h5_pow : 5 ^ (subfamilyP a b - 1) ≡ 1 [MOD subfamilyP a b])
    (h5_gcd : Nat.Coprime (5 ^ ((subfamilyP a b - 1) / 2) - 1) (subfamilyP a b))
    (h7_pow : 7 ^ (subfamilyP a b - 1) ≡ 1 [MOD subfamilyP a b])
    (h7_gcd : Nat.Coprime (7 ^ ((subfamilyP a b - 1) / 3) - 1) (subfamilyP a b)) :
    (subfamilyP a b).Prime :=
  subfamilyP_prime_of_witnesses ha hb
    ((isPocklingtonWitness_iff_nat (by decide)).mpr ⟨h5_pow, h5_gcd⟩)
    ((isPocklingtonWitness_iff_nat (by decide)).mpr ⟨h7_pow, h7_gcd⟩)

end Papers.arxiv_2606_18859
