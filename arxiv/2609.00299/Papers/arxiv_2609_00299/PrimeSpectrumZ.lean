module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Category.TopCat.Basic

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-!
# Zariski Topology of $\mathrm{Spec}\,\mathbf{Z}$, Sierpiński Space, and the Global Curve Amalgam

This module establishes the complete point and open-set classification of `PrimeSpectrum ℤ`,
constructs the non-negative $p$-adic localization submonoids $\mathbb{Z}[1/p]_{\ge 0} \subseteq
\mathbb{Q}$, characterizes the open subsets of Sierpiński space `Prop` (`sierpinskiSpace`), and
constructs the underlying topological space $|\bar{\mathscr{C}}|$ (`GlobalCurveSpace`) of the
compactified global absolute curve $(\overline{\mathrm{Spec}\,\mathbf{Z}})_{\mathbf{F}_{1^2}}$ by
amalgamating `PrimeSpectrum ℤ` and `Prop` along their generic points `botPoint` and `True`, proving
its embedding, separation ($T_0$), irreducibility, compactness, and categorical pushout universal
property in `TopCat`.

## Main declarations

- `Papers.arxiv_2609_00299.botPoint` and `Papers.arxiv_2609_00299.primePoint`: the generic point
  $(0) = \bot$ and the closed prime points $(p)$ of `PrimeSpectrum ℤ`, together with
  `Papers.arxiv_2609_00299.isPrime_span_natPrime`,
  `Papers.arxiv_2609_00299.eq_bot_or_exists_prime`, `Papers.arxiv_2609_00299.primePoint_inj`,
  `Papers.arxiv_2609_00299.primePoint_ne_bot`,
  `Papers.arxiv_2609_00299.isClosed_singleton_primePoint`, and the complete Zariski open-set
  classification `Papers.arxiv_2609_00299.isOpen_iff_empty_or_bot_and_finite_compl`.
- `Papers.arxiv_2609_00299.zInvPNonneg`: the additive submonoid $\mathbb{Z}[1/p]_{\ge 0} \subseteq
  \mathbb{Q}$ of non-negative rational numbers with $p$-power denominators (degenerating cleanly to
  $\mathbb{Z}_{\ge 0}$ at $p = 0$), with `Papers.arxiv_2609_00299.mem_zInvPNonneg_iff_of_ne_zero`
  and `Papers.arxiv_2609_00299.mem_zInvPNonneg_iff_of_prime`.
- `Papers.arxiv_2609_00299.isOpen_sierpinski_iff`,
  `Papers.arxiv_2609_00299.isOpen_singleton_true`,
  `Papers.arxiv_2609_00299.isClosed_singleton_false`, and
  `Papers.arxiv_2609_00299.not_isOpen_singleton_false`: complete open-set and closed-point
  characterization of Sierpiński space `Prop` representing the underlying space of the archimedean
  equivariant topos $\mathscr{C}_\infty$.
- `Papers.arxiv_2609_00299.GlobalCurveSpace`, `Papers.arxiv_2609_00299.toFin`,
  `Papers.arxiv_2609_00299.toInf`, `Papers.arxiv_2609_00299.etaGlobal`, and
  `Papers.arxiv_2609_00299.inftyPoint`: quotient topological space amalgamating `PrimeSpectrum ℤ`
  and `Prop` via `Sum.inl botPoint ~ Sum.inr True`.
- `Papers.arxiv_2609_00299.isOpenEmbedding_toFin`, `Papers.arxiv_2609_00299.isEmbedding_toInf`,
  `Papers.arxiv_2609_00299.isClosed_singleton_inftyPoint`,
  `Papers.arxiv_2609_00299.isClosed_singleton_toFin_primePoint`,
  `Papers.arxiv_2609_00299.isOpen_iff_globalCurveSpace`,
  `Papers.arxiv_2609_00299.instT0SpaceGlobalCurveSpace`,
  `Papers.arxiv_2609_00299.instIrreducibleSpaceGlobalCurveSpace`,
  `Papers.arxiv_2609_00299.instCompactSpaceGlobalCurveSpace`, and
  `Papers.arxiv_2609_00299.isPushout_globalCurveSpace`: open/topological embeddings of the finite
  and archimedean components, point closures, $T_0$ separation, irreducibility, quasi-compactness,
  and categorical pushout `CategoryTheory.IsPushout` in `TopCat` over `PUnit`.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`):
- Section 1 and Section 7:
  `Papers.arxiv_2609_00299.botPoint`, `Papers.arxiv_2609_00299.primePoint`,
  `Papers.arxiv_2609_00299.eq_bot_or_exists_prime`, `Papers.arxiv_2609_00299.primePoint_inj`,
  `Papers.arxiv_2609_00299.primePoint_ne_bot`,
  `Papers.arxiv_2609_00299.isClosed_singleton_primePoint`,
  `Papers.arxiv_2609_00299.isOpen_iff_empty_or_bot_and_finite_compl`,
  `Papers.arxiv_2609_00299.zInvPNonneg`,
  `Papers.arxiv_2609_00299.mem_zInvPNonneg_iff_of_ne_zero`,
  `Papers.arxiv_2609_00299.mem_zInvPNonneg_iff_of_prime`,
  `Papers.arxiv_2609_00299.isOpen_sierpinski_iff`,
  `Papers.arxiv_2609_00299.isOpen_singleton_true`,
  `Papers.arxiv_2609_00299.isClosed_singleton_false`,
  `Papers.arxiv_2609_00299.not_isOpen_singleton_false`.
- Section 7 (Definition 7.1, `CC.tex:1064-1078`):
  `Papers.arxiv_2609_00299.GlobalCurveSpace`, `Papers.arxiv_2609_00299.toFin`,
  `Papers.arxiv_2609_00299.toInf`, `Papers.arxiv_2609_00299.etaGlobal`,
  `Papers.arxiv_2609_00299.inftyPoint`, `Papers.arxiv_2609_00299.isOpenEmbedding_toFin`,
  `Papers.arxiv_2609_00299.isEmbedding_toInf`,
  `Papers.arxiv_2609_00299.isClosed_singleton_inftyPoint`,
  `Papers.arxiv_2609_00299.isClosed_singleton_toFin_primePoint`,
  `Papers.arxiv_2609_00299.isOpen_iff_globalCurveSpace`,
  `Papers.arxiv_2609_00299.instT0SpaceGlobalCurveSpace`,
  `Papers.arxiv_2609_00299.instIrreducibleSpaceGlobalCurveSpace`,
  `Papers.arxiv_2609_00299.instCompactSpaceGlobalCurveSpace`,
  `Papers.arxiv_2609_00299.isPushout_globalCurveSpace`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory CategoryTheory.Limits Set Topology

/-! ### 1. Points and Zariski open sets of `PrimeSpectrum ℤ` -/

/-- The generic point $(0) = \bot$ of `PrimeSpectrum ℤ`. -/
def botPoint : PrimeSpectrum ℤ := ⊥

/-- Unfolding identity for `botPoint`. -/
theorem botPoint_def : botPoint = (⊥ : PrimeSpectrum ℤ) := by
  rfl

@[simp, grind =]
theorem botPoint_asIdeal : botPoint.asIdeal = ⊥ := by
  rfl

/-- For every prime natural number $p$, the principal ideal $(p) \subseteq \mathbb{Z}$ is prime. -/
theorem isPrime_span_natPrime {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp)

/-- The closed point $(p) \in \mathrm{Spec}\,\mathbf{Z}$ attached to a prime natural number $p$. -/
def primePoint (p : ℕ) (hp : p.Prime) : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(p : ℤ)}, isPrime_span_natPrime hp⟩

/-- Unfolding identity for `primePoint`. -/
theorem primePoint_def (p : ℕ) (hp : p.Prime) :
    primePoint p hp = ⟨Ideal.span {(p : ℤ)}, isPrime_span_natPrime hp⟩ := by
  rfl

@[simp, grind =]
theorem primePoint_asIdeal (p : ℕ) (hp : p.Prime) :
    (primePoint p hp).asIdeal = Ideal.span {(p : ℤ)} := by
  rfl

/-- Every point of `PrimeSpectrum ℤ` is either the generic point `botPoint` or `primePoint p hp`
for some prime natural number $p$. -/
theorem eq_bot_or_exists_prime (x : PrimeSpectrum ℤ) :
    x = botPoint ∨ ∃ p : ℕ, ∃ hp : p.Prime, x = primePoint p hp := by
  set n : ℤ := Submodule.IsPrincipal.generator x.asIdeal
  have hspan : Ideal.span {n} = x.asIdeal :=
    Submodule.IsPrincipal.span_singleton_generator x.asIdeal
  rcases eq_or_ne n 0 with hn0 | hn0
  · left
    apply PrimeSpectrum.ext
    rw [← hspan, hn0, Set.singleton_zero, Ideal.span_zero, botPoint_asIdeal]
  · right
    have hprime_int : Prime n := by
      rw [← Ideal.span_singleton_prime hn0, hspan]
      exact x.isPrime
    have hp : n.natAbs.Prime :=
      Nat.prime_iff_prime_int.2 ((Int.associated_natAbs n).prime hprime_int)
    refine ⟨n.natAbs, hp, PrimeSpectrum.ext ?_⟩
    rw [← hspan, primePoint_asIdeal, Ideal.span_singleton_eq_span_singleton]
    exact Int.associated_natAbs n

/-- Distinct prime numbers determine distinct prime ideals in `PrimeSpectrum ℤ`. -/
@[simp, grind =]
theorem primePoint_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    primePoint p hp = primePoint q hq ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hid : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} := by
    simpa only [primePoint_asIdeal] using congrArg PrimeSpectrum.asIdeal h
  have hassoc : Associated (p : ℤ) (q : ℤ) := Ideal.span_singleton_eq_span_singleton.1 hid
  have hpq : p ∣ q := Int.natCast_dvd_natCast.1 hassoc.dvd
  have hqp : q ∣ p := Int.natCast_dvd_natCast.1 hassoc.symm.dvd
  exact Nat.dvd_antisymm hpq hqp

/-- No prime ideal $(p)$ equals the generic point $(0)$ in `PrimeSpectrum ℤ`. -/
@[simp]
theorem primePoint_ne_bot (p : ℕ) (hp : p.Prime) : primePoint p hp ≠ botPoint := by
  intro h
  have hmem : (p : ℤ) ∈ (primePoint p hp).asIdeal := by
    rw [primePoint_asIdeal]
    exact Ideal.subset_span (mem_singleton _)
  rw [h, botPoint_asIdeal, Ideal.mem_bot] at hmem
  exact hp.ne_zero (Int.natCast_eq_zero.1 hmem)

/-- Every prime point `{primePoint p hp}` is closed in `PrimeSpectrum ℤ`. -/
theorem isClosed_singleton_primePoint (p : ℕ) (hp : p.Prime) :
    IsClosed ({primePoint p hp} : Set (PrimeSpectrum ℤ)) := by
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal, primePoint_asIdeal]
  exact PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible

/-- Complete classification of Zariski open subsets of `PrimeSpectrum ℤ`: a subset $U$ is open if
and only if $U = \emptyset$ or $U$ contains the generic point `botPoint` with finite complement. -/
theorem isOpen_iff_empty_or_bot_and_finite_compl (U : Set (PrimeSpectrum ℤ)) :
    IsOpen U ↔ U = ∅ ∨ (botPoint ∈ U ∧ Uᶜ.Finite) := by
  constructor
  · intro hU
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Uᶜ).1 hU.isClosed_compl
    set n : ℤ := Submodule.IsPrincipal.generator I
    have hspan : Ideal.span {n} = I := Submodule.IsPrincipal.span_singleton_generator I
    have hZ : Uᶜ = PrimeSpectrum.zeroLocus {(n : ℤ)} := by
      rw [hI, ← hspan, PrimeSpectrum.zeroLocus_span]
    rcases eq_or_ne n 0 with hn0 | hn0
    · left
      rw [hn0, PrimeSpectrum.zeroLocus_singleton_zero] at hZ
      exact compl_univ_iff.1 hZ
    · right
      have hbot : botPoint ∈ U := by
        by_contra hnot
        have hmemZ : botPoint ∈ PrimeSpectrum.zeroLocus {(n : ℤ)} := hZ ▸ hnot
        rw [PrimeSpectrum.mem_zeroLocus, singleton_subset_iff] at hmemZ
        exact hn0 (Ideal.mem_bot.1 hmemZ)
      refine ⟨hbot, ?_⟩
      rw [hZ]
      have hfin_nat : {p : ℕ | p ≤ n.natAbs ∧ p.Prime}.Finite :=
        (Set.finite_le_nat n.natAbs).subset fun _ hp ↦ hp.1
      let S : Set {p : ℕ // p ≤ n.natAbs ∧ p.Prime} := univ
      have hS : S.Finite := by
        have : Finite {p : ℕ // p ≤ n.natAbs ∧ p.Prime} := hfin_nat.to_subtype
        exact toFinite S
      refine (hS.image fun q ↦ primePoint q.1 q.2.2).subset fun x hx ↦ ?_
      rw [PrimeSpectrum.mem_zeroLocus, singleton_subset_iff] at hx
      rcases eq_bot_or_exists_prime x with rfl | ⟨p, hp, rfl⟩
      · exact False.elim (hn0 (Ideal.mem_bot.1 hx))
      · change n ∈ (primePoint p hp).asIdeal at hx
        rw [primePoint_asIdeal, Ideal.mem_span_singleton] at hx
        have hdvd : p ∣ n.natAbs := Int.ofNat_dvd_left.1 hx
        have hle : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hn0) hdvd
        exact ⟨⟨p, hle, hp⟩, mem_univ _, rfl⟩
  · rintro (rfl | ⟨hbot, hfin⟩)
    · exact isOpen_empty
    · rw [← isClosed_compl_iff]
      have hcov : Uᶜ = ⋃ x ∈ Uᶜ, ({x} : Set (PrimeSpectrum ℤ)) := by
        ext y
        simp
      rw [hcov]
      refine hfin.isClosed_biUnion fun x hx ↦ ?_
      rcases eq_bot_or_exists_prime x with rfl | ⟨p, hp, rfl⟩
      · exact False.elim (hx hbot)
      · exact isClosed_singleton_primePoint p hp

/-! ### 2. Non-negative $p$-adic localization submonoid $\mathbb{Z}[1/p]_{\ge 0}$ -/

/-- The additive submonoid $\mathbb{Z}[1/p]_{\ge 0} \subseteq \mathbb{Q}$ of non-negative rationals
with powers of $p$ in the denominator, defined multiplication-first so that at $p = 0$ it evaluates
cleanly to $\mathbb{Z}_{\ge 0}$ without division-by-zero totalization. -/
def zInvPNonneg (p : ℕ) : AddSubmonoid ℚ where
  carrier := {q : ℚ | ∃ a k : ℕ, (p : ℚ) ^ k ≠ 0 ∧ q * (p : ℚ) ^ k = (a : ℚ)}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro q₁ q₂ ⟨a₁, k₁, hp₁, hq₁⟩ ⟨a₂, k₂, hp₂, hq₂⟩
    refine ⟨a₁ * p ^ k₂ + a₂ * p ^ k₁, k₁ + k₂, ?_, ?_⟩
    · rw [pow_add]
      exact mul_ne_zero hp₁ hp₂
    · push_cast
      calc
        (q₁ + q₂) * (p : ℚ) ^ (k₁ + k₂)
            = (q₁ * (p : ℚ) ^ k₁) * (p : ℚ) ^ k₂ + (q₂ * (p : ℚ) ^ k₂) * (p : ℚ) ^ k₁ := by
              rw [pow_add]; ring
        _ = (a₁ : ℚ) * (p : ℚ) ^ k₂ + (a₂ : ℚ) * (p : ℚ) ^ k₁ := by rw [hq₁, hq₂]

/-- Unfolding identity for `zInvPNonneg`. -/
theorem mem_zInvPNonneg_iff (p : ℕ) (q : ℚ) :
    q ∈ zInvPNonneg p ↔ ∃ a k : ℕ, (p : ℚ) ^ k ≠ 0 ∧ q * (p : ℚ) ^ k = (a : ℚ) :=
  Iff.rfl

/-- Every element of `zInvPNonneg p` is non-negative for every $p \in \mathbb{N}$ (including
$p = 0$). -/
theorem nonneg_of_mem_zInvPNonneg {p : ℕ} {q : ℚ} (hq : q ∈ zInvPNonneg p) : 0 ≤ q := by
  obtain ⟨a, k, hpk, heq⟩ := hq
  have hpos : 0 < (p : ℚ) ^ k := lt_of_le_of_ne (pow_nonneg (Nat.cast_nonneg p) k) hpk.symm
  have hmul : 0 ≤ q * (p : ℚ) ^ k := heq ▸ Nat.cast_nonneg a
  exact nonneg_of_mul_nonneg_left hmul hpos

/-- At $p = 0$, `zInvPNonneg 0` coincides with the natural numbers $\mathbb{Z}_{\ge 0} \subseteq
\mathbb{Q}$. -/
@[simp, grind =]
theorem mem_zInvPNonneg_zero_iff {q : ℚ} :
    q ∈ zInvPNonneg 0 ↔ ∃ a : ℕ, q = (a : ℚ) := by
  rw [mem_zInvPNonneg_iff]
  refine ⟨fun ⟨a, k, hk, hq⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨a, 0, by simp, by simp [ha]⟩⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨a, by simpa using hq⟩
  · exact False.elim (hk (by simp [zero_pow hk0]))

/-- For every nonzero natural number $p \neq 0$, `zInvPNonneg p` consists precisely of all rational
numbers of the form $a / p^k$ with $a, k \in \mathbb{N}$. -/
@[simp, grind =]
theorem mem_zInvPNonneg_iff_of_ne_zero {p : ℕ} (hp : p ≠ 0) {q : ℚ} :
    q ∈ zInvPNonneg p ↔ ∃ a k : ℕ, q = (a : ℚ) / (p : ℚ) ^ k := by
  rw [mem_zInvPNonneg_iff]
  refine ⟨fun ⟨a, k, hpk, hq⟩ ↦ ⟨a, k, (eq_div_iff hpk).2 hq⟩, fun ⟨a, k, hq⟩ ↦ ?_⟩
  have hpk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 hp)
  exact ⟨a, k, hpk, (eq_div_iff hpk).1 hq⟩

/-- For every prime $p$, `zInvPNonneg p` consists precisely of all rational numbers $a / p^k$ with
$a, k \in \mathbb{N}$. -/
theorem mem_zInvPNonneg_iff_of_prime {p : ℕ} (hp : p.Prime) {q : ℚ} :
    q ∈ zInvPNonneg p ↔ ∃ a k : ℕ, q = (a : ℚ) / (p : ℚ) ^ k :=
  mem_zInvPNonneg_iff_of_ne_zero hp.ne_zero

/-! ### 3. Sierpiński space `Prop` (`sierpinskiSpace`) open-set characterization -/

/-- The generic point `{True}` of Sierpiński space `Prop` is open. -/
theorem isOpen_singleton_true : IsOpen ({True} : Set Prop) :=
  _root_.isOpen_singleton_true

/-- The singleton `{False}` of Sierpiński space `Prop` is closed. -/
@[scoped simp, scoped grind .]
theorem isClosed_singleton_false : IsClosed ({False} : Set Prop) := by
  rw [← isOpen_compl_iff]
  have hcompl : ({False} : Set Prop)ᶜ = {True} := by
    ext p
    by_cases hp : p <;> simp [hp]
  rw [hcompl]
  exact _root_.isOpen_singleton_true

/-- The closed point `{False}` of Sierpiński space `Prop` is not open. -/
@[scoped simp]
theorem not_isOpen_singleton_false : ¬IsOpen ({False} : Set Prop) := by
  intro h
  have hnhds : ({False} : Set Prop) ∈ 𝓝 False := h.mem_nhds rfl
  rw [nhds_false, Filter.mem_top] at hnhds
  have htrue : True ∈ ({False} : Set Prop) := hnhds ▸ mem_univ True
  simp at htrue

/-- Complete open-set classification on Sierpiński space `Prop`: a subset
$U \subseteq \mathrm{Prop}$ is open if and only if $U = \emptyset$, $U = \{\mathrm{True}\}$, or
$U = \mathrm{univ}$. -/
theorem isOpen_sierpinski_iff (U : Set Prop) :
    IsOpen U ↔ U = ∅ ∨ U = {True} ∨ U = Set.univ := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · by_cases ht : True ∈ U <;> by_cases hf : False ∈ U
    · right; right
      ext p
      by_cases hp : p <;> simp [hp, ht, hf]
    · right; left
      ext p
      by_cases hp : p <;> simp [hp, ht, hf]
    · exfalso
      have hEq : U = {False} := by
        ext p
        by_cases hp : p <;> simp [hp, ht, hf]
      exact not_isOpen_singleton_false (hEq ▸ hU)
    · left
      ext p
      by_cases hp : p <;> simp [hp, ht, hf]
  · rintro (rfl | rfl | rfl)
    · exact isOpen_empty
    · exact _root_.isOpen_singleton_true
    · exact isOpen_univ

/-! ### 4. Global absolute curve space $|\bar{\mathscr{C}}|$ and topological pushout -/

private def globalCurveRel (a b : PrimeSpectrum ℤ ⊕ Prop) : Prop :=
  a = b ∨ (a = Sum.inl botPoint ∧ b = Sum.inr True) ∨
    (a = Sum.inr True ∧ b = Sum.inl botPoint)

private lemma globalCurveRel_equivalence : Equivalence globalCurveRel where
  refl _ := Or.inl rfl
  symm := by
    rintro _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  trans := by
    rintro a b c (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨hb, rfl⟩ | ⟨hb, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hb, rfl⟩)
    · exact Or.inr (Or.inr ⟨hb, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases hb
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · cases hb

/-- Equivalence relation on `PrimeSpectrum ℤ ⊕ Prop` identifying the finite generic point
`Sum.inl botPoint` with the archimedean generic point `Sum.inr True`. -/
def globalCurveSetoid : Setoid (PrimeSpectrum ℤ ⊕ Prop) where
  r := globalCurveRel
  iseqv := globalCurveRel_equivalence

/-- Underlying topological space $|\bar{\mathscr{C}}|$ of the global absolute curve
$(\overline{\mathrm{Spec}\,\mathbf{Z}})_{\mathbf{F}_{1^2}}$, defined as the quotient of
`PrimeSpectrum ℤ ⊕ Prop` gluing `botPoint` to `True`. -/
@[expose] def GlobalCurveSpace : Type :=
  Quotient globalCurveSetoid

/-- Quotient topology on `GlobalCurveSpace` inherited from `PrimeSpectrum ℤ ⊕ Prop`. -/
instance instTopologicalSpaceGlobalCurveSpace : TopologicalSpace GlobalCurveSpace :=
  instTopologicalSpaceQuotient

/-- Canonical inclusion of the finite absolute curve `PrimeSpectrum ℤ` into `GlobalCurveSpace`. -/
def toFin (x : PrimeSpectrum ℤ) : GlobalCurveSpace :=
  Quotient.mk globalCurveSetoid (Sum.inl x)

/-- Unfolding identity for `toFin`. -/
theorem toFin_def (x : PrimeSpectrum ℤ) :
    toFin x = Quotient.mk globalCurveSetoid (Sum.inl x) := by
  rfl

/-- Canonical inclusion of the archimedean Sierpiński component `Prop` into `GlobalCurveSpace`. -/
def toInf (q : Prop) : GlobalCurveSpace :=
  Quotient.mk globalCurveSetoid (Sum.inr q)

/-- Unfolding identity for `toInf`. -/
theorem toInf_def (q : Prop) :
    toInf q = Quotient.mk globalCurveSetoid (Sum.inr q) := by
  rfl

/-- The unified global generic point $\eta_{\mathrm{global}} \in |\bar{\mathscr{C}}|$. -/
def etaGlobal : GlobalCurveSpace :=
  toFin botPoint

/-- Unfolding identity for `etaGlobal`. -/
theorem etaGlobal_def : etaGlobal = toFin botPoint := by
  rfl

/-- The closed archimedean point $\infty \in |\bar{\mathscr{C}}|$ corresponding to
`False : Prop`. -/
def inftyPoint : GlobalCurveSpace :=
  toInf False

/-- Unfolding identity for `inftyPoint`. -/
theorem inftyPoint_def : inftyPoint = toInf False := by
  rfl

@[simp, grind =]
theorem toFin_botPoint : toFin botPoint = etaGlobal := by
  rfl

@[simp, grind =]
theorem toInf_true : toInf True = etaGlobal :=
  Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))

@[simp, grind =]
theorem toInf_false : toInf False = inftyPoint := by
  rfl

/-- The gluing relation `toFin botPoint = toInf True` in `GlobalCurveSpace`. -/
theorem toFin_botPoint_eq_toInf_true : toFin botPoint = toInf True := by
  simp

/-- `toFin` is injective on `PrimeSpectrum ℤ`. -/
theorem toFin_injective : Function.Injective toFin := by
  intro x y h
  rcases Quotient.exact h with hEq | ⟨_, hFalse⟩ | ⟨hFalse, _⟩
  · exact Sum.inl.inj hEq
  · cases hFalse
  · cases hFalse

@[simp, grind =]
theorem toFin_inj {x y : PrimeSpectrum ℤ} : toFin x = toFin y ↔ x = y :=
  toFin_injective.eq_iff

/-- `toInf` is injective on `Prop`. -/
theorem toInf_injective : Function.Injective toInf := by
  intro p q h
  rcases Quotient.exact h with hEq | ⟨hFalse, _⟩ | ⟨_, hFalse⟩
  · exact Sum.inr.inj hEq
  · cases hFalse
  · cases hFalse

@[simp, grind =]
theorem toInf_inj {p q : Prop} : toInf p = toInf q ↔ p = q :=
  toInf_injective.eq_iff

/-- No finite point `toFin x` coincides with the archimedean closed point `inftyPoint`. -/
@[simp]
theorem toFin_ne_inftyPoint (x : PrimeSpectrum ℤ) : toFin x ≠ inftyPoint := by
  intro h
  rcases Quotient.exact h with hEq | ⟨_, hFalse⟩ | ⟨hFalse, _⟩
  · cases hEq
  · have hFT : False = True := Sum.inr.inj hFalse
    simp at hFT
  · cases hFalse

@[simp]
theorem inftyPoint_ne_etaGlobal : inftyPoint ≠ etaGlobal :=
  fun h ↦ toFin_ne_inftyPoint botPoint h.symm

@[simp]
theorem toFin_primePoint_ne_etaGlobal (p : ℕ) (hp : p.Prime) :
    toFin (primePoint p hp) ≠ etaGlobal := by
  intro h
  exact primePoint_ne_bot p hp (toFin_injective h)

/-- Exhaustive point decomposition of `GlobalCurveSpace` into `etaGlobal`, `inftyPoint`, and the
finite prime points `toFin (primePoint p hp)`. -/
theorem eq_etaGlobal_or_inftyPoint_or_exists_prime (z : GlobalCurveSpace) :
    z = etaGlobal ∨ z = inftyPoint ∨ ∃ p : ℕ, ∃ hp : p.Prime, z = toFin (primePoint p hp) := by
  refine Quotient.inductionOn z fun s ↦ ?_
  rcases s with x | q
  · change toFin x = _ ∨ _
    rcases eq_bot_or_exists_prime x with rfl | ⟨p, hp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  · change toInf q = _ ∨ _
    by_cases hq : q
    · rw [eq_true hq, toInf_true]
      exact Or.inl rfl
    · rw [eq_false hq, toInf_false]
      exact Or.inr (Or.inl rfl)

/-- The image of `toFin` is the complement of the archimedean closed point `inftyPoint`. -/
@[simp, grind =]
theorem range_toFin : Set.range toFin = {inftyPoint}ᶜ := by
  ext z
  simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact toFin_ne_inftyPoint x
  · rcases eq_etaGlobal_or_inftyPoint_or_exists_prime z with rfl | rfl | ⟨p, hp, rfl⟩
    · exact ⟨botPoint, rfl⟩
    · exact absurd rfl hz
    · exact ⟨primePoint p hp, rfl⟩

/-- Open-set criterion on `GlobalCurveSpace`: a subset $W \subseteq |\bar{\mathscr{C}}|$ is open if
and only if its preimages along `toFin` and `toInf` are open in `PrimeSpectrum ℤ` and `Prop`. -/
theorem isOpen_iff_globalCurveSpace (W : Set GlobalCurveSpace) :
    IsOpen W ↔ IsOpen (toFin ⁻¹' W) ∧ IsOpen (toInf ⁻¹' W) := by
  change IsOpen ((Quotient.mk globalCurveSetoid) ⁻¹' W) ↔ _
  rw [isOpen_sum_iff]
  rfl

/-- `toFin` is continuous. -/
@[fun_prop]
theorem continuous_toFin : Continuous toFin :=
  continuous_def.2 fun W hW ↦ (isOpen_iff_globalCurveSpace W).1 hW |>.1

/-- `toInf` is continuous. -/
@[fun_prop]
theorem continuous_toInf : Continuous toInf :=
  continuous_def.2 fun W hW ↦ (isOpen_iff_globalCurveSpace W).1 hW |>.2

/-- The canonical inclusion `toFin : PrimeSpectrum ℤ → GlobalCurveSpace` is an open embedding. -/
theorem isOpenEmbedding_toFin : Topology.IsOpenEmbedding toFin := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_toFin
    toFin_injective fun U hU ↦ ?_
  rw [isOpen_iff_globalCurveSpace, preimage_image_eq U toFin_injective]
  refine ⟨hU, ?_⟩
  rcases (isOpen_iff_empty_or_bot_and_finite_compl U).1 hU with rfl | ⟨hbot, _⟩
  · simp
  · have hpre : toInf ⁻¹' (toFin '' U) = {True} := by
      ext q
      by_cases hq : q
      · have hqT : q = True := eq_true hq
        subst hqT
        simp only [mem_preimage, toInf_true, mem_singleton_iff, iff_true]
        exact ⟨botPoint, hbot, rfl⟩
      · have hqF : q = False := eq_false hq
        subst hqF
        simp
    rw [hpre]
    exact _root_.isOpen_singleton_true

/-- The canonical inclusion `toInf : Prop → GlobalCurveSpace` is a topological embedding. -/
theorem isEmbedding_toInf : Topology.IsEmbedding toInf := by
  refine ⟨⟨?_⟩, toInf_injective⟩
  ext U
  rw [isOpen_induced_iff]
  refine ⟨fun hU ↦ ?_, fun ⟨W, hW, hpre⟩ ↦ hpre ▸ (isOpen_iff_globalCurveSpace W).1 hW |>.2⟩
  rcases (isOpen_sierpinski_iff U).1 hU with rfl | rfl | rfl
  · exact ⟨∅, isOpen_empty, rfl⟩
  · refine ⟨Set.range toFin, isOpenEmbedding_toFin.isOpen_range, ?_⟩
    ext q
    by_cases hq : q
    · have hqT : q = True := eq_true hq
      subst hqT
      simp [← toFin_botPoint]
    · have hqF : q = False := eq_false hq
      subst hqF
      simp
  · exact ⟨Set.univ, isOpen_univ, rfl⟩

/-- The archimedean point `{inftyPoint}` is closed in `GlobalCurveSpace`. -/
theorem isClosed_singleton_inftyPoint : IsClosed ({inftyPoint} : Set GlobalCurveSpace) := by
  rw [← isOpen_compl_iff, ← range_toFin]
  exact isOpenEmbedding_toFin.isOpen_range

/-- Every finite prime point `{toFin (primePoint p hp)}` is closed in `GlobalCurveSpace`. -/
theorem isClosed_singleton_toFin_primePoint (p : ℕ) (hp : p.Prime) :
    IsClosed ({toFin (primePoint p hp)} : Set GlobalCurveSpace) := by
  rw [← isOpen_compl_iff, isOpen_iff_globalCurveSpace]
  have hfin : toFin ⁻¹' ({toFin (primePoint p hp)}ᶜ : Set GlobalCurveSpace) =
      {primePoint p hp}ᶜ := by
    ext x
    simp
  have hinf : toInf ⁻¹' ({toFin (primePoint p hp)}ᶜ : Set GlobalCurveSpace) = Set.univ := by
    ext q
    by_cases hq : q
    · have hqT : q = True := eq_true hq
      subst hqT
      simp [(toFin_primePoint_ne_etaGlobal p hp).symm]
    · have hqF : q = False := eq_false hq
      subst hqF
      simp [(toFin_ne_inftyPoint (primePoint p hp)).symm]
  rw [hfin, hinf]
  exact ⟨(isClosed_singleton_primePoint p hp).isOpen_compl, isOpen_univ⟩

private lemma isClosed_singleton_of_ne_etaGlobal {z : GlobalCurveSpace} (hz : z ≠ etaGlobal) :
    IsClosed ({z} : Set GlobalCurveSpace) := by
  rcases eq_etaGlobal_or_inftyPoint_or_exists_prime z with rfl | rfl | ⟨p, hp, rfl⟩
  · exact absurd rfl hz
  · exact isClosed_singleton_inftyPoint
  · exact isClosed_singleton_toFin_primePoint p hp

/-- `GlobalCurveSpace` is a $T_0$ (Kolmogorov) space. -/
instance instT0SpaceGlobalCurveSpace : T0Space GlobalCurveSpace := by
  refine ⟨fun x y hxy ↦ ?_⟩
  rw [inseparable_iff_forall_isOpen] at hxy
  by_cases hx : x = etaGlobal
  · by_cases hy : y = etaGlobal
    · exact hx.trans hy.symm
    · have hopen : IsOpen ({y}ᶜ : Set GlobalCurveSpace) :=
        (isClosed_singleton_of_ne_etaGlobal hy).isOpen_compl
      have hxmem : x ∈ ({y}ᶜ : Set GlobalCurveSpace) := hx ▸ Ne.symm hy
      exact False.elim ((hxy ({y}ᶜ) hopen).1 hxmem rfl)
  · have hopen : IsOpen ({x}ᶜ : Set GlobalCurveSpace) :=
      (isClosed_singleton_of_ne_etaGlobal hx).isOpen_compl
    have hymem : y ∉ ({x}ᶜ : Set GlobalCurveSpace) :=
      fun hy ↦ (hxy ({x}ᶜ) hopen).2 hy rfl
    exact (not_not.1 hymem).symm

/-- Every nonempty open subset of `GlobalCurveSpace` contains the global generic point
`etaGlobal`. -/
theorem etaGlobal_mem_of_isOpen_nonempty {W : Set GlobalCurveSpace} (hW : IsOpen W)
    (hne : W.Nonempty) : etaGlobal ∈ W := by
  by_contra hnot
  obtain ⟨hfin, hinf⟩ := (isOpen_iff_globalCurveSpace W).1 hW
  have hbot : botPoint ∉ toFin ⁻¹' W := by simpa using hnot
  have hfin_empty : toFin ⁻¹' W = ∅ :=
    ((isOpen_iff_empty_or_bot_and_finite_compl _).1 hfin).resolve_right fun h ↦ hbot h.1
  have htrue : True ∉ toInf ⁻¹' W := by simpa using hnot
  have hinf_empty : toInf ⁻¹' W = ∅ := by
    rcases (isOpen_sierpinski_iff _).1 hinf with h0 | hT | hU
    · exact h0
    · exact False.elim (htrue (hT ▸ mem_singleton True))
    · exact False.elim (htrue (hU ▸ mem_univ True))
  obtain ⟨z, hz⟩ := hne
  rcases eq_etaGlobal_or_inftyPoint_or_exists_prime z with rfl | rfl | ⟨p, hp, rfl⟩
  · exact hnot hz
  · have hmem : False ∈ toInf ⁻¹' W := by simpa using hz
    rw [hinf_empty] at hmem
    exact notMem_empty False hmem
  · have hmem : primePoint p hp ∈ toFin ⁻¹' W := hz
    rw [hfin_empty] at hmem
    exact notMem_empty _ hmem

/-- `GlobalCurveSpace` is an irreducible topological space with generic point `etaGlobal`. -/
instance instIrreducibleSpaceGlobalCurveSpace : IrreducibleSpace GlobalCurveSpace where
  isPreirreducible_univ := by
    intro U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩
    exact ⟨etaGlobal, mem_univ _,
      ⟨etaGlobal_mem_of_isOpen_nonempty hU ⟨x, hxU⟩,
       etaGlobal_mem_of_isOpen_nonempty hV ⟨y, hyV⟩⟩⟩
  toNonempty := ⟨etaGlobal⟩

/-- `GlobalCurveSpace` is quasi-compact. -/
instance instCompactSpaceGlobalCurveSpace : CompactSpace GlobalCurveSpace :=
  Quotient.compactSpace

/-! ### 5. Categorical pushout in `TopCat` -/

/-- Morphism in `TopCat` picking out the generic point `botPoint` of `PrimeSpectrum ℤ`. -/
def botPointTopHom : TopCat.of PUnit.{1} ⟶ TopCat.of (PrimeSpectrum ℤ) :=
  TopCat.ofHom ⟨fun _ ↦ botPoint, continuous_const⟩

/-- Morphism in `TopCat` picking out the generic point `True` of Sierpiński space `Prop`. -/
def truePointTopHom : TopCat.of PUnit.{1} ⟶ TopCat.of Prop :=
  TopCat.ofHom ⟨fun _ ↦ True, continuous_const⟩

/-- Canonical finite-component inclusion morphism in `TopCat`. -/
def toFinTopHom : TopCat.of (PrimeSpectrum ℤ) ⟶ TopCat.of GlobalCurveSpace :=
  TopCat.ofHom ⟨toFin, continuous_toFin⟩

/-- Canonical archimedean-component inclusion morphism in `TopCat`. -/
def toInfTopHom : TopCat.of Prop ⟶ TopCat.of GlobalCurveSpace :=
  TopCat.ofHom ⟨toInf, continuous_toInf⟩

/-- `GlobalCurveSpace` is the categorical pushout in `TopCat` of `PrimeSpectrum ℤ` and Sierpiński
space `Prop` amalgamated over `PUnit` along `botPoint` and `True`. -/
theorem isPushout_globalCurveSpace :
    CategoryTheory.IsPushout botPointTopHom truePointTopHom toFinTopHom toInfTopHom := by
  have hw : botPointTopHom ≫ toFinTopHom = truePointTopHom ≫ toInfTopHom := by
    ext ⟨⟩
    exact toFin_botPoint_eq_toInf_true
  refine { w := hw, isColimit' := ⟨PushoutCocone.isColimitAux' _ fun s ↦ ?_⟩ }
  have hs : s.inl botPoint = s.inr True :=
    CategoryTheory.congr_fun s.condition PUnit.unit
  let descFun : GlobalCurveSpace → s.pt :=
    Quotient.lift (Sum.elim s.inl s.inr) (by
      rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact hs
      · exact hs.symm)
  have hcont : Continuous descFun :=
    continuous_def.2 fun U hU ↦
      (isOpen_iff_globalCurveSpace (descFun ⁻¹' U)).2
        ⟨s.inl.hom.continuous.isOpen_preimage U hU, s.inr.hom.continuous.isOpen_preimage U hU⟩
  refine ⟨TopCat.ofHom ⟨descFun, hcont⟩, ?_, ?_, ?_⟩
  · ext x
    rfl
  · ext q
    rfl
  · intro m hm_inl hm_inr
    ext z
    refine Quotient.inductionOn z fun a ↦ ?_
    rcases a with x | q
    · exact CategoryTheory.congr_fun hm_inl x
    · exact CategoryTheory.congr_fun hm_inr q

end Papers.arxiv_2609_00299

end
