module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Moonflower
public import PaperLib.InformationTheory.Coding.LocallyDecodable
public import PaperLib.InformationTheory.Coding.MatchingVectorCode

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

/-!
# Definitions and Preliminaries for $3$-Restricted Matching Vector Families

This module formalizes Section 1 (Definitions 1 and 2) and Section 2.1–2.2 (Lemma 5, Definition 6,
Lemma 7, and Definition 8) of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for
$3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`), on top of canonical shared
carriers in `PaperLib`:

- **Definition 1 (`def:mvf`)**: $S$-matching vector families (`IsSMatchingVectorFamily`),
  unrestricted matching vector families (`IsMatchingVectorFamily`), $r$-restricted matching vector
  families (`IsRestrictedMVF`), and the extremal quantities $\mathrm{MV}(m, n)$ (`maxMVFSize`) and
  $\mathrm{MV}(m, n, r)$ (`maxRestrictedMVFSize`).
- **Definition 2 (`def:ldc`)**: Adaptive oracle algorithms (`OracleQueryAlg`) and
  $(r, \delta, \varepsilon)$-locally decodable codes (`LocallyDecodableDecoder`,
  `IsLocallyDecodableCode`).
- **Lemma 5 (`lem:residues_bdl`)**: A divisor-minimal $S$-matching vector family modulo $m$ has
  at most $|S|$ distinct prime factors (`primeFactors_card_le_of_minimal_sMVF`).
- **Definition 6 (`def:typical-mvf`)**: Typical $3$-restricted matching vector families modulo
  $m = p^a q^b$ (`IsTypicalThreeRestrictedMVF`), together with prime-power obstruction
  (`not_isTypicalThreeRestrictedMVF_of_isPrimePow`).
- **Lemma 7 (`lem:residues`)**: Every divisor-minimal $3$-restricted matching vector family modulo
  a non-prime-power modulus $m \ge 2$ is typical
  (`isTypicalThreeRestrictedMVF_of_minimal_not_isPrimePow`).
- **Definition 8 (`def:moonflower`)**: $L$-moonflowers (`IsUniqueElement`, `IsMoonflower`,
  `IsMoonflowerFamily`, `moonflowerNum`).
-/

namespace Papers.arxiv_2608_27859

open scoped BigOperators

public section

/-! ## Section 1: Matching Vector Families (Definition 1) -/

/-- **Definition 1 (`def:mvf`)**: $S$-matching vector family in $\mathbb{Z}_m^n$. -/
abbrev IsSMatchingVectorFamily := @InformationTheory.IsSMatchingVectorFamily

/-- **Definition 1 (`def:mvf`)**: Unrestricted matching vector family in $\mathbb{Z}_m^n$. -/
abbrev IsMatchingVectorFamily := @InformationTheory.IsMatchingVectorFamily

/-- **Definition 1 (`def:mvf`)**: $r$-restricted matching vector family in $\mathbb{Z}_m^n$. -/
abbrev IsRestrictedMVF := @InformationTheory.IsRestrictedMVF

/-- $\mathrm{MV}(m, n)$ (`def:mvf`): maximum size of a matching vector family in
$\mathbb{Z}_m^n$. -/
noncomputable abbrev maxMVFSize := InformationTheory.maxMVFSize

/-- $\mathrm{MV}(m, n, r)$ (`def:mvf`): maximum size of an $r$-restricted matching vector family
in $\mathbb{Z}_m^n$. -/
noncomputable abbrev maxRestrictedMVFSize := InformationTheory.maxRestrictedMVFSize

/-! ## Section 2: Locally Decodable Codes (Definition 2) -/

/-- **Adaptive $r$-query oracle algorithm (`def:ldc`)**: decision tree making at most $r$ adaptive
coordinate queries to a received word $y : \mathrm{Fin}\ N \to A$. -/
abbrev OracleQueryAlg.{u} := @InformationTheory.OracleQueryAlg.{u}

/-- **Definition 2 (`def:ldc`)**: Randomized $(r, \delta, \varepsilon)$-local decoder for a code
$C : (\mathrm{Fin}\ K \to A) \to (\mathrm{Fin}\ N \to A)$. -/
abbrev LocallyDecodableDecoder.{v, u} := @InformationTheory.LocallyDecodableDecoder.{v, u}

/-- **Definition 2 (`def:ldc`)**: Predicate asserting that a code admits an
$(r, \delta, \varepsilon)$-local decoder. -/
abbrev IsLocallyDecodableCode.{v, u} := @InformationTheory.IsLocallyDecodableCode.{v, u}

/-! ## Section 3: Reduction Modulo Divisors and Typical $3$-Restricted MVFs -/

/-- Entrywise reduction of a vector family in $\mathbb{Z}_m^n$ modulo $m'$. -/
abbrev reduceFamilyMod := @InformationTheory.reduceFamilyMod

/-- **Lemma 5 (`lem:residues_bdl`, `prelims.tex` lines 23–25)**: A divisor-minimal $S$-matching
vector family modulo $m$ has at most $|S|$ distinct prime factors. -/
theorem primeFactors_card_le_of_minimal_sMVF {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (hMVF : IsSMatchingVectorFamily S u v)
    (hmin : ∀ m' : ℕ, m' ∣ m → m' < m →
      ¬ IsMatchingVectorFamily (reduceFamilyMod m' u) (reduceFamilyMod m' v)) :
    m.primeFactors.card ≤ S.card :=
  InformationTheory.primeFactors_card_le_of_minimal_sMVF hMVF hmin

/-- For $x \in \mathbb{Z}_m$ with $m \neq 0$, its reduction modulo $d$ is $0$ if and only if
$d \mid x.\mathrm{val}$. -/
private theorem zmod_cast_eq_zero_iff_dvd_val {m d : ℕ} [NeZero m] (x : ZMod m) :
    (ZMod.cast x : ZMod d) = 0 ↔ d ∣ x.val := by
  rw [ZMod.cast_eq_val, CharP.cast_eq_zero_iff (ZMod d) d x.val]

/-- **Definition 6 (`def:typical-mvf`, `prelims.tex` lines 29–43)**: A $3$-restricted matching
vector family $(\mathcal{U}, \mathcal{V})$ modulo $m$ is *typical* if $m = p^a q^b$ for distinct
primes $p \neq q$ and integers $a, b \ge 1$, and there exist $\alpha, \beta \in \mathbb{Z}_m$ such
that $(\mathcal{U}, \mathcal{V})$ is an $\{\alpha, \beta\}$-MVF satisfying
$\alpha \equiv 0 \pmod{p^a q^{b-1}}$, $\alpha \not\equiv 0 \pmod{q^b}$,
$\beta \equiv 0 \pmod{p^{a-1} q^b}$, and $\beta \not\equiv 0 \pmod{p^a}$. -/
def IsTypicalThreeRestrictedMVF {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) : Prop :=
  ∃ (p q a b : ℕ) (α β : ZMod m),
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
    m = p ^ a * q ^ b ∧
    IsSMatchingVectorFamily {α, β} u v ∧
    p ^ a * q ^ (b - 1) ∣ α.val ∧ ¬ (q ^ b ∣ α.val) ∧
    p ^ (a - 1) * q ^ b ∣ β.val ∧ ¬ (p ^ a ∣ β.val)

theorem isTypicalThreeRestrictedMVF_def {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsTypicalThreeRestrictedMVF u v =
      (∃ (p q a b : ℕ) (α β : ZMod m),
        p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
        m = p ^ a * q ^ b ∧
        IsSMatchingVectorFamily {α, β} u v ∧
        p ^ a * q ^ (b - 1) ∣ α.val ∧ ¬ (q ^ b ∣ α.val) ∧
        p ^ (a - 1) * q ^ b ∣ β.val ∧ ¬ (p ^ a ∣ β.val)) := by
  rfl

theorem isTypicalThreeRestrictedMVF_iff {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsTypicalThreeRestrictedMVF u v ↔
      ∃ (p q a b : ℕ) (α β : ZMod m),
        p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
        m = p ^ a * q ^ b ∧
        IsSMatchingVectorFamily {α, β} u v ∧
        p ^ a * q ^ (b - 1) ∣ α.val ∧ ¬ (q ^ b ∣ α.val) ∧
        p ^ (a - 1) * q ^ b ∣ β.val ∧ ¬ (p ^ a ∣ β.val) :=
  Iff.rfl

/-- Every typical $3$-restricted matching vector family has a nonzero modulus $m$. -/
theorem IsTypicalThreeRestrictedMVF.neZero_m {m n K : ℕ} {u v : Fin K → Fin n → ZMod m}
    (h : IsTypicalThreeRestrictedMVF u v) : NeZero m := by
  rw [isTypicalThreeRestrictedMVF_iff] at h
  rcases h with ⟨p, q, a, b, _, _, hp, hq, _, _, _, rfl, _⟩
  exact ⟨mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)⟩

/-- Every typical $3$-restricted matching vector family has modulus $m \ge 6$ (hence $m \ge 2$). -/
theorem IsTypicalThreeRestrictedMVF.six_le_modulus {m n K : ℕ} {u v : Fin K → Fin n → ZMod m}
    (h : IsTypicalThreeRestrictedMVF u v) : 6 ≤ m := by
  rw [isTypicalThreeRestrictedMVF_iff] at h
  rcases h with ⟨p, q, a, b, _, _, hp, hq, hpq, ha, hb, rfl, _⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  have hqb : q ≤ q ^ b := Nat.le_self_pow (by omega) q
  by_cases hp_eq : p = 2
  · have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    nlinarith
  · have hp3 : 3 ≤ p := by omega
    nlinarith

/-- Every typical $3$-restricted matching vector family is in particular $3$-restricted. -/
theorem IsTypicalThreeRestrictedMVF.isRestrictedMVF {m n K : ℕ} {u v : Fin K → Fin n → ZMod m}
    (h : IsTypicalThreeRestrictedMVF u v) : IsRestrictedMVF 3 u v := by
  rw [isTypicalThreeRestrictedMVF_iff] at h
  rcases h with ⟨_, _, _, _, α, β, _, _, _, _, _, _, hMVF, _⟩
  refine (InformationTheory.isRestrictedMVF_iff 3 u v).mpr ⟨{α, β}, ?_, hMVF⟩
  have hcard : ({α, β} : Finset (ZMod m)).card ≤ 2 := Finset.card_le_two
  omega

/-- Every typical $3$-restricted matching vector family is an unrestricted matching vector
family. -/
theorem IsTypicalThreeRestrictedMVF.isMatchingVectorFamily {m n K : ℕ}
    {u v : Fin K → Fin n → ZMod m} (h : IsTypicalThreeRestrictedMVF u v) :
    IsMatchingVectorFamily u v :=
  h.isRestrictedMVF.isMatchingVectorFamily

/-- The left vector list of any typical $3$-restricted matching vector family is injective. -/
theorem IsTypicalThreeRestrictedMVF.injective_left {m n K : ℕ} {u v : Fin K → Fin n → ZMod m}
    (h : IsTypicalThreeRestrictedMVF u v) : Function.Injective u :=
  h.isMatchingVectorFamily.injective_left

/-- No matching vector family modulo a prime power can be typical. -/
theorem not_isTypicalThreeRestrictedMVF_of_isPrimePow {m n K : ℕ}
    (u v : Fin K → Fin n → ZMod m) (hpp : IsPrimePow m) :
    ¬ IsTypicalThreeRestrictedMVF u v := by
  intro h
  rw [isTypicalThreeRestrictedMVF_iff] at h
  rcases h with ⟨p, q, a, b, _, _, hp, hq, hpq, ha, hb, hm, _⟩
  rw [hm] at hpp
  rcases hpp with ⟨r, k, hr, hk, hrk⟩
  have hrp : r.Prime := Nat.prime_iff.mpr hr
  have hp_dvd : p ∣ r ^ k := by
    rw [hrk]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) (q ^ b)
  have hq_dvd : q ∣ r ^ k := by
    rw [hrk]
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) (p ^ a)
  have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow hp_dvd)
  have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp (hq.dvd_of_dvd_pow hq_dvd)
  exact hpq (hpr.trans hqr.symm)

/-- **Lemma 7 (`lem:residues`, `prelims.tex` lines 47–49)**: Let $(\mathcal{U}, \mathcal{V})$ be a
$3$-restricted matching vector family modulo $m \ge 2$ such that for any proper divisor $m' \mid m$,
$(\mathcal{U}, \mathcal{V})$ is not a $3$-restricted matching vector family modulo $m'$, and $m$ is
not a prime power. Then $(\mathcal{U}, \mathcal{V})$ is a typical $3$-restricted matching vector
family. -/
theorem isTypicalThreeRestrictedMVF_of_minimal_not_isPrimePow {m n K : ℕ}
    {u v : Fin K → Fin n → ZMod m} (hm2 : 2 ≤ m) (h3 : IsRestrictedMVF 3 u v)
    (hmin : ∀ m' : ℕ, m' ∣ m → m' < m →
      ¬ IsRestrictedMVF 3 (reduceFamilyMod m' u) (reduceFamilyMod m' v))
    (hnotpp : ¬ IsPrimePow m) :
    IsTypicalThreeRestrictedMVF u v := by
  classical
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  rcases (InformationTheory.isRestrictedMVF_iff 3 u v).mp h3 with ⟨S, hScard, hSMVF⟩
  have hmin_mvf : ∀ m' : ℕ, m' ∣ m → m' < m →
      ¬ IsMatchingVectorFamily (reduceFamilyMod m' u) (reduceFamilyMod m' v) := by
    intro m' hdvd hlt hmvf
    exact hmin m' hdvd hlt
      ((hSMVF.isRestrictedMVF_reduceFamilyMod_of_isMatchingVectorFamily hdvd hmvf).mono hScard)
  have hpf_le : m.primeFactors.card ≤ S.card :=
    primeFactors_card_le_of_minimal_sMVF hSMVF hmin_mvf
  have hpf_ne_zero : m.primeFactors.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0
    omega
  have hpf_ne_one : m.primeFactors.card ≠ 1 := by
    intro h1
    rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨p, hp_eq⟩
    have hp_mem : p ∈ m.primeFactors := by simp [hp_eq]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have ha_pos : 0 < m.factorization p :=
      hp_prime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hm_pow : m = p ^ m.factorization p := by
      have hprod := Nat.prod_primeFactors_pow_factorization hm0
      simpa [hp_eq] using hprod
    exact hnotpp (hm_pow ▸ hp_prime.isPrimePow.pow ha_pos.ne')
  have hpf_eq_two : m.primeFactors.card = 2 := by omega
  have hS_eq_two : S.card = 2 := by omega
  rw [Finset.card_eq_two] at hpf_eq_two
  rcases hpf_eq_two with ⟨p, q, hpq, hpf_eq⟩
  have hp_mem : p ∈ m.primeFactors := by simp [hpf_eq]
  have hq_mem : q ∈ m.primeFactors := by simp [hpf_eq]
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  let a := m.factorization p
  let b := m.factorization q
  have ha : 1 ≤ a := hp_prime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp_mem)
  have hb : 1 ≤ b := hq_prime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hq_mem)
  have hm_eq : m = p ^ a * q ^ b := by
    have hprod := Nat.prod_primeFactors_pow_factorization hm0
    rw [hpf_eq, Finset.prod_pair hpq] at hprod
    exact hprod
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  have hcop_pow : Nat.Coprime (p ^ a) (q ^ b) := hcop_pq.pow a b
  -- First proper divisor: m₁ = p^a * q^(b-1)
  let m₁ := p ^ a * q ^ (b - 1)
  have hm₁_dvd : m₁ ∣ m := ⟨q, by
    dsimp [m₁]
    rw [hm_eq, mul_assoc, ← pow_succ, Nat.sub_add_cancel hb]⟩
  have hm₁_lt : m₁ < m := by
    have hm_m₁ : m = m₁ * q := by
      dsimp [m₁]
      rw [hm_eq, mul_assoc, ← pow_succ, Nat.sub_add_cancel hb]
    have hm₁_pos : 0 < m₁ := mul_pos (pow_pos hp_prime.pos a) (pow_pos hq_prime.pos (b - 1))
    rw [hm_m₁]
    exact lt_mul_of_one_lt_right hm₁_pos hq_prime.one_lt
  have hnot₁ := hmin_mvf m₁ hm₁_dvd hm₁_lt
  dsimp only [IsMatchingVectorFamily] at hnot₁
  rw [InformationTheory.isMatchingVectorFamily_iff, not_and_or] at hnot₁
  have hdiag₁ : ∀ i : Fin K, reduceFamilyMod m₁ u i ⬝ᵥ reduceFamilyMod m₁ v i = 0 := by
    intro i
    rw [InformationTheory.reduceFamilyMod_dotProduct hm₁_dvd, hSMVF.dotProduct_self i,
      ZMod.cast_zero]
  have hex₁ : ∃ α ∈ S, m₁ ∣ α.val := by
    rcases hnot₁ with h1 | h2
    · exact False.elim (h1 hdiag₁)
    · push Not at h2
      rcases h2 with ⟨i, j, hij, hz⟩
      rw [InformationTheory.reduceFamilyMod_dotProduct hm₁_dvd,
        zmod_cast_eq_zero_iff_dvd_val] at hz
      exact ⟨u i ⬝ᵥ v j, hSMVF.dotProduct_mem_of_ne hij, hz⟩
  rcases hex₁ with ⟨α, hαS, hα_dvd⟩
  have hα_ndvd : ¬ (q ^ b ∣ α.val) := by
    intro hqb
    have hpa : p ^ a ∣ α.val := dvd_trans (dvd_mul_right (p ^ a) (q ^ (b - 1))) hα_dvd
    have hm_dvd : m ∣ α.val := by
      conv_lhs => rw [hm_eq]
      exact hcop_pow.mul_dvd_of_dvd_of_dvd hpa hqb
    have hα_pos : 0 < α.val := by
      by_contra h0
      have : α = 0 := (ZMod.val_eq_zero α).mp (Nat.le_zero.mp (not_lt.mp h0))
      exact hSMVF.zero_notMem (this ▸ hαS)
    exact Nat.not_le_of_gt (ZMod.val_lt α) (Nat.le_of_dvd hα_pos hm_dvd)
  -- Second proper divisor: m₂ = p^(a-1) * q^b
  let m₂ := p ^ (a - 1) * q ^ b
  have hm₂_dvd : m₂ ∣ m := ⟨p, by
    dsimp [m₂]
    rw [hm_eq]
    calc p ^ a * q ^ b = p ^ ((a - 1) + 1) * q ^ b := by rw [Nat.sub_add_cancel ha]
      _ = (p ^ (a - 1) * q ^ b) * p := by rw [pow_succ]; ring⟩
  have hm₂_lt : m₂ < m := by
    have hm_m₂ : m = m₂ * p := by
      dsimp [m₂]
      rw [hm_eq]
      calc p ^ a * q ^ b = p ^ ((a - 1) + 1) * q ^ b := by rw [Nat.sub_add_cancel ha]
        _ = (p ^ (a - 1) * q ^ b) * p := by rw [pow_succ]; ring
    have hm₂_pos : 0 < m₂ := mul_pos (pow_pos hp_prime.pos (a - 1)) (pow_pos hq_prime.pos b)
    rw [hm_m₂]
    exact lt_mul_of_one_lt_right hm₂_pos hp_prime.one_lt
  have hnot₂ := hmin_mvf m₂ hm₂_dvd hm₂_lt
  dsimp only [IsMatchingVectorFamily] at hnot₂
  rw [InformationTheory.isMatchingVectorFamily_iff, not_and_or] at hnot₂
  have hdiag₂ : ∀ i : Fin K, reduceFamilyMod m₂ u i ⬝ᵥ reduceFamilyMod m₂ v i = 0 := by
    intro i
    rw [InformationTheory.reduceFamilyMod_dotProduct hm₂_dvd, hSMVF.dotProduct_self i,
      ZMod.cast_zero]
  have hex₂ : ∃ β ∈ S, m₂ ∣ β.val := by
    rcases hnot₂ with h1 | h2
    · exact False.elim (h1 hdiag₂)
    · push Not at h2
      rcases h2 with ⟨i, j, hij, hz⟩
      rw [InformationTheory.reduceFamilyMod_dotProduct hm₂_dvd,
        zmod_cast_eq_zero_iff_dvd_val] at hz
      exact ⟨u i ⬝ᵥ v j, hSMVF.dotProduct_mem_of_ne hij, hz⟩
  rcases hex₂ with ⟨β, hβS, hβ_dvd⟩
  have hβ_ndvd : ¬ (p ^ a ∣ β.val) := by
    intro hpa
    have hqb : q ^ b ∣ β.val := dvd_trans (dvd_mul_left (q ^ b) (p ^ (a - 1))) hβ_dvd
    have hm_dvd : m ∣ β.val := by
      conv_lhs => rw [hm_eq]
      exact hcop_pow.mul_dvd_of_dvd_of_dvd hpa hqb
    have hβ_pos : 0 < β.val := by
      by_contra h0
      have : β = 0 := (ZMod.val_eq_zero β).mp (Nat.le_zero.mp (not_lt.mp h0))
      exact hSMVF.zero_notMem (this ▸ hβS)
    exact Nat.not_le_of_gt (ZMod.val_lt β) (Nat.le_of_dvd hβ_pos hm_dvd)
  have hαβ : α ≠ β := by
    intro heq
    apply hα_ndvd
    rw [heq]
    exact dvd_trans (dvd_mul_left (q ^ b) (p ^ (a - 1))) hβ_dvd
  have hS_pair : ({α, β} : Finset (ZMod m)) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hS_eq_two, Finset.card_pair hαβ]
  have hMVF_pair : IsSMatchingVectorFamily {α, β} u v := by
    rwa [hS_pair]
  exact ⟨p, q, a, b, α, β, hp_prime, hq_prime, hpq, ha, hb, hm_eq, hMVF_pair,
    hα_dvd, hα_ndvd, hβ_dvd, hβ_ndvd⟩

/-! ## Section 4: Moonflowers (Definition 8) -/

/-- **Definition 8 (`def:moonflower`)**: Unique element $x \in A_h$ belonging to no other
$A_t$ ($t \neq h$). -/
abbrev IsUniqueElement := @Finset.IsUniqueElement

/-- **Definition 8 (`def:moonflower`)**: Indexed moonflower family. -/
abbrev IsMoonflower := @Finset.IsMoonflower

/-- Finite set-family formulation of a moonflower. -/
abbrev IsMoonflowerFamily := @Finset.IsMoonflowerFamily

/-- Maximum size of a moonflower subfamily inside a finite set family. -/
noncomputable abbrev moonflowerNum := @Finset.moonflowerNum

end

end Papers.arxiv_2608_27859
