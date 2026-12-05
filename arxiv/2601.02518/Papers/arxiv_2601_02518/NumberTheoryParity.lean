module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_02518.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Chinese Remainder Theorem Parity Criteria and Nontrivial Square Roots

Formalization of Section 3.1 of Cadavid, Hoyos, Jorgenson, Smajlović, and Vélez
(`arXiv:2601.02518v1`): CRT ring and unit-group isomorphisms, cyclicity of odd prime-power unit
groups, nontrivial square-root extraction from decreasing-valuation parity pairs, nontrivial
divisor extraction via `gcd(x - 1, N)`, dyadic repetition reduction, and the exact uniform
probability `p(m) = 1 - (m + 1) / 2^m` of the good-parity event.

## Main declarations

- `Papers.arxiv_2601_02518.crtRingEquiv`,
  `Papers.arxiv_2601_02518.crtUnitsEquiv`,
  `Papers.arxiv_2601_02518.isCyclic_units_primePow_of_odd`,
  `Papers.arxiv_2601_02518.totientTwoVal`,
  `Papers.arxiv_2601_02518.dyadicBound_eq_floor_logb`: CRT decompositions, cyclicity of odd
  prime-power unit groups, $2$-adic valuation $c_p = v_2(\varphi(p^{e_p}))$, and real floor
  characterization of `dyadicBound`.
- `Papers.arxiv_2601_02518.even_iff_isSquare_pow`,
  `Papers.arxiv_2601_02518.nontrivial_sqrt_of_parity`,
  `Papers.arxiv_2601_02518.nontrivial_sqrt_zmod_of_parity`,
  `Papers.arxiv_2601_02518.nontrivial_gcd_of_nontrivial_sqrt`: generator-independent parity
  characterization, existence of a nontrivial square root of $1$ modulo $N$, and nontrivial
  divisor extraction via $\gcd(x - 1, N)$.
- `Papers.arxiv_2601_02518.dyadicOrbit`,
  `Papers.arxiv_2601_02518.exists_odd_mul_pow_two_of_repetition`,
  `Papers.arxiv_2601_02518.decreasingPrimeOrder`,
  `Papers.arxiv_2601_02518.parityVec`,
  `Papers.arxiv_2601_02518.IsGoodParity`,
  `Papers.arxiv_2601_02518.card_isGoodParity_units`,
  `Papers.arxiv_2601_02518.prob_isGoodParity_units`,
  `Papers.arxiv_2601_02518.nontrivial_sqrt_of_isGoodParity`: dyadic repetition reduction and
  exact uniform probability $p(m)$ of `IsGoodParity`.

## Source correspondence

Corresponds to Section 3 (, , ,
, Proposition , ,
Lemma ) of
`main_Jan1_PH_final.tex` (`arXiv:2601.02518v1`).

## Formalization Notes

In Lemma , the exact probability $p(m) = 1 - (m + 1) / 2^m$ holds for
the sufficient decreasing-valuation parity event (`prob_isGoodParity_units`) and acts as a lower
bound on producing a nontrivial square root of unity (`prob_even_orderOf_nontrivial_sqrt_ge` in
`OrderOddification.lean`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02518

/-! ### Standing CRT setup and real floor formula for `dyadicBound` -/

/-- Any odd natural number is nonzero. -/
lemma odd_ne_zero {N : ℕ} (hN : Odd N) : N ≠ 0 := by rintro rfl; rcases hN with ⟨k, hk⟩; omega

/-- The Chinese Remainder Theorem ring isomorphism
$\mathbb{Z}/N\mathbb{Z} \simeq \prod_{p \mid N} \mathbb{Z}/p^{e_p}\mathbb{Z}$ for $N \neq 0$. -/
noncomputable def crtRingEquiv {N : ℕ} (hN : N ≠ 0) :
    ZMod N ≃+* ∀ p : N.primeFactors, ZMod ((p : ℕ) ^ N.factorization p) := ZMod.equivPi N hN

/-- Unfolding lemma for `crtRingEquiv`. -/
lemma crtRingEquiv_def {N : ℕ} (hN : N ≠ 0) :
    crtRingEquiv hN = ZMod.equivPi N hN := by unfold crtRingEquiv; rfl

/-- Coordinate projection of `crtRingEquiv`. -/
@[simp] lemma crtRingEquiv_apply {N : ℕ} (hN : N ≠ 0) (x : ZMod N) (p : N.primeFactors) :
    crtRingEquiv hN x p =
      ZMod.castHom (Nat.ordProj_dvd N p.1) (ZMod ((p : ℕ) ^ N.factorization p)) x :=
  DFunLike.congr_fun (Subsingleton.elim
    ((Pi.evalRingHom (fun q : N.primeFactors ↦ ZMod ((q : ℕ) ^ N.factorization q)) p).comp
      (crtRingEquiv hN).toRingHom)
    (ZMod.castHom (Nat.ordProj_dvd N p.1) (ZMod ((p : ℕ) ^ N.factorization p)))) x

/-- The Chinese Remainder Theorem isomorphism on unit groups
$(\mathbb{Z}/N\mathbb{Z})^\ast \simeq \prod_{p \mid N} (\mathbb{Z}/p^{e_p}\mathbb{Z})^\ast$. -/
noncomputable def crtUnitsEquiv {N : ℕ} (hN : N ≠ 0) :
    (ZMod N)ˣ ≃* ∀ p : N.primeFactors, (ZMod ((p : ℕ) ^ N.factorization p))ˣ :=
  (Units.mapEquiv (crtRingEquiv hN).toMulEquiv).trans MulEquiv.piUnits

/-- Unfolding lemma for `crtUnitsEquiv`. -/
lemma crtUnitsEquiv_def {N : ℕ} (hN : N ≠ 0) :
    crtUnitsEquiv hN = (Units.mapEquiv (crtRingEquiv hN).toMulEquiv).trans MulEquiv.piUnits := by
  unfold crtUnitsEquiv; rfl

/-- Coercion of `crtUnitsEquiv` to `ZMod` agrees with `crtRingEquiv`. -/
@[simp] lemma val_crtUnitsEquiv_apply {N : ℕ} (hN : N ≠ 0) (a : (ZMod N)ˣ) (p : N.primeFactors) :
    ((crtUnitsEquiv hN a p : (ZMod ((p : ℕ) ^ N.factorization p))ˣ) :
      ZMod ((p : ℕ) ^ N.factorization p)) = crtRingEquiv hN (a : ZMod N) p := by
  unfold crtUnitsEquiv; rfl

/-- `crtUnitsEquiv` sends `-1` to `-1` in every prime-power component. -/
@[simp] lemma crtUnitsEquiv_neg_one {N : ℕ} (hN : N ≠ 0) (p : N.primeFactors) :
    crtUnitsEquiv hN (-1) p = -1 := by
  apply Units.ext; rw [val_crtUnitsEquiv_apply, Units.val_neg, Units.val_one, map_neg, map_one,
    Pi.neg_apply, Pi.one_apply, Units.val_neg, Units.val_one]

private lemma primePow_ne_zero_of_mem {N p : ℕ} (hp : p ∈ N.primeFactors) :
    p ^ N.factorization p ≠ 0 :=
  pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma odd_of_mem_primeFactors {N p : ℕ} (hN : Odd N) (hp : p ∈ N.primeFactors) : Odd p :=
  hN.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)

/-- For an odd integer $N$ and any prime factor $p \mid N$, the prime-power unit group
$(\mathbb{Z}/p^{e_p}\mathbb{Z})^\ast$ is cyclic. -/
theorem isCyclic_units_primePow_of_odd {N p : ℕ} (hN : Odd N) (hp : p ∈ N.primeFactors) :
    IsCyclic (ZMod (p ^ N.factorization p))ˣ :=
  ZMod.isCyclic_units_of_prime_pow p (Nat.prime_of_mem_primeFactors hp)
    (fun h2 ↦ Nat.not_even_iff_odd.mpr (h2 ▸ odd_of_mem_primeFactors hN hp) even_two) _

/-- The $2$-adic valuation $c_p = v_2(\varphi(p^{e_p}))$ of the totient of the $p$-primary
component of $N$. -/
def totientTwoVal (N p : ℕ) : ℕ := (Nat.totient (p ^ N.factorization p)).factorization 2

/-- Unfolding lemma for `totientTwoVal`. -/
lemma totientTwoVal_def (N p : ℕ) :
    totientTwoVal N p = (Nat.totient (p ^ N.factorization p)).factorization 2 := by
  unfold totientTwoVal; rfl

/-- For an odd integer $N$ and any $p \in N.\mathrm{primeFactors}$, the totient
$\varphi(p^{e_p})$ is even, so its $2$-adic valuation `totientTwoVal N p` is positive. -/
theorem totientTwoVal_pos {N p : ℕ} (hN : Odd N) (hp : p ∈ N.primeFactors) :
    0 < totientTwoVal N p := by
  have he : 0 < N.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have h2dvd : 2 ∣ Nat.totient (p ^ N.factorization p) := by
    rw [Nat.totient_prime_pow (Nat.prime_of_mem_primeFactors hp) he]
    rcases odd_of_mem_primeFactors hN hp with ⟨k, rfl⟩
    exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
  exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (primePow_ne_zero_of_mem hp))).ne' h2dvd

/-- For an odd integer $N$ and $p \in N.\mathrm{primeFactors}$, $\varphi(p^{e_p})$ is even. -/
theorem even_totient_primePow_of_odd {N p : ℕ} (hN : Odd N) (hp : p ∈ N.primeFactors) :
    Even (Nat.totient (p ^ N.factorization p)) :=
  even_iff_two_dvd.mpr (Nat.dvd_of_factorization_pos (totientTwoVal_pos hN hp).ne')

/-- For every natural number $N$, the real cast of `dyadicBound N` equals
$\lfloor \log_2 N \rfloor + 1$. -/
theorem dyadicBound_eq_floor_logb (N : ℕ) :
    (dyadicBound N : ℝ) = (⌊Real.logb 2 N⌋ : ℝ) + 1 := by
  have hlog : (⌊Real.logb 2 N⌋ : ℤ) = (Nat.log 2 N : ℤ) := by
    have h := Real.floor_logb_natCast (b := 2) (r := (N : ℝ)) (Nat.cast_nonneg N)
    simpa [Int.log_natCast] using h
  rw [dyadicBound_def, Nat.cast_add, Nat.cast_one, hlog, Int.cast_natCast]

/-! ### Generator-independent parity and nontrivial square roots of unity -/

/-- In a finite cyclic group of even order with generator $u$, an exponent $d$ is even if and
only if $u^d$ is a square in $G$. -/
theorem even_iff_isSquare_pow {G : Type*} [CommGroup G] [Finite G] {u : G}
    (hu : ∀ g : G, g ∈ Subgroup.zpowers u) (heven : Even (Nat.card G)) (d : ℕ) :
    Even d ↔ IsSquare (u ^ d) := by
  refine ⟨fun hd ↦ hd.isSquare_pow u, fun ⟨r, hr⟩ ↦ ?_⟩
  rcases mem_powers_iff_mem_zpowers.mpr (hu r) with ⟨k, rfl⟩
  have hmod : d ≡ 2 * k [MOD orderOf u] := pow_eq_pow_iff_modEq.mp (by rw [hr, two_mul, pow_add])
  rw [orderOf_eq_card_of_forall_mem_zpowers hu] at hmod
  have hmod2 : d ≡ 2 * k [MOD 2] := hmod.of_dvd (even_iff_two_dvd.mp heven)
  rw [Nat.ModEq, Nat.mul_mod_right] at hmod2; exact Nat.even_iff.mpr hmod2

private lemma odd_iff_not_isSquare_pow {G : Type*} [CommGroup G] [Finite G] {u : G}
    (hu : ∀ g : G, g ∈ Subgroup.zpowers u) (heven : Even (Nat.card G)) (d : ℕ) :
    Odd d ↔ ¬ IsSquare (u ^ d) := by
  rw [← Nat.not_even_iff_odd, even_iff_isSquare_pow hu heven d]

private lemma neg_one_ne_one_primePow {N p : ℕ} (hN : Odd N) (hp : p ∈ N.primeFactors) :
    (-1 : (ZMod (p ^ N.factorization p))ˣ) ≠ 1 := fun h ↦ by
  have hval : (-1 : ZMod (p ^ N.factorization p)) = 1 := congrArg Units.val h
  have h1 : (1 : ZMod (p ^ N.factorization p)) + 1 = 0 := by nth_rw 1 [← hval]; simp
  have hdvd : p ∣ 2 := (dvd_pow_self p (Finsupp.mem_support_iff.mp hp)).trans
    ((ZMod.natCast_eq_zero_iff 2 _).mp (by simpa [one_add_one_eq_two] using h1))
  have hp2 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mp hdvd
  exact Nat.not_even_iff_odd.mpr (hp2 ▸ odd_of_mem_primeFactors hN hp) even_two

/-- Given an odd integer $N$, an element $a \in (\mathbb{Z}/N\mathbb{Z})^\ast$, an odd integer $q$,
and the least $s \ge 0$ such that $a^{2^s q} = 1$, if there exist prime factors
$p_1, p_2 \in N.\mathrm{primeFactors}$ with $c_{p_1} \ge c_{p_2}$ such that the CRT projection of
$a$ at $p_1$ is an odd power of a generator $u_1$ and at $p_2$ is an even power of a generator
$u_2$, then $s > 0$ and $x = a^{2^{s-1} q}$ is a nontrivial square root of $1$ in
$(\mathbb{Z}/N\mathbb{Z})^\ast$ (i.e., $x^2 = 1$, $x \neq 1$, and $x \neq -1$). -/
theorem nontrivial_sqrt_of_parity {N : ℕ} (hN : Odd N) (a : (ZMod N)ˣ) {q s : ℕ}
    (hq : Odd q) (hs : a ^ (2 ^ s * q) = 1) (hs_min : ∀ s' < s, a ^ (2 ^ s' * q) ≠ 1)
    {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ N.primeFactors) (hp₂ : p₂ ∈ N.primeFactors)
    (hc : totientTwoVal N p₂ ≤ totientTwoVal N p₁)
    {u₁ : (ZMod (p₁ ^ N.factorization p₁))ˣ} (hu₁ : ∀ g, g ∈ Subgroup.zpowers u₁)
    {u₂ : (ZMod (p₂ ^ N.factorization p₂))ˣ} (hu₂ : ∀ g, g ∈ Subgroup.zpowers u₂)
    {d₁ d₂ : ℕ}
    (ha₁ : crtUnitsEquiv (odd_ne_zero hN) a ⟨p₁, hp₁⟩ = u₁ ^ d₁)
    (ha₂ : crtUnitsEquiv (odd_ne_zero hN) a ⟨p₂, hp₂⟩ = u₂ ^ d₂)
    (hd₁ : Odd d₁) (hd₂ : Even d₂) :
    0 < s ∧ let x := a ^ (2 ^ (s - 1) * q); x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1 := by
  have hN0 : N ≠ 0 := odd_ne_zero hN
  have : NeZero (p₁ ^ N.factorization p₁) := ⟨primePow_ne_zero_of_mem hp₁⟩
  have : NeZero (p₂ ^ N.factorization p₂) := ⟨primePow_ne_zero_of_mem hp₂⟩
  have hord₁ : orderOf u₁ = Nat.totient (p₁ ^ N.factorization p₁) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu₁, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  have hord₂ : orderOf u₂ = Nat.totient (p₂ ^ N.factorization p₂) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu₂, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  have htot₂_ne : Nat.totient (p₂ ^ N.factorization p₂) ≠ 0 :=
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (primePow_ne_zero_of_mem hp₂))).ne'
  have hp₁_one : u₁ ^ (d₁ * (2 ^ s * q)) = 1 := by
    have h1 := congrArg (fun g : (ZMod N)ˣ ↦ crtUnitsEquiv hN0 g ⟨p₁, hp₁⟩) hs
    simpa only [map_pow, map_one, Pi.pow_apply, Pi.one_apply, ha₁, ← pow_mul] using h1
  have h2pow₁ : 2 ^ totientTwoVal N p₁ ∣ 2 ^ s * (d₁ * q) :=
    (Nat.ordProj_dvd _ 2).trans <| by
      rw [← hord₁, show 2 ^ s * (d₁ * q) = d₁ * (2 ^ s * q) by ring]
      exact orderOf_dvd_of_pow_eq_one hp₁_one
  have hcop₁ : Nat.Coprime (2 ^ totientTwoVal N p₁) (d₁ * q) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by simpa [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr (hd₁.mul hq))).pow_left _
  have hc₁_le_s : totientTwoVal N p₁ ≤ s :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop₁.dvd_of_dvd_mul_right h2pow₁)
  have hs_pos : 0 < s := lt_of_lt_of_le (totientTwoVal_pos hN hp₁) hc₁_le_s
  refine ⟨hs_pos, ?_, hs_min (s - 1) (Nat.sub_lt hs_pos Nat.zero_lt_one), fun hxneg ↦ ?_⟩
  · rw [← pow_mul]
    have hpow : 2 ^ (s - 1) * 2 = 2 ^ s := by rw [← pow_succ, Nat.sub_add_cancel hs_pos]
    rw [show 2 ^ (s - 1) * q * 2 = 2 ^ (s - 1) * 2 * q by ring, hpow, hs]
  · have hproj_one : crtUnitsEquiv hN0 (a ^ (2 ^ (s - 1) * q)) ⟨p₂, hp₂⟩ = 1 := by
      rw [map_pow, Pi.pow_apply, ha₂, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord₂]
      have hp₂_one : u₂ ^ (d₂ * (2 ^ s * q)) = 1 := by
        have h2 := congrArg (fun g : (ZMod N)ˣ ↦ crtUnitsEquiv hN0 g ⟨p₂, hp₂⟩) hs
        simpa only [map_pow, map_one, Pi.pow_apply, Pi.one_apply, ha₂, ← pow_mul] using h2
      have hdvd₂ : Nat.totient (p₂ ^ N.factorization p₂) ∣ d₂ * (2 ^ s * q) := by
        rw [← hord₂]; exact orderOf_dvd_of_pow_eq_one hp₂_one
      rw [← Nat.ordProj_mul_ordCompl_eq_self (Nat.totient (p₂ ^ N.factorization p₂)) 2]
      refine ((Nat.coprime_ordCompl Nat.prime_two htot₂_ne).pow_left _).mul_dvd_of_dvd_of_dvd ?_ ?_
      · obtain ⟨k₂, hk₂⟩ := even_iff_two_dvd.mp hd₂
        have hpow : 2 * 2 ^ (s - 1) = 2 ^ s := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hs_pos]
        rw [show d₂ * (2 ^ (s - 1) * q) = 2 ^ s * (k₂ * q) by rw [hk₂, ← hpow]; ring]
        exact (Nat.pow_dvd_pow 2 (hc.trans hc₁_le_s)).trans (dvd_mul_right _ _)
      · have hodd_dvd : ordCompl[2] (Nat.totient (p₂ ^ N.factorization p₂)) ∣ 2 ^ s * (d₂ * q) :=
          (Nat.ordCompl_dvd _ 2).trans ((show d₂ * (2 ^ s * q) = 2 ^ s * (d₂ * q) by ring) ▸ hdvd₂)
        have hdvd_dq :=
          (((Nat.coprime_ordCompl Nat.prime_two htot₂_ne).symm).pow_right s).dvd_of_dvd_mul_left
            hodd_dvd
        rw [show d₂ * (2 ^ (s - 1) * q) = 2 ^ (s - 1) * (d₂ * q) by ring]
        exact dvd_mul_of_dvd_right hdvd_dq _
    have hproj_neg : crtUnitsEquiv hN0 (a ^ (2 ^ (s - 1) * q)) ⟨p₂, hp₂⟩ = -1 := by
      rw [hxneg, crtUnitsEquiv_neg_one]
    exact neg_one_ne_one_primePow hN hp₂ (hproj_neg.symm.trans hproj_one)

/-- Corollary of `nontrivial_sqrt_of_parity` stated on the underlying residue class in `ZMod N`. -/
theorem nontrivial_sqrt_zmod_of_parity {N : ℕ} (hN : Odd N) (a : (ZMod N)ˣ) {q s : ℕ}
    (hq : Odd q) (hs : a ^ (2 ^ s * q) = 1) (hs_min : ∀ s' < s, a ^ (2 ^ s' * q) ≠ 1)
    {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ N.primeFactors) (hp₂ : p₂ ∈ N.primeFactors)
    (hc : totientTwoVal N p₂ ≤ totientTwoVal N p₁)
    {u₁ : (ZMod (p₁ ^ N.factorization p₁))ˣ} (hu₁ : ∀ g, g ∈ Subgroup.zpowers u₁)
    {u₂ : (ZMod (p₂ ^ N.factorization p₂))ˣ} (hu₂ : ∀ g, g ∈ Subgroup.zpowers u₂)
    {d₁ d₂ : ℕ}
    (ha₁ : crtUnitsEquiv (odd_ne_zero hN) a ⟨p₁, hp₁⟩ = u₁ ^ d₁)
    (ha₂ : crtUnitsEquiv (odd_ne_zero hN) a ⟨p₂, hp₂⟩ = u₂ ^ d₂)
    (hd₁ : Odd d₁) (hd₂ : Even d₂) :
    0 < s ∧ let x : ZMod N := ((a ^ (2 ^ (s - 1) * q) : (ZMod N)ˣ) : ZMod N)
      x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1 := by
  obtain ⟨hs_pos, hx2, hx1, hxneg⟩ :=
    nontrivial_sqrt_of_parity hN a hq hs hs_min hp₁ hp₂ hc hu₁ hu₂ ha₁ ha₂ hd₁ hd₂
  refine ⟨hs_pos, ?_, fun h ↦ hx1 (Units.ext h), fun h ↦ hxneg (Units.ext h)⟩
  rw [← Units.val_pow_eq_pow_val, hx2, Units.val_one]

/-- A nontrivial square root of unity $x \in (\mathbb{Z}/N\mathbb{Z})^\ast$ (satisfying $x^2 = 1$,
$x \neq 1$, $x \neq -1$) yields a nontrivial divisor $\gcd(x.\mathrm{val} - 1, N)$ of $N$. -/
theorem nontrivial_gcd_of_nontrivial_sqrt {N : ℕ} (hN : 2 ≤ N) {x : (ZMod N)ˣ}
    (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) (hxneg : x ≠ -1) :
    let g := Nat.gcd ((x : ZMod N).val - 1) N; 1 < g ∧ g < N ∧ g ∣ N := by
  have : NeZero N := ⟨by omega⟩
  have hval_lt : (x : ZMod N).val < N := ZMod.val_lt (x : ZMod N)
  have hval_ne_zero : (x : ZMod N).val ≠ 0 := fun h0 ↦ by
    have hz : (x : ZMod N) = 0 := by rw [← ZMod.natCast_zmod_val (x : ZMod N), h0, Nat.cast_zero]
    have h10 : (1 : ZMod N) = 0 := by
      rw [← Units.val_one, ← hx2, Units.val_pow_eq_pow_val, hz]; norm_num
    have : N ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one
      ((ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h10))
    omega
  have hval_ne_one : (x : ZMod N).val ≠ 1 := fun h1 ↦ hx1 <| Units.ext <| by
    rw [← ZMod.natCast_zmod_val (x : ZMod N), h1, Nat.cast_one, Units.val_one]
  have hsub_pos : 0 < (x : ZMod N).val - 1 := by omega
  have hN_dvd_prod : N ∣ ((x : ZMod N).val - 1) * ((x : ZMod N).val + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : ((((x : ZMod N).val - 1) * ((x : ZMod N).val + 1) : ℕ) : ZMod N) =
        ((x : ZMod N) - 1) * ((x : ZMod N) + 1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ (x : ZMod N).val)]; rw [ZMod.natCast_zmod_val]
    rw [hcast, show ((x : ZMod N) - 1) * ((x : ZMod N) + 1) = (x : ZMod N) ^ 2 - 1 by ring,
      ← Units.val_pow_eq_pow_val, hx2, Units.val_one, sub_self]
  have hN_not_dvd_plus : ¬ N ∣ ((x : ZMod N).val + 1) := fun hdvd ↦ by
    have hplus : (x : ZMod N) + 1 = 0 := by
      simpa [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ N).mpr hdvd
    exact hxneg (Units.ext (by
      rw [Units.val_neg, Units.val_one]; exact eq_neg_of_add_eq_zero_left hplus))
  refine ⟨?_, lt_of_le_of_lt (Nat.le_of_dvd hsub_pos (Nat.gcd_dvd_left _ _)) (by omega),
    Nat.gcd_dvd_right _ _⟩
  by_contra hle
  have hgcd_pos : 0 < Nat.gcd ((x : ZMod N).val - 1) N := Nat.gcd_pos_of_pos_left N hsub_pos
  have hcop : Nat.Coprime N ((x : ZMod N).val - 1) := by rw [Nat.Coprime, Nat.gcd_comm]; omega
  exact hN_not_dvd_plus (hcop.dvd_of_dvd_mul_left hN_dvd_prod)

/-! ### Dyadic repetitions and exact parity-event probability -/

/-- The dyadic orbit set $S(a) = \{a^{2^t}, a^{-2^t} \mid 0 \le t \le M\}$ in
$(\mathbb{Z}/N\mathbb{Z})^\ast$, where $M = \mathrm{dyadicBound}(N)$. -/
def dyadicOrbit {N : ℕ} (a : (ZMod N)ˣ) : Finset (ZMod N)ˣ :=
  (Finset.range (dyadicBound N + 1)).image (fun t ↦ a ^ (2 ^ t)) ∪
    (Finset.range (dyadicBound N + 1)).image (fun t ↦ (a ^ (2 ^ t))⁻¹)

/-- Unfolding lemma for `dyadicOrbit`. -/
lemma dyadicOrbit_def {N : ℕ} (a : (ZMod N)ˣ) :
    dyadicOrbit a =
      (Finset.range (dyadicBound N + 1)).image (fun t ↦ a ^ (2 ^ t)) ∪
        (Finset.range (dyadicBound N + 1)).image (fun t ↦ (a ^ (2 ^ t))⁻¹) := by
  unfold dyadicOrbit; rfl

/-- Membership characterization for `dyadicOrbit`. -/
@[simp] lemma mem_dyadicOrbit_iff {N : ℕ} {a y : (ZMod N)ˣ} :
    y ∈ dyadicOrbit a ↔ ∃ t ≤ dyadicBound N, y = a ^ (2 ^ t) ∨ y = (a ^ (2 ^ t))⁻¹ := by
  simp only [dyadicOrbit_def, Finset.mem_union, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨t, ht, hy⟩ ↦ ⟨t, ht, Or.inl hy.symm⟩)
      (fun ⟨t, ht, hy⟩ ↦ ⟨t, ht, Or.inr hy.symm⟩),
    fun ⟨t, ht, hy⟩ ↦ hy.elim (fun h ↦ Or.inl ⟨t, ht, h.symm⟩) (fun h ↦ Or.inr ⟨t, ht, h.symm⟩)⟩

private theorem exists_min_two_pow_mul_eq_one {G : Type*} [Group G] (a : G) (q : ℕ) :
    ∀ s₀ : ℕ, a ^ (2 ^ s₀ * q) = 1 →
      ∃ s ≤ s₀, a ^ (2 ^ s * q) = 1 ∧ ∀ s' < s, a ^ (2 ^ s' * q) ≠ 1
  | 0, h0 => ⟨0, le_rfl, h0, fun s' hs' ↦ (Nat.not_lt_zero s' hs').elim⟩
  | k + 1, hsucc => by
    by_cases hk : a ^ (2 ^ k * q) = 1
    · obtain ⟨s, hs_le, hs_eq, hs_min⟩ := exists_min_two_pow_mul_eq_one a q k hk
      exact ⟨s, hs_le.trans (Nat.le_succ k), hs_eq, hs_min⟩
    · refine ⟨k + 1, le_rfl, hsucc, fun s' hs' hs'_eq ↦ hk ?_⟩
      have hsplit : 2 ^ k * q = 2 ^ s' * q * 2 ^ (k - s') := by
        have hle : s' ≤ k := Nat.lt_succ_iff.mp hs'
        calc 2 ^ k * q = 2 ^ (s' + (k - s')) * q := by rw [Nat.add_sub_cancel' hle]
          _ = 2 ^ s' * q * 2 ^ (k - s') := by rw [pow_add]; ring
      rw [hsplit, pow_mul, hs'_eq, one_pow]

/-- If there is a repetition among the dyadic powers $a^{\pm 2^t}$ for $0 \le t' < t \le M$, then
there exists an odd positive integer $q$ and a minimal $s \le t' \le M$ such that
$a^{2^s q} = 1$. -/
theorem exists_odd_mul_pow_two_of_repetition {N : ℕ} (a : (ZMod N)ˣ) {t' t : ℕ}
    (hlt : t' < t) (ht : t ≤ dyadicBound N)
    (hrep : a ^ (2 ^ t) = a ^ (2 ^ t') ∨ a ^ (2 ^ t) = (a ^ (2 ^ t'))⁻¹) :
    ∃ q s : ℕ, Odd q ∧ s ≤ t' ∧ s ≤ dyadicBound N ∧
      a ^ (2 ^ s * q) = 1 ∧ ∀ s' < s, a ^ (2 ^ s' * q) ≠ 1 := by
  rcases even_iff_two_dvd.mp (even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.sub_pos_of_lt hlt).ne'))
    with ⟨k, hk⟩
  rcases hrep with hsame | hinv
  · let q := 2 ^ (t - t') - 1
    have hpos : 0 < 2 ^ (t - t') := pow_pos (by decide : 0 < 2) _
    have hq_odd : Odd q := ⟨k - 1, by change 2 ^ (t - t') - 1 = 2 * (k - 1) + 1; omega⟩
    have hpow_one : a ^ (2 ^ t' * q) = 1 := by
      have hexp : 2 ^ t' * q + 2 ^ t' = 2 ^ t := by
        calc 2 ^ t' * (2 ^ (t - t') - 1) + 2 ^ t'
            = 2 ^ t' * (2 ^ (t - t') - 1 + 1) := by ring
          _ = 2 ^ t' * 2 ^ (t - t') := by rw [Nat.sub_add_cancel (by omega)]
          _ = 2 ^ t := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      exact mul_right_cancel (by rw [← pow_add, hexp, one_mul, hsame])
    obtain ⟨s, hs_le, hs_eq, hs_min⟩ := exists_min_two_pow_mul_eq_one a q t' hpow_one
    exact ⟨q, s, hq_odd, hs_le, hs_le.trans (hlt.le.trans ht), hs_eq, hs_min⟩
  · let q := 2 ^ (t - t') + 1
    have hq_odd : Odd q := ⟨k, by change 2 ^ (t - t') + 1 = 2 * k + 1; omega⟩
    have hpow_one : a ^ (2 ^ t' * q) = 1 := by
      have hexp : 2 ^ t' * q = 2 ^ t + 2 ^ t' := by
        calc 2 ^ t' * (2 ^ (t - t') + 1) = 2 ^ t' * 2 ^ (t - t') + 2 ^ t' := by ring
          _ = 2 ^ t + 2 ^ t' := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hexp, pow_add, hinv, inv_mul_cancel]
    obtain ⟨s, hs_le, hs_eq, hs_min⟩ := exists_min_two_pow_mul_eq_one a q t' hpow_one
    exact ⟨q, s, hq_odd, hs_le, hs_le.trans (hlt.le.trans ht), hs_eq, hs_min⟩

/-- Canonical enumeration of $N.\mathrm{primeFactors}$ in non-increasing order of
`totientTwoVal N p`. -/
noncomputable def decreasingPrimeOrder (N : ℕ) : Fin N.primeFactors.card ≃ N.primeFactors :=
  let e₀ : Fin N.primeFactors.card ≃ N.primeFactors := (N.primeFactors.equivFin).symm
  (Tuple.sortDesc (fun i : Fin N.primeFactors.card ↦ totientTwoVal N (e₀ i).1)).trans e₀

/-- Unfolding lemma for `decreasingPrimeOrder`. -/
lemma decreasingPrimeOrder_def (N : ℕ) :
    decreasingPrimeOrder N =
      (Tuple.sortDesc (fun i : Fin N.primeFactors.card ↦
        totientTwoVal N ((N.primeFactors.equivFin).symm i).1)).trans
          (N.primeFactors.equivFin).symm := by
  unfold decreasingPrimeOrder; rfl

/-- The ordering `decreasingPrimeOrder N` arranges $c_{p_i}$ in non-increasing order. -/
theorem antitone_totientTwoVal_decreasingPrimeOrder (N : ℕ) :
    Antitone (fun i : Fin N.primeFactors.card ↦ totientTwoVal N (decreasingPrimeOrder N i).1) :=
  Tuple.antitone_sortDesc
    (fun i : Fin N.primeFactors.card ↦ totientTwoVal N ((N.primeFactors.equivFin).symm i).1)

/-- The generator-independent parity vector of $a \in (\mathbb{Z}/N\mathbb{Z})^\ast$: coordinate
$i$ is `true` iff the CRT projection of $a$ at the $i$-th prime factor (in decreasing $c_p$ order)
is a non-square (equivalently, an odd power of any generator). -/
noncomputable def parityVec {N : ℕ} (hN : N ≠ 0) (a : (ZMod N)ˣ) :
    Fin N.primeFactors.card → Bool :=
  fun i ↦ @decide (¬ IsSquare (crtUnitsEquiv hN a (decreasingPrimeOrder N i))) (Classical.dec _)

/-- Unfolding lemma for `parityVec`. -/
lemma parityVec_def {N : ℕ} (hN : N ≠ 0) (a : (ZMod N)ˣ) (i : Fin N.primeFactors.card) :
    parityVec hN a i =
      @decide (¬ IsSquare (crtUnitsEquiv hN a (decreasingPrimeOrder N i))) (Classical.dec _) := by
  unfold parityVec; rfl

/-- Characterization of `parityVec hN a i = true`. -/
@[simp] lemma parityVec_eq_true_iff {N : ℕ} (hN : N ≠ 0) (a : (ZMod N)ˣ)
    (i : Fin N.primeFactors.card) :
    parityVec hN a i = true ↔ ¬ IsSquare (crtUnitsEquiv hN a (decreasingPrimeOrder N i)) := by
  simp [parityVec_def]

/-- Characterization of `parityVec hN a i = false`. -/
@[simp] lemma parityVec_eq_false_iff {N : ℕ} (hN : N ≠ 0) (a : (ZMod N)ˣ)
    (i : Fin N.primeFactors.card) :
    parityVec hN a i = false ↔ IsSquare (crtUnitsEquiv hN a (decreasingPrimeOrder N i)) := by
  simp [parityVec_def]

/-- The good-parity predicate on boolean vectors $v : \mathrm{Fin}\, m \to \mathrm{Bool}$:
there exist indices $i < j$ with $v(i) = \mathrm{true}$ and $v(j) = \mathrm{false}$. -/
def IsGoodParity {m : ℕ} (v : Fin m → Bool) : Prop :=
  ∃ i j : Fin m, i < j ∧ v i = true ∧ v j = false

/-- Unfolding lemma for `IsGoodParity`. -/
lemma isGoodParity_iff {m : ℕ} (v : Fin m → Bool) :
    IsGoodParity v ↔ ∃ i j : Fin m, i < j ∧ v i = true ∧ v j = false := by
  unfold IsGoodParity; rfl

/-- Decidability of `IsGoodParity` on finite boolean vectors. -/
instance instDecidablePredIsGoodParity {m : ℕ} : DecidablePred (@IsGoodParity m) :=
  fun v ↦ decidable_of_iff (∃ i j : Fin m, i < j ∧ v i = true ∧ v j = false)
    (isGoodParity_iff v).symm

private lemma not_isGoodParity_iff_exists_threshold {m : ℕ} (v : Fin m → Bool) :
    ¬ IsGoodParity v ↔ ∃ t : Fin (m + 1), v = fun i ↦ decide (t.1 ≤ i.1) := by
  refine ⟨fun hnot ↦ ?_, fun ⟨t, ht⟩ ⟨i, j, hij, hi, hj⟩ ↦ ?_⟩
  · by_cases htrue : ∃ i : Fin m, v i = true
    · classical
      let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ v i = true)
      have hS : S.Nonempty :=
        let ⟨i, hi⟩ := htrue; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ := S.min' hS
      have hi₀_true : v i₀ = true := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      refine ⟨⟨i₀.1, Nat.lt_succ_of_lt i₀.2⟩, funext fun i ↦ ?_⟩
      by_cases hle : i₀.1 ≤ i.1
      · simp only [hle, decide_true]
        rcases lt_or_eq_of_le hle with hlt | heq
        · cases hv : v i <;> [exact (hnot ⟨i₀, i, hlt, hi₀_true, hv⟩).elim; rfl]
        · rw [Fin.ext heq.symm, hi₀_true]
      · simp only [hle, decide_false]
        cases hv : v i
        · rfl
        · exact (hle (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩))).elim
    · refine ⟨⟨m, Nat.lt_succ_self m⟩, funext fun i ↦ ?_⟩
      simp only [Nat.not_le.mpr i.2, decide_false]
      cases hv : v i <;> [rfl; exact (htrue ⟨i, hv⟩).elim]
  · subst ht
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hi hj
    exact hj (le_trans hi hij.le)

private lemma threshold_vec_injective (m : ℕ) :
    Function.Injective (fun t : Fin (m + 1) ↦ fun i : Fin m ↦ decide (t.1 ≤ i.1)) := by
  have hstep : ∀ {a b : Fin (m + 1)}, a.1 < b.1 →
      (fun i : Fin m ↦ decide (a.1 ≤ i.1)) ≠ (fun i : Fin m ↦ decide (b.1 ≤ i.1)) := fun hlt h ↦ by
    have hval := congrFun h ⟨_, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ ‹Fin (m + 1)›.2)⟩
    dsimp only at hval
    rw [decide_eq_true le_rfl, decide_eq_false (Nat.not_le.mpr hlt)] at hval
    exact Bool.noConfusion hval
  intro t₁ t₂ h; by_contra hne
  exact (lt_or_gt_of_ne (fun heq ↦ hne (Fin.ext heq))).elim
    (fun hlt ↦ hstep (b := t₂) hlt h) (fun hlt ↦ hstep (b := t₁) hlt h.symm)

/-- The number of boolean vectors in $\mathrm{Fin}\, m \to \mathrm{Bool}$ failing `IsGoodParity`
is exactly $m + 1$. -/
theorem card_not_isGoodParity (m : ℕ) :
    (Finset.univ.filter (fun v : Fin m → Bool ↦ ¬ IsGoodParity v)).card = m + 1 := by
  have hset : Finset.univ.filter (fun v : Fin m → Bool ↦ ¬ IsGoodParity v) =
      Finset.univ.image (fun t : Fin (m + 1) ↦ fun i : Fin m ↦ decide (t.1 ≤ i.1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      not_isGoodParity_iff_exists_threshold]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩⟩
  rw [hset, Finset.card_image_of_injective _ (threshold_vec_injective m), Finset.card_fin]

/-- The number of boolean vectors in $\mathrm{Fin}\, m \to \mathrm{Bool}$ satisfying `IsGoodParity`
is $2^m - (m + 1)$. -/
theorem card_isGoodParity (m : ℕ) :
    (Finset.univ.filter (fun v : Fin m → Bool ↦ IsGoodParity v)).card = 2 ^ m - (m + 1) := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → Bool))) (p := IsGoodParity)
  rw [card_not_isGoodParity m, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hsum
  exact eq_tsub_of_add_eq hsum

private lemma card_parity_cyclic {G : Type*} [CommGroup G] [Fintype G]
    (hcyc : IsCyclic G) (heven : Even (Fintype.card G)) (b : Bool) :
    (Finset.univ.filter (fun g : G ↦ @decide (¬ IsSquare g) (Classical.dec _) = b)).card =
      Fintype.card G / 2 := by
  obtain ⟨u, hu⟩ := hcyc.exists_generator
  have heven_nat : Even (Nat.card G) := by rwa [Nat.card_eq_fintype_card]
  have hord : orderOf u = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card]
  let f : Fin (Fintype.card G) → G := fun k ↦ u ^ k.1
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext <| by
    have hmod : i.1 ≡ j.1 [MOD orderOf u] := pow_eq_pow_iff_modEq.mp hij
    rwa [hord, Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
  let e : Fin (Fintype.card G) ≃ G :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, Fintype.card_fin (Fintype.card G)⟩)
  have hcount :
      (Finset.univ.filter (fun g : G ↦ @decide (¬ IsSquare g) (Classical.dec _) = b)).card =
        (Finset.univ.filter (fun k : Fin (Fintype.card G) ↦ decide (Odd k.1) = b)).card := by
    refine Finset.card_bij (fun g _ ↦ e.symm g) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have heq : g = u ^ (e.symm g).1 := (e.apply_symm_apply g).symm
      rw [heq] at hg; rw [← hg]
      exact (@decide_eq_decide (Odd (e.symm g).1) (¬ IsSquare (u ^ (e.symm g).1)) _
        (Classical.dec _)).mpr (odd_iff_not_isSquare_pow hu heven_nat (e.symm g).1)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨e k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply k⟩
      rw [← hk]
      exact ((@decide_eq_decide (Odd k.1) (¬ IsSquare (u ^ k.1)) _
        (Classical.dec _)).mpr (odd_iff_not_isSquare_pow hu heven_nat k.1)).symm
  rw [hcount]
  obtain ⟨h, hh⟩ := even_iff_two_dvd.mp heven
  rw [show Fintype.card G / 2 = h by omega]
  cases b <;> [let g : Fin h → Fin (Fintype.card G) := fun j ↦ ⟨2 * j.1, by omega⟩;
    let g : Fin h → Fin (Fintype.card G) := fun j ↦ ⟨2 * j.1 + 1, by omega⟩]
  · have hg_inj : Function.Injective g := fun _ _ hj ↦
      Fin.ext (by have := congrArg Fin.val hj; dsimp [g] at this; omega)
    rw [show Finset.univ.filter (fun k : Fin (Fintype.card G) ↦ decide (Odd k.1) = false) =
        Finset.univ.image g by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
        Nat.not_odd_iff_even, Finset.mem_image]
      exact ⟨fun hk ↦ let ⟨j, hj⟩ := even_iff_two_dvd.mp hk
          ⟨⟨j, by omega⟩, Fin.ext (by dsimp [g]; omega)⟩,
        fun ⟨j, hj⟩ ↦ hj ▸ even_iff_two_dvd.mpr ⟨j.1, rfl⟩⟩,
      Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  · have hg_inj : Function.Injective g := fun _ _ hj ↦
      Fin.ext (by have := congrArg Fin.val hj; dsimp [g] at this; omega)
    rw [show Finset.univ.filter (fun k : Fin (Fintype.card G) ↦ decide (Odd k.1) = true) =
        Finset.univ.image g by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_image]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j, by omega⟩, Fin.ext (by dsimp [g]; omega)⟩,
        fun ⟨j, hj⟩ ↦ hj ▸ ⟨j.1, rfl⟩⟩,
      Finset.card_image_of_injective _ hg_inj, Finset.card_fin]

/-- Each fiber of `parityVec` over a boolean vector $v : \mathrm{Fin}\, m \to \mathrm{Bool}$ has
exact cardinality $\varphi(N) / 2^m$ (written multiplicatively as
$2^m \cdot |\mathrm{fiber}(v)| = |(\mathbb{Z}/N\mathbb{Z})^\ast|$). -/
theorem card_fiber_parityVec {N : ℕ} [NeZero N] (hN : Odd N)
    (v : Fin N.primeFactors.card → Bool) :
    2 ^ N.primeFactors.card *
        (Finset.univ.filter (fun a : (ZMod N)ˣ ↦ parityVec (odd_ne_zero hN) a = v)).card =
      Fintype.card (ZMod N)ˣ := by
  have hN0 : N ≠ 0 := odd_ne_zero hN
  have : ∀ i : Fin N.primeFactors.card,
      NeZero ((decreasingPrimeOrder N i).1 ^ N.factorization (decreasingPrimeOrder N i).1) :=
    fun i ↦ ⟨primePow_ne_zero_of_mem (decreasingPrimeOrder N i).2⟩
  let G : Fin N.primeFactors.card → Type :=
    fun i ↦ (ZMod ((decreasingPrimeOrder N i).1 ^ N.factorization (decreasingPrimeOrder N i).1))ˣ
  let e : (ZMod N)ˣ ≃ ∀ i, G i :=
    (crtUnitsEquiv hN0).toEquiv.trans
      (Equiv.piCongrLeft (fun p : N.primeFactors ↦ (ZMod (p.1 ^ N.factorization p.1))ˣ)
        (decreasingPrimeOrder N)).symm
  let F : ∀ i, Finset (G i) :=
    fun i ↦ Finset.univ.filter (fun g : G i ↦ @decide (¬ IsSquare g) (Classical.dec _) = v i)
  have hfiber_card :
      (Finset.univ.filter (fun a : (ZMod N)ˣ ↦ parityVec hN0 a = v)).card =
        (Fintype.piFinset F).card := by
    refine Finset.card_bij (fun a _ ↦ e a) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro a ha
      rw [Fintype.mem_piFinset]
      exact fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.mp ha).2 i⟩
    · intro y hy
      rw [Fintype.mem_piFinset] at hy
      refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩,
        e.apply_symm_apply y⟩
      rw [parityVec_def]
      have hcoord : crtUnitsEquiv hN0 (e.symm y) (decreasingPrimeOrder N i) = y i := by
        change e (e.symm y) i = y i; rw [e.apply_symm_apply]
      rw [hcoord]; exact (Finset.mem_filter.mp (hy i)).2
  rw [hfiber_card, Fintype.card_piFinset, Fintype.card_congr e, Fintype.card_pi,
    show 2 ^ N.primeFactors.card = ∏ _i : Fin N.primeFactors.card, 2 by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hp := (decreasingPrimeOrder N i).2
  have heven : Even (Fintype.card (G i)) := by
    rw [ZMod.card_units_eq_totient]; exact even_totient_primePow_of_odd hN hp
  rw [card_parity_cyclic (isCyclic_units_primePow_of_odd hN hp) heven (v i)]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)

/-- Exact count of units $a \in (\mathbb{Z}/N\mathbb{Z})^\ast$ whose parity vector satisfies
`IsGoodParity`:
$2^m \cdot |\{a \in (\mathbb{Z}/N\mathbb{Z})^\ast : \mathrm{IsGoodParity}(\mathrm{parityVec}(a))\}|
= (2^m - (m + 1)) \cdot |(\mathbb{Z}/N\mathbb{Z})^\ast|$. -/
theorem card_isGoodParity_units {N : ℕ} [NeZero N] (hN : Odd N) :
    2 ^ N.primeFactors.card *
        (Finset.univ.filter (fun a : (ZMod N)ˣ ↦
          IsGoodParity (parityVec (odd_ne_zero hN) a))).card =
      (2 ^ N.primeFactors.card - (N.primeFactors.card + 1)) * Fintype.card (ZMod N)ˣ := by
  have hN0 : N ≠ 0 := odd_ne_zero hN
  let goodVecs : Finset (Fin N.primeFactors.card → Bool) := Finset.univ.filter IsGoodParity
  have hsum :
      (Finset.univ.filter (fun a : (ZMod N)ˣ ↦ IsGoodParity (parityVec hN0 a))).card =
        ∑ v ∈ goodVecs, (Finset.univ.filter (fun a : (ZMod N)ˣ ↦ parityVec hN0 a = v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := parityVec hN0) (t := goodVecs)]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hv).2, h⟩⟩
    · exact fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  rw [hsum, Finset.mul_sum, Finset.sum_congr rfl fun v _ ↦ card_fiber_parityVec hN v,
    Finset.sum_const, smul_eq_mul, card_isGoodParity]

/-- For an odd integer $N$, the exact uniform probability over $a \in (\mathbb{Z}/N\mathbb{Z})^\ast$
that `parityVec a` satisfies `IsGoodParity` is $p(m) = 1 - (m + 1) / 2^m$. -/
theorem prob_isGoodParity_units {N : ℕ} [NeZero N] (hN : Odd N) :
    ((Finset.univ.filter (fun a : (ZMod N)ˣ ↦
        IsGoodParity (parityVec (odd_ne_zero hN) a))).card : ℝ) /
      (Fintype.card (ZMod N)ˣ : ℝ) = successProb N.primeFactors.card := by
  have hN0 : N ≠ 0 := odd_ne_zero hN
  have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod N)ˣ : ℝ) := by
    rw [ZMod.card_units_eq_totient]; exact Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ N.primeFactors.card := by positivity
  have hle : N.primeFactors.card + 1 ≤ 2 ^ N.primeFactors.card := by
    generalize N.primeFactors.card = m
    induction m with
    | zero => decide
    | succ k ih =>
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ, mul_two]; omega
  have hreal : ((2 : ℝ) ^ N.primeFactors.card) *
      ((Finset.univ.filter (fun a : (ZMod N)ˣ ↦ IsGoodParity (parityVec hN0 a))).card : ℝ) =
      ((2 : ℝ) ^ N.primeFactors.card - (N.primeFactors.card + 1 : ℝ)) *
        (Fintype.card (ZMod N)ˣ : ℝ) := by
    have hcast : ((2 ^ N.primeFactors.card - (N.primeFactors.card + 1) : ℕ) : ℝ) =
        (2 : ℝ) ^ N.primeFactors.card - (N.primeFactors.card + 1 : ℝ) := by
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    simpa [Nat.cast_mul, Nat.cast_pow, hcast] using
      congrArg (fun n : ℕ ↦ (n : ℝ)) (card_isGoodParity_units hN)
  rw [successProb_def, div_eq_iff hcard_pos.ne',
    show (1 - (N.primeFactors.card + 1 : ℝ) / (2 : ℝ) ^ N.primeFactors.card) *
      (Fintype.card (ZMod N)ˣ : ℝ) =
      (((2 : ℝ) ^ N.primeFactors.card - (N.primeFactors.card + 1 : ℝ)) *
        (Fintype.card (ZMod N)ˣ : ℝ)) / (2 : ℝ) ^ N.primeFactors.card by field_simp [h2m_pos.ne'],
    ← hreal, mul_div_cancel_left₀ _ h2m_pos.ne']

/-- Whenever $a \in (\mathbb{Z}/N\mathbb{Z})^\ast$ satisfies `IsGoodParity (parityVec hN0 a)` and
$s$ is the least natural number with $a^{2^s q} = 1$ for an odd integer $q$, we have $s > 0$ and
$x = a^{2^{s-1} q}$ satisfies $x^2 = 1$, $x \neq 1$, and $x \neq -1$. -/
theorem nontrivial_sqrt_of_isGoodParity {N : ℕ} (hN : Odd N) {a : (ZMod N)ˣ}
    (hgood : IsGoodParity (parityVec (odd_ne_zero hN) a))
    {q s : ℕ} (hq : Odd q) (hs : a ^ (2 ^ s * q) = 1) (hs_min : ∀ s' < s, a ^ (2 ^ s' * q) ≠ 1) :
    0 < s ∧ let x := a ^ (2 ^ (s - 1) * q); x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1 := by
  have hN0 : N ≠ 0 := odd_ne_zero hN
  rcases hgood with ⟨i, j, hij, hi, hj⟩
  let p₁ := decreasingPrimeOrder N i; let p₂ := decreasingPrimeOrder N j
  have : NeZero (p₁.1 ^ N.factorization p₁.1) := ⟨primePow_ne_zero_of_mem p₁.2⟩
  have : NeZero (p₂.1 ^ N.factorization p₂.1) := ⟨primePow_ne_zero_of_mem p₂.2⟩
  obtain ⟨u₁, hu₁⟩ := (isCyclic_units_primePow_of_odd hN p₁.2).exists_generator
  obtain ⟨u₂, hu₂⟩ := (isCyclic_units_primePow_of_odd hN p₂.2).exists_generator
  obtain ⟨d₁, hd₁_eq⟩ : crtUnitsEquiv hN0 a p₁ ∈ Submonoid.powers u₁ :=
    mem_powers_iff_mem_zpowers.mpr (hu₁ _)
  obtain ⟨d₂, hd₂_eq⟩ : crtUnitsEquiv hN0 a p₂ ∈ Submonoid.powers u₂ :=
    mem_powers_iff_mem_zpowers.mpr (hu₂ _)
  dsimp only at hd₁_eq hd₂_eq
  have heven₁ : Even (Nat.card (ZMod (p₁.1 ^ N.factorization p₁.1))ˣ) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact even_totient_primePow_of_odd hN p₁.2
  have heven₂ : Even (Nat.card (ZMod (p₂.1 ^ N.factorization p₂.1))ˣ) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact even_totient_primePow_of_odd hN p₂.2
  exact nontrivial_sqrt_of_parity hN a hq hs hs_min p₁.2 p₂.2
    (antitone_totientTwoVal_decreasingPrimeOrder N hij.le) hu₁ hu₂ hd₁_eq.symm hd₂_eq.symm
    ((odd_iff_not_isSquare_pow hu₁ heven₁ d₁).mpr
      (hd₁_eq.symm ▸ (parityVec_eq_true_iff hN0 a i).mp hi))
    ((even_iff_isSquare_pow hu₂ heven₂ d₂).mpr
      (hd₂_eq.symm ▸ (parityVec_eq_false_iff hN0 a j).mp hj))

end Papers.arxiv_2601_02518
