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

public import Papers.arxiv_2606_18859.Defs
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Primary
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.CubicReciprocity
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Cubic Character of $7$ and Deterministic Witness $w_3 = 7$

This module formalizes the cubic reciprocity analysis in $\mathbb{Z}[\omega]$
($\omega = e^{2\pi i / 3}$) resolving when $7$ is a cubic residue modulo a centred hexagonal
prime $p = 3m(m + 1) + 1$ and characterizing when $w_3 = 7$ is a valid Pocklington witness for
$q = 3$ on the $3$-smooth subfamily $p(a, b) = 3m(a, b)(m(a, b) + 1) + 1$.

## Main declarations

- `Papers.«arxiv-2606.18859».eisensteinOmega`: the primitive cube root of unity $\omega$ in
  $\mathcal{O}(\mathbb{Q}(\zeta_3))$.
- `Papers.«arxiv-2606.18859».eisensteinPi`, `Papers.«arxiv-2606.18859».eisensteinPiConj`:
  the Eisenstein factor $\pi = (1 + m) - m\omega$ of norm $H(m)$ and its conjugate.
- `Papers.«arxiv-2606.18859».hexagonalNumber_eq_eisensteinPi_mul_conj`,
  `Papers.«arxiv-2606.18859».norm_eisensteinPi`, `Papers.«arxiv-2606.18859».prime_eisensteinPi`,
  `Papers.«arxiv-2606.18859».isCube_seven_zmod_hexagonal_iff_symbol_eq_one`: factorization of
  $H(m)$ in $\mathbb{Z}[\omega]$ and reduction of cubic residuosity of $7$ modulo $p$ to
  $(7 / \pi)_3 = 1$.
- `Papers.«arxiv-2606.18859».lambdaPrimary`, `Papers.«arxiv-2606.18859».lambdaConjPrimary`,
  `Papers.«arxiv-2606.18859».primaryAssociatePi`: primary associates of the factors of $7$ and
  of $\pi$ in $\mathbb{Z}[\omega]$.
- `Papers.«arxiv-2606.18859».isCube_seven_zmod_hexagonal_iff_of_mod_three_eq_two`: characterization
  of cubic residuosity of $7$ modulo $p = 3m^2 + 3m + 1$ when $m \equiv 2 \pmod{3}$.
- `Papers.«arxiv-2606.18859».isCube_seven_zmod_hexagonal_iff`: full characterization of cubic
  residuosity of $7$ modulo $p = 3m^2 + 3m + 1$ via $m \bmod 21$.
- `Papers.«arxiv-2606.18859».isPocklingtonWitness_subfamilyP_three_seven_iff_mod_seven`,
  `Papers.«arxiv-2606.18859».isPocklingtonWitness_subfamilyP_three_seven_iff`: exact
  characterization of when $w_3 = 7$ is a valid Pocklington witness for $p(a, b)$.

## Source correspondence

- `paper_IV.tex` (`\label{lem:pi}`):
  `hexagonalNumber_eq_eisensteinPi_mul_conj`, `norm_eisensteinPi`, `prime_eisensteinPi`,
  `isCube_seven_zmod_hexagonal_iff_symbol_eq_one`.
- `paper_IV.tex` (`\label{prop:cubic}`, `\label{tab:cubic}`):
  `isCube_seven_zmod_hexagonal_iff_of_mod_three_eq_two`.
- `paper_IV.tex` (`\label{thm:w3}`):
  `isPocklingtonWitness_subfamilyP_three_seven_iff_mod_seven`,
  `isPocklingtonWitness_subfamilyP_three_seven_iff`.
- `paper_IV.tex` (`\label{prop:cubicgen}`, `\label{tab:cubicgen}`):
  `isCube_seven_zmod_hexagonal_iff`, `admissibleClassesMod21_card`.
-/

public section

namespace Papers.arxiv_2606_18859

open NumberField

local instance instIsCyclotomicExtensionCyclotomicFieldThree :
    IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

/-! ### 1. Explicit Eisenstein Prime Factorisation -/

/-- The canonical primitive cube root of unity $\omega$ in the ring of Eisenstein integers
$\mathcal{O}(\mathbb{Q}(\zeta_3))$. -/
@[expose] noncomputable def eisensteinOmega : 𝓞 (CyclotomicField 3 ℚ) :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger

/-- Definitional unfolding of `eisensteinOmega`. -/
theorem eisensteinOmega_def :
    eisensteinOmega =
      (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger := rfl

private theorem eisensteinOmega_isPrimitiveRoot :
    IsPrimitiveRoot eisensteinOmega 3 :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger_isPrimitiveRoot

local instance instHasEnoughRootsOfUnityCyclotomicFieldThree :
    HasEnoughRootsOfUnity (𝓞 (CyclotomicField 3 ℚ)) 3 :=
  ⟨⟨eisensteinOmega, eisensteinOmega_isPrimitiveRoot⟩, inferInstance⟩

private theorem eisensteinOmega_pow_three :
    eisensteinOmega ^ 3 = 1 :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger_cube_eq_one

private theorem eisensteinOmega_sq :
    eisensteinOmega ^ 2 = -eisensteinOmega - 1 :=
  IsCyclotomicExtension.Rat.Three.eta_sq
    (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ))

/-- The explicit Eisenstein integer $\pi = (1 + m) - m\omega \in \mathbb{Z}[\omega]$ of norm
$H(m) = 3m(m + 1) + 1$. -/
@[expose] noncomputable def eisensteinPi (m : ℕ) : 𝓞 (CyclotomicField 3 ℚ) :=
  ((1 + (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) - (m : ℤ) * eisensteinOmega

/-- Definitional unfolding of `eisensteinPi`. -/
theorem eisensteinPi_def (m : ℕ) :
    eisensteinPi m =
      ((1 + (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) - (m : ℤ) * eisensteinOmega := rfl

/-- The conjugate Eisenstein factor $\overline{\pi} = (1 + m) - m\omega^2 \in \mathbb{Z}[\omega]$.
-/
@[expose] noncomputable def eisensteinPiConj (m : ℕ) : 𝓞 (CyclotomicField 3 ℚ) :=
  ((1 + (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) - (m : ℤ) * eisensteinOmega ^ 2

/-- Definitional unfolding of `eisensteinPiConj`. -/
theorem eisensteinPiConj_def (m : ℕ) :
    eisensteinPiConj m =
      ((1 + (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) -
        (m : ℤ) * eisensteinOmega ^ 2 := rfl

/-- Factorization $H(m) = \pi \overline{\pi}$ in $\mathbb{Z}[\omega]$. -/
theorem hexagonalNumber_eq_eisensteinPi_mul_conj (m : ℕ) :
    (hexagonalNumber m : 𝓞 (CyclotomicField 3 ℚ)) = eisensteinPi m * eisensteinPiConj m := by
  have hhex : (hexagonalNumber m : 𝓞 (CyclotomicField 3 ℚ)) =
      3 * (m : 𝓞 (CyclotomicField 3 ℚ)) ^ 2 + 3 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 1 := by
    exact_mod_cast hexagonalNumber_eq_sq m
  have h2 := eisensteinOmega_sq
  have h3 := eisensteinOmega_pow_three
  rw [hhex, eisensteinPi_def, eisensteinPiConj_def]
  push_cast
  linear_combination ((m : 𝓞 (CyclotomicField 3 ℚ)) * (1 + (m : 𝓞 (CyclotomicField 3 ℚ)))) * h2 -
    ((m : 𝓞 (CyclotomicField 3 ℚ)) ^ 2) * h3

/-- Field norm $N(\pi) = H(m)$ for $\pi = (1 + m) - m\omega$. -/
theorem norm_eisensteinPi (m : ℕ) :
    Algebra.norm ℤ (eisensteinPi m) = (hexagonalNumber m : ℤ) := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hpi : eisensteinPi m =
      ((1 + (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (-(m : ℤ) : ℤ) * hζ.toInteger := by
    rw [eisensteinPi_def, eisensteinOmega_def]
    push_cast
    ring
  rw [hpi, hζ.norm_intCast_add_intCast_mul_toInteger_of_three, hexagonalNumber_eq_sq]
  push_cast
  ring

private theorem isUnit_of_norm_natAbs_eq_one {z : 𝓞 (CyclotomicField 3 ℚ)}
    (hz : (Algebra.norm ℤ z).natAbs = 1) : IsUnit z := by
  have hdvd : z ∣ ((Algebra.norm ℤ z).natAbs : 𝓞 (CyclotomicField 3 ℚ)) :=
    NumberField.RingOfIntegers.dvd_natAbs_norm z
  rw [hz, Nat.cast_one] at hdvd
  exact isUnit_of_dvd_one hdvd

private theorem nat_mul_eq_prime_cases {a b p : ℕ} (hp : p.Prime) (h : a * b = p) :
    a = 1 ∨ b = 1 := by
  rcases hp.eq_one_or_self_of_dvd a ⟨b, h.symm⟩ with ha | ha
  · exact Or.inl ha
  · right
    subst ha
    have hmul : a * b = a * 1 := by rw [h, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul

/-- Whenever $H(m)$ is prime, $\pi = (1 + m) - m\omega$ is a prime element of
$\mathbb{Z}[\omega]$. -/
theorem prime_eisensteinPi {m : ℕ} (hp : (hexagonalNumber m).Prime) :
    Prime (eisensteinPi m) := by
  have := IsCyclotomicExtension.Rat.three_pid (CyclotomicField 3 ℚ)
  rw [← irreducible_iff_prime]
  refine ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hnorm1 : Algebra.norm ℤ (eisensteinPi m) = 1 := by
      rw [← hu.unit_spec]
      exact hu.unit.norm_eq_one_of_isCyclotomicExtension_three
    rw [norm_eisensteinPi] at hnorm1
    exact hp.ne_one (by exact_mod_cast hnorm1)
  · have hnorm : (hexagonalNumber m : ℤ) = Algebra.norm ℤ x * Algebra.norm ℤ y := by
      rw [← norm_eisensteinPi m, hxy, map_mul]
    have hnat : (Algebra.norm ℤ x).natAbs * (Algebra.norm ℤ y).natAbs = hexagonalNumber m := by
      rw [← Int.natAbs_mul, ← hnorm]
      exact Int.natAbs_natCast (hexagonalNumber m)
    rcases nat_mul_eq_prime_cases hp hnat with hx | hy
    · exact Or.inl (isUnit_of_norm_natAbs_eq_one hx)
    · exact Or.inr (isUnit_of_norm_natAbs_eq_one hy)

/-- Construct `CharP F p` for a field `F` of prime characteristic `p` when `(p : F) = 0`. -/
private theorem charP_field_of_prime_eq_zero {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    (hp0 : (p : F) = 0) : CharP F p := by
  refine ⟨fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · by_contra hndvd
    have hcop : Nat.Coprime p x := hp.coprime_iff_not_dvd.mpr hndvd
    have hcop0 : IsCoprime (0 : F) (0 : F) := by
      simpa [hp0, hx] using (Nat.isCoprime_iff_coprime.mpr hcop).map (Int.castRingHom F)
    obtain ⟨u, v, huv⟩ := hcop0
    simp at huv
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul, hp0, zero_mul]

/-- Given a maximal ideal $P \subset \mathcal{O}(\mathbb{Q}(\zeta_3))$ of prime absolute norm
$p$, construct the canonical ring isomorphism $\mathbb{Z}/p\mathbb{Z} \simeq+* \mathcal{O}/P$. -/
private noncomputable def zmodEquivQuotOfPrimeNorm
    (P : Ideal (𝓞 (CyclotomicField 3 ℚ))) [P.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hPnorm : Ideal.absNorm P = p) :
    ZMod p ≃+* (𝓞 (CyclotomicField 3 ℚ) ⧸ P) := by
  let _ := Ideal.Quotient.field P
  let _ : Fact p.Prime := ⟨hp⟩
  have hp0 : ((p : ℕ) : 𝓞 (CyclotomicField 3 ℚ) ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem, ← hPnorm]
    exact Ideal.absNorm_mem P
  have : CharP (𝓞 (CyclotomicField 3 ℚ) ⧸ P) p := charP_field_of_prime_eq_zero hp hp0
  let f : ZMod p →+* 𝓞 (CyclotomicField 3 ℚ) ⧸ P := ZMod.castHom dvd_rfl _
  have hfin : Finite (𝓞 (CyclotomicField 3 ℚ) ⧸ P) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [← Ideal.absNorm_eq_natCard, hPnorm]
    exact hp.ne_zero
  let _ : Fintype (𝓞 (CyclotomicField 3 ℚ) ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (ZMod p) = Fintype.card (𝓞 (CyclotomicField 3 ℚ) ⧸ P) := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, hPnorm]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩
  exact RingEquiv.ofBijective f hbij

private theorem zmodEquivQuotOfPrimeNorm_natCast
    (P : Ideal (𝓞 (CyclotomicField 3 ℚ))) [P.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hPnorm : Ideal.absNorm P = p) (n : ℕ) :
    zmodEquivQuotOfPrimeNorm P hp hPnorm (n : ZMod p) =
      Ideal.Quotient.mk P (n : 𝓞 (CyclotomicField 3 ℚ)) := by
  simp [zmodEquivQuotOfPrimeNorm]

/-- In $\mathbb{Z}/p\mathbb{Z}$ for a prime $p$ with $3 \mid p - 1$, a nonzero element $a$ is a
cube if and only if $a^{(p - 1)/3} = 1$. -/
private theorem isCube_zmod_iff_pow_div_three_eq_one {p : ℕ} (hp : p.Prime)
    (h3 : 3 ∣ p - 1) {a : ZMod p} (ha : a ≠ 0) :
    (∃ x : ZMod p, x ^ 3 = a) ↔ a ^ ((p - 1) / 3) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let u : (ZMod p)ˣ := Units.mk0 a ha
  have hiff : (∃ x : ZMod p, x ^ 3 = a) ↔ ∃ y : (ZMod p)ˣ, y ^ 3 = u := by
    constructor
    · rintro ⟨x, rfl⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at ha
      exact ⟨Units.mk0 x hx0, by ext; simp [u]⟩
    · rintro ⟨y, hy⟩
      exact ⟨(y : ZMod p), by simpa [u] using congrArg Units.val hy⟩
  rw [hiff]
  constructor
  · rintro ⟨y, hy⟩
    have hy' : (y : ZMod p) ^ 3 = a := by
      simpa [u] using congrArg Units.val hy
    rw [← hy', ← pow_mul, Nat.mul_div_cancel' h3]
    exact ZMod.pow_card_sub_one_eq_one y.ne_zero
  · intro hpow
    have hu : u ^ ((p - 1) / 3) = 1 := by
      ext
      simpa [u] using hpow
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hord_pos : 0 < orderOf g := by
      rw [hord]
      exact Nat.sub_pos_of_lt hp.one_lt
    let k : ℕ := (z % (orderOf g : ℤ)).toNat
    have hk_nonneg : 0 ≤ z % (orderOf g : ℤ) :=
      Int.emod_nonneg z (by exact_mod_cast hord_pos.ne')
    have hk_cast : (k : ℤ) = z % (orderOf g : ℤ) := Int.toNat_of_nonneg hk_nonneg
    have hk : g ^ k = u := by
      have hzk : (k : ℤ) + (orderOf g : ℤ) * (z / (orderOf g : ℤ)) = z := by
        rw [hk_cast]
        exact Int.emod_add_mul_ediv z (orderOf g)
      rw [← hz, ← hzk, zpow_add, zpow_natCast, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow, mul_one]
    have hgpow : g ^ (k * ((p - 1) / 3)) = 1 := by
      rw [pow_mul, hk, hu]
    have hord3 : orderOf g = 3 * ((p - 1) / 3) := by
      rw [hord, Nat.mul_div_cancel' h3]
    have hdvd : 3 * ((p - 1) / 3) ∣ k * ((p - 1) / 3) := by
      rw [← hord3]
      exact orderOf_dvd_of_pow_eq_one hgpow
    have hpos : 0 < (p - 1) / 3 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h3) (by decide)
    obtain ⟨r, hr⟩ := Nat.dvd_of_mul_dvd_mul_right hpos hdvd
    exact ⟨g ^ r, by rw [← pow_mul, mul_comm r 3, ← hr, hk]⟩

/-- For prime $p = H(m) \ne 7$, $7$ is a cubic residue modulo $p$ if and only if the cubic
residue symbol $(7 / \pi)_3 = 1$. -/
theorem isCube_seven_zmod_hexagonal_iff_symbol_eq_one {m : ℕ}
    (hp : (hexagonalNumber m).Prime) (hp7 : hexagonalNumber m ≠ 7) :
    (∃ x : ZMod (hexagonalNumber m), x ^ 3 = (7 : ZMod (hexagonalNumber m))) ↔
      Ideal.powerResidueSymbolIdeal (Ideal.span {eisensteinPi m}) 3
        (Ideal.Quotient.mk _ (7 : 𝓞 (CyclotomicField 3 ℚ))) = 1 := by
  set p := hexagonalNumber m
  set P := Ideal.span {eisensteinPi m}
  have hprime : Prime (eisensteinPi m) := prime_eisensteinPi hp
  have hmax : P.IsMaximal :=
    ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime).isMaximal
      (by simpa [P] using hprime.ne_zero)
  have hPnorm : Ideal.absNorm P = p := by
    rw [Ideal.absNorm_span_singleton, norm_eisensteinPi, Int.natAbs_natCast]
  set q := m * (m + 1)
  have hp_sub : p - 1 = 3 * q := by
    rw [show p = hexagonalNumber m from rfl, hexagonalNumber_def, mul_assoc]
    exact Nat.add_sub_cancel _ 1
  have h3 : 3 ∣ p - 1 := ⟨q, hp_sub⟩
  have hcop : (Ideal.absNorm P).Coprime 3 := by
    rw [hPnorm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    rintro ⟨k, hk⟩
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    have hp_le : p ≤ 3 := by nlinarith
    have hp_ne1 : p ≠ 1 := hp.ne_one
    clear h3
    clear_value p q
    interval_cases p <;> omega
  let _ : Fact p.Prime := ⟨hp⟩
  have h7z : (7 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h0
    exact hp7 (((by decide : Nat.Prime 7).dvd_iff_eq hp.ne_one).mp hdvd).symm
  let e := zmodEquivQuotOfPrimeNorm P hp hPnorm
  have h7e : e (7 : ZMod p) = Ideal.Quotient.mk P (7 : 𝓞 (CyclotomicField 3 ℚ)) := by
    simpa using zmodEquivQuotOfPrimeNorm_natCast P hp hPnorm 7
  have h7q : Ideal.Quotient.mk P (7 : 𝓞 (CyclotomicField 3 ℚ)) ≠ 0 := by
    rw [← h7e]
    exact (map_ne_zero_iff e e.injective).mpr h7z
  rw [isCube_zmod_iff_pow_div_three_eq_one hp h3 h7z,
    Ideal.powerResidueSymbolIdeal_of_isMaximal]
  rw [Ideal.powerResidueSymbol_eq_iff hcop (one_pow 3)]
  rw [hPnorm]
  constructor
  · intro hpow
    have h1 := congrArg e hpow
    rw [map_pow, RingEquiv.map_one, h7e] at h1
    exact h1.symm
  · intro hpow
    have h1 := congrArg e.symm hpow
    have he7 : e.symm (Ideal.Quotient.mk P (7 : 𝓞 (CyclotomicField 3 ℚ))) = (7 : ZMod p) :=
      e.symm_apply_eq.mpr h7e.symm
    rw [map_one, RingEquiv.map_one, map_pow, he7] at h1
    exact h1.symm

/-! ### 2. Primary Associates of $7$ and $\pi$ -/

/-- The primary associate $\lambda^{*} = 2 + 3\omega = -\omega^2(3 + \omega)$ of
$\lambda = 3 + \omega$ above $7$. -/
@[expose] noncomputable def lambdaPrimary : 𝓞 (CyclotomicField 3 ℚ) :=
  ((2 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (3 : ℤ) * eisensteinOmega

/-- Definitional unfolding of `lambdaPrimary`. -/
theorem lambdaPrimary_def :
    lambdaPrimary = ((2 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (3 : ℤ) * eisensteinOmega := rfl

/-- The primary associate $\overline{\lambda}^{*} = -1 - 3\omega = -\omega(2 - \omega)$ of
$\overline{\lambda} = 2 - \omega$ above $7$. -/
@[expose] noncomputable def lambdaConjPrimary : 𝓞 (CyclotomicField 3 ℚ) :=
  ((-1 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (-3 : ℤ) * eisensteinOmega

/-- Definitional unfolding of `lambdaConjPrimary`. -/
theorem lambdaConjPrimary_def :
    lambdaConjPrimary =
      ((-1 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (-3 : ℤ) * eisensteinOmega := rfl

/-- $\lambda^{*} = 2 + 3\omega$ is primary ($\equiv 2 \pmod 3$). -/
theorem isPrimaryEisenstein_lambdaPrimary :
    TauCeti.IsPrimaryEisenstein lambdaPrimary := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  rw [lambdaPrimary_def, eisensteinOmega_def, hζ.isPrimaryEisenstein_add_mul_iff]
  decide

/-- $\overline{\lambda}^{*} = -1 - 3\omega$ is primary ($\equiv 2 \pmod 3$). -/
theorem isPrimaryEisenstein_lambdaConjPrimary :
    TauCeti.IsPrimaryEisenstein lambdaConjPrimary := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  rw [lambdaConjPrimary_def, eisensteinOmega_def, hζ.isPrimaryEisenstein_add_mul_iff]
  decide

/-- Field norm $N(\lambda^{*}) = 7$. -/
theorem norm_lambdaPrimary :
    Algebra.norm ℤ lambdaPrimary = 7 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  rw [lambdaPrimary_def, eisensteinOmega_def,
    hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
  norm_num

/-- Field norm $N(\overline{\lambda}^{*}) = 7$. -/
theorem norm_lambdaConjPrimary :
    Algebra.norm ℤ lambdaConjPrimary = 7 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  rw [lambdaConjPrimary_def, eisensteinOmega_def,
    hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
  norm_num

private theorem prime_of_norm_eq_seven {z : 𝓞 (CyclotomicField 3 ℚ)}
    (hz : Algebra.norm ℤ z = 7) : Prime z := by
  have := IsCyclotomicExtension.Rat.three_pid (CyclotomicField 3 ℚ)
  rw [← irreducible_iff_prime]
  refine ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · have h1 : Algebra.norm ℤ z = 1 := by
      rw [← hu.unit_spec]
      exact hu.unit.norm_eq_one_of_isCyclotomicExtension_three
    omega
  · have hnorm : (7 : ℤ) = Algebra.norm ℤ x * Algebra.norm ℤ y := by
      rw [← hz, hxy, map_mul]
    have hnat : (Algebra.norm ℤ x).natAbs * (Algebra.norm ℤ y).natAbs = 7 := by
      rw [← Int.natAbs_mul, ← hnorm]
      rfl
    rcases nat_mul_eq_prime_cases (by decide : Nat.Prime 7) hnat with hx | hy
    · exact Or.inl (isUnit_of_norm_natAbs_eq_one hx)
    · exact Or.inr (isUnit_of_norm_natAbs_eq_one hy)

/-- $\lambda^{*} = 2 + 3\omega$ is prime in $\mathbb{Z}[\omega]$. -/
theorem prime_lambdaPrimary : Prime lambdaPrimary :=
  prime_of_norm_eq_seven norm_lambdaPrimary

/-- $\overline{\lambda}^{*} = -1 - 3\omega$ is prime in $\mathbb{Z}[\omega]$. -/
theorem prime_lambdaConjPrimary : Prime lambdaConjPrimary :=
  prime_of_norm_eq_seven norm_lambdaConjPrimary

/-- Factorization $7 = \lambda^{*} \overline{\lambda}^{*}$ in $\mathbb{Z}[\omega]$. -/
theorem seven_eq_lambdaPrimary_mul_lambdaConjPrimary :
    (7 : 𝓞 (CyclotomicField 3 ℚ)) = lambdaPrimary * lambdaConjPrimary := by
  have h2 := eisensteinOmega_sq
  rw [lambdaPrimary_def, lambdaConjPrimary_def]
  push_cast
  linear_combination (9 : 𝓞 (CyclotomicField 3 ℚ)) * h2

/-- Factorization $7 = \omega^3 \lambda^{*} \overline{\lambda}^{*}$ in $\mathbb{Z}[\omega]$. -/
theorem seven_eq_omega_cube_mul_lambdaPrimary_mul_lambdaConjPrimary :
    (7 : 𝓞 (CyclotomicField 3 ℚ)) =
      eisensteinOmega ^ 3 * lambdaPrimary * lambdaConjPrimary := by
  rw [eisensteinOmega_pow_three, one_mul, seven_eq_lambdaPrimary_mul_lambdaConjPrimary]

/-- The primary associate $\pi^{*} = u \pi \equiv 2 \pmod{3}$ of $\pi = (1 + m) - m\omega$,
according to $m \bmod 3$:
- $m \equiv 0 \pmod{3}$: $\pi^{*} = -\pi = (-1 - m) + m\omega$;
- $m \equiv 1 \pmod{3}$: $\pi^{*} = -\omega\pi = -m + (-1 - 2m)\omega$;
- $m \equiv 2 \pmod{3}$: $\pi^{*} = -\omega^2\pi = (1 + 2m) + (1 + m)\omega$. -/
@[expose] noncomputable def primaryAssociatePi (m : ℕ) : 𝓞 (CyclotomicField 3 ℚ) :=
  if m % 3 = 0 then
    ((-1 - (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (m : ℤ) * eisensteinOmega
  else if m % 3 = 1 then
    ((-(m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (-1 - 2 * (m : ℤ)) * eisensteinOmega
  else
    ((1 + 2 * (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (1 + (m : ℤ)) * eisensteinOmega

/-- Definitional unfolding of `primaryAssociatePi`. -/
theorem primaryAssociatePi_def (m : ℕ) :
    primaryAssociatePi m =
      if m % 3 = 0 then
        ((-1 - (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (m : ℤ) * eisensteinOmega
      else if m % 3 = 1 then
        ((-(m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (-1 - 2 * (m : ℤ)) * eisensteinOmega
      else
        ((1 + 2 * (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
          (1 + (m : ℤ)) * eisensteinOmega := rfl

/-- Formula for $\pi^{*}$ when $m \equiv 0 \pmod{3}$. -/
theorem primaryAssociatePi_of_mod_three_eq_zero {m : ℕ} (hm : m % 3 = 0) :
    primaryAssociatePi m =
      ((-1 - (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (m : ℤ) * eisensteinOmega := by
  rw [primaryAssociatePi_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]

/-- Formula for $\pi^{*}$ when $m \equiv 1 \pmod{3}$. -/
theorem primaryAssociatePi_of_mod_three_eq_one {m : ℕ} (hm : m % 3 = 1) :
    primaryAssociatePi m =
      ((-(m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (-1 - 2 * (m : ℤ)) * eisensteinOmega := by
  rw [primaryAssociatePi_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]

/-- Formula for $\pi^{*}$ when $m \equiv 2 \pmod{3}$. -/
theorem primaryAssociatePi_of_mod_three_eq_two {m : ℕ} (hm : m % 3 = 2) :
    primaryAssociatePi m =
      ((1 + 2 * (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
        (1 + (m : ℤ)) * eisensteinOmega := by
  rw [primaryAssociatePi_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- $\pi^{*}$ is primary ($\equiv 2 \pmod{3}$) for every $m \in \mathbb{N}$. -/
theorem isPrimaryEisenstein_primaryAssociatePi (m : ℕ) :
    TauCeti.IsPrimaryEisenstein (primaryAssociatePi m) := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm | hm | hm
  · rw [primaryAssociatePi_of_mod_three_eq_zero hm, eisensteinOmega_def,
      hζ.isPrimaryEisenstein_add_mul_iff]
    exact ⟨by unfold Int.ModEq; omega, by unfold Int.ModEq; omega⟩
  · have hcast : primaryAssociatePi m =
        ((-(m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
          ((-1 - 2 * (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ.toInteger := by
      rw [primaryAssociatePi_of_mod_three_eq_one hm, eisensteinOmega_def]
      push_cast
      ring
    rw [hcast, hζ.isPrimaryEisenstein_add_mul_iff]
    exact ⟨by unfold Int.ModEq; omega, by unfold Int.ModEq; omega⟩
  · have hcast : primaryAssociatePi m =
        ((1 + 2 * (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) +
          ((1 + (m : ℤ) : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * hζ.toInteger := by
      rw [primaryAssociatePi_of_mod_three_eq_two hm, eisensteinOmega_def]
      push_cast
      ring
    rw [hcast, hζ.isPrimaryEisenstein_add_mul_iff]
    exact ⟨by unfold Int.ModEq; omega, by unfold Int.ModEq; omega⟩

/-- $\pi^{*}$ is associated to $\pi = (1 + m) - m\omega$ in $\mathbb{Z}[\omega]$. -/
theorem associated_eisensteinPi_primaryAssociatePi (m : ℕ) :
    Associated (eisensteinPi m) (primaryAssociatePi m) := by
  have h2 := eisensteinOmega_sq
  have h3 := eisensteinOmega_pow_three
  have hu_omega : IsUnit eisensteinOmega := IsUnit.of_pow_eq_one h3 (by decide)
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm | hm | hm
  · refine ⟨(-1 : (𝓞 (CyclotomicField 3 ℚ))ˣ), ?_⟩
    rw [primaryAssociatePi_of_mod_three_eq_zero hm, eisensteinPi_def]
    push_cast
    ring
  · refine ⟨-hu_omega.unit, ?_⟩
    rw [primaryAssociatePi_of_mod_three_eq_one hm, eisensteinPi_def]
    push_cast
    rw [IsUnit.unit_spec]
    linear_combination (m : 𝓞 (CyclotomicField 3 ℚ)) * h2
  · refine ⟨-(hu_omega.unit ^ 2), ?_⟩
    rw [primaryAssociatePi_of_mod_three_eq_two hm, eisensteinPi_def]
    push_cast
    rw [IsUnit.unit_spec]
    linear_combination (-(1 + (m : 𝓞 (CyclotomicField 3 ℚ)))) * h2 +
      (m : 𝓞 (CyclotomicField 3 ℚ)) * h3

/-- Field norm $N(\pi^{*}) = H(m)$. -/
theorem norm_primaryAssociatePi (m : ℕ) :
    Algebra.norm ℤ (primaryAssociatePi m) = (hexagonalNumber m : ℤ) := by
  obtain ⟨u, hu⟩ := associated_eisensteinPi_primaryAssociatePi m
  rw [← hu, map_mul, norm_eisensteinPi,
    u.norm_eq_one_of_isCyclotomicExtension_three, mul_one]

/-- Whenever $H(m)$ is prime, $\pi^{*}$ is prime in $\mathbb{Z}[\omega]$. -/
theorem prime_primaryAssociatePi {m : ℕ} (hp : (hexagonalNumber m).Prime) :
    Prime (primaryAssociatePi m) :=
  (associated_eisensteinPi_primaryAssociatePi m).prime (prime_eisensteinPi hp)

/-! ### 3. Cubic Reciprocity Reduction and Finite Evaluation in $\mathbb{F}_7$ -/

/-- Cubic reciprocity reduction $(7 / \pi)_3 = (\pi^{*} / \lambda^{*})_3 \cdot
(\pi^{*} / \overline{\lambda}^{*})_3$ for prime $H(m) \ne 7$. -/
theorem symbol_seven_eisensteinPi_eq_mul {m : ℕ}
    (hp : (hexagonalNumber m).Prime) (hp7 : hexagonalNumber m ≠ 7) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {eisensteinPi m}) 3
        (Ideal.Quotient.mk _ (7 : 𝓞 (CyclotomicField 3 ℚ))) =
      Ideal.powerResidueSymbolIdeal (Ideal.span {lambdaPrimary}) 3
          (Ideal.Quotient.mk _ (primaryAssociatePi m)) *
        Ideal.powerResidueSymbolIdeal (Ideal.span {lambdaConjPrimary}) 3
          (Ideal.Quotient.mk _ (primaryAssociatePi m)) := by
  have hassoc : Ideal.span {eisensteinPi m} = Ideal.span {primaryAssociatePi m} :=
    Ideal.span_singleton_eq_span_singleton.mpr (associated_eisensteinPi_primaryAssociatePi m)
  rw [hassoc, seven_eq_lambdaPrimary_mul_lambdaConjPrimary, map_mul, map_mul]
  have hpi_prim := isPrimaryEisenstein_primaryAssociatePi m
  have hpi_prime := prime_primaryAssociatePi hp
  have hN1 : Algebra.norm ℤ (primaryAssociatePi m) ≠ Algebra.norm ℤ lambdaPrimary := by
    rw [norm_primaryAssociatePi, norm_lambdaPrimary]
    exact_mod_cast hp7
  have hN2 : Algebra.norm ℤ (primaryAssociatePi m) ≠ Algebra.norm ℤ lambdaConjPrimary := by
    rw [norm_primaryAssociatePi, norm_lambdaConjPrimary]
    exact_mod_cast hp7
  rw [hpi_prim.cubic_reciprocity isPrimaryEisenstein_lambdaPrimary hpi_prime
      prime_lambdaPrimary hN1,
    hpi_prim.cubic_reciprocity isPrimaryEisenstein_lambdaConjPrimary hpi_prime
      prime_lambdaConjPrimary hN2]

private theorem mk_lambdaPrimary_eisensteinOmega :
    Ideal.Quotient.mk (Ideal.span {lambdaPrimary}) eisensteinOmega =
      Ideal.Quotient.mk (Ideal.span {lambdaPrimary}) (4 : 𝓞 (CyclotomicField 3 ℚ)) := by
  rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-5 + lambdaConjPrimary * (2 + 2 * eisensteinOmega), ?_⟩
  have hlin : (4 : 𝓞 (CyclotomicField 3 ℚ)) - eisensteinOmega =
      lambdaPrimary * (-5) + (7 : 𝓞 (CyclotomicField 3 ℚ)) * (2 + 2 * eisensteinOmega) := by
    rw [lambdaPrimary_def]
    push_cast
    ring
  rw [hlin, seven_eq_lambdaPrimary_mul_lambdaConjPrimary]
  ring

private theorem mk_lambdaConjPrimary_eisensteinOmega :
    Ideal.Quotient.mk (Ideal.span {lambdaConjPrimary}) eisensteinOmega =
      Ideal.Quotient.mk (Ideal.span {lambdaConjPrimary}) (2 : 𝓞 (CyclotomicField 3 ℚ)) := by
  rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-2 - lambdaPrimary * eisensteinOmega, ?_⟩
  have hlin : (2 : 𝓞 (CyclotomicField 3 ℚ)) - eisensteinOmega =
      lambdaConjPrimary * (-2) - (7 : 𝓞 (CyclotomicField 3 ℚ)) * eisensteinOmega := by
    rw [lambdaConjPrimary_def]
    push_cast
    ring
  rw [hlin, seven_eq_lambdaPrimary_mul_lambdaConjPrimary]
  ring

private theorem mk_lambdaPrimary_seven :
    Ideal.Quotient.mk (Ideal.span {lambdaPrimary}) (7 : 𝓞 (CyclotomicField 3 ℚ)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨lambdaConjPrimary, seven_eq_lambdaPrimary_mul_lambdaConjPrimary⟩

private theorem mk_lambdaConjPrimary_seven :
    Ideal.Quotient.mk (Ideal.span {lambdaConjPrimary}) (7 : 𝓞 (CyclotomicField 3 ℚ)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨lambdaPrimary, ?_⟩
  rw [mul_comm]
  exact seven_eq_lambdaPrimary_mul_lambdaConjPrimary

/-- Linear residue of $\pi^{*} \bmod \lambda^{*}$ in $\mathbb{Z}/7\mathbb{Z}$ from Table 3. -/
private def evalModLambdaPrimary (r : ℕ) : ZMod 7 :=
  if r % 3 = 0 then 3 * (r : ZMod 7) + 6
  else if r % 3 = 1 then 5 * (r : ZMod 7) + 3
  else 6 * (r : ZMod 7) + 5

/-- Linear residue of $\pi^{*} \bmod \overline{\lambda}^{*}$ in $\mathbb{Z}/7\mathbb{Z}$ from
Table 3. -/
private def evalModLambdaConjPrimary (r : ℕ) : ZMod 7 :=
  if r % 3 = 0 then (r : ZMod 7) + 6
  else if r % 3 = 1 then 2 * (r : ZMod 7) + 5
  else 4 * (r : ZMod 7) + 3

/-- Exponent $k_1 \in \{0, 1, 2\}$ such that $(\pi^{*} / \lambda^{*})_3 = \omega^{k_1}$. -/
private def expModLambdaPrimary (r : ℕ) : ℕ :=
  if evalModLambdaPrimary r ^ 2 = 1 then 0
  else if evalModLambdaPrimary r ^ 2 = 4 then 1
  else 2

/-- Exponent $k_2 \in \{0, 1, 2\}$ such that $(\pi^{*} / \overline{\lambda}^{*})_3 = \omega^{k_2}$.
-/
private def expModLambdaConjPrimary (r : ℕ) : ℕ :=
  if evalModLambdaConjPrimary r ^ 2 = 1 then 0
  else if evalModLambdaConjPrimary r ^ 2 = 2 then 1
  else 2

private theorem natCast_mod_21_zmod7 (m : ℕ) :
    ((m % 21 : ℕ) : ZMod 7) = (m : ZMod 7) := by
  have h : ((21 * (m / 21) + m % 21 : ℕ) : ZMod 7) = (m : ZMod 7) := by
    rw [Nat.div_add_mod]
  push_cast at h
  have h21 : (21 : ZMod 7) = 0 := by decide
  rw [h21, zero_mul, zero_add] at h
  exact h

private theorem evalModLambdaPrimary_mod_21 (m : ℕ) :
    evalModLambdaPrimary m = evalModLambdaPrimary (m % 21) := by
  have hm3 : m % 21 % 3 = m % 3 := by omega
  have hm7 := natCast_mod_21_zmod7 m
  simp only [evalModLambdaPrimary, hm3, hm7]

private theorem evalModLambdaConjPrimary_mod_21 (m : ℕ) :
    evalModLambdaConjPrimary m = evalModLambdaConjPrimary (m % 21) := by
  have hm3 : m % 21 % 3 = m % 3 := by omega
  have hm7 := natCast_mod_21_zmod7 m
  simp only [evalModLambdaConjPrimary, hm3, hm7]

private theorem expModLambdaPrimary_mod_21 (m : ℕ) :
    expModLambdaPrimary m = expModLambdaPrimary (m % 21) := by
  rw [expModLambdaPrimary, expModLambdaPrimary, evalModLambdaPrimary_mod_21]

private theorem expModLambdaConjPrimary_mod_21 (m : ℕ) :
    expModLambdaConjPrimary m = expModLambdaConjPrimary (m % 21) := by
  rw [expModLambdaConjPrimary, expModLambdaConjPrimary, evalModLambdaConjPrimary_mod_21]

private theorem zmodEquivQuot_evalModLambdaPrimary (m : ℕ) :
    have : (Ideal.span {lambdaPrimary}).IsMaximal :=
      ((Ideal.span_singleton_prime prime_lambdaPrimary.ne_zero).mpr prime_lambdaPrimary).isMaximal
        (by simpa using prime_lambdaPrimary.ne_zero)
    have hnorm : Ideal.absNorm (Ideal.span {lambdaPrimary}) = 7 := by
      rw [Ideal.absNorm_span_singleton, norm_lambdaPrimary]
      rfl
    zmodEquivQuotOfPrimeNorm (Ideal.span {lambdaPrimary}) (by decide : Nat.Prime 7) hnorm
        (evalModLambdaPrimary m) =
      Ideal.Quotient.mk (Ideal.span {lambdaPrimary}) (primaryAssociatePi m) := by
  have : (Ideal.span {lambdaPrimary}).IsMaximal :=
    ((Ideal.span_singleton_prime prime_lambdaPrimary.ne_zero).mpr prime_lambdaPrimary).isMaximal
      (by simpa using prime_lambdaPrimary.ne_zero)
  have hnorm : Ideal.absNorm (Ideal.span {lambdaPrimary}) = 7 := by
    rw [Ideal.absNorm_span_singleton, norm_lambdaPrimary]
    rfl
  let mk := Ideal.Quotient.mk (Ideal.span {lambdaPrimary})
  let e := zmodEquivQuotOfPrimeNorm (Ideal.span {lambdaPrimary}) (by decide : Nat.Prime 7) hnorm
  have h7 : mk (7 : 𝓞 (CyclotomicField 3 ℚ)) = 0 := mk_lambdaPrimary_seven
  have h4 : mk eisensteinOmega = mk (4 : 𝓞 (CyclotomicField 3 ℚ)) :=
    mk_lambdaPrimary_eisensteinOmega
  have h3e : e 3 = mk 3 := by
    simpa [e, mk] using zmodEquivQuotOfPrimeNorm_natCast
      (Ideal.span {lambdaPrimary}) (by decide : Nat.Prime 7) hnorm 3
  have h5e : e 5 = mk 5 := by
    simpa [e, mk] using zmodEquivQuotOfPrimeNorm_natCast
      (Ideal.span {lambdaPrimary}) (by decide : Nat.Prime 7) hnorm 5
  have h6e : e 6 = mk 6 := by
    simpa [e, mk] using zmodEquivQuotOfPrimeNorm_natCast
      (Ideal.span {lambdaPrimary}) (by decide : Nat.Prime 7) hnorm 6
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm | hm | hm
  · have hid : primaryAssociatePi m -
        (3 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 6) =
          (m : 𝓞 _) * (eisensteinOmega - 4) - 7 := by
      rw [primaryAssociatePi_of_mod_three_eq_zero hm]
      push_cast
      ring
    have hmk : mk (primaryAssociatePi m) =
        mk (3 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 6) := by
      rw [← sub_eq_zero, ← map_sub, hid]
      simp [h4, h7]
    rw [hmk]
    simp [evalModLambdaPrimary, hm, e, mk, h3e, h6e]
  · have hid : primaryAssociatePi m -
        (5 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 3) =
          (-1 - 2 * (m : 𝓞 _)) * (eisensteinOmega - 4) - 7 * (2 * (m : 𝓞 _) + 1) := by
      rw [primaryAssociatePi_of_mod_three_eq_one hm]
      push_cast
      ring
    have hmk : mk (primaryAssociatePi m) =
        mk (5 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 3) := by
      rw [← sub_eq_zero, ← map_sub, hid]
      simp [h4, h7]
    rw [hmk]
    simp [evalModLambdaPrimary, hm, e, mk, h5e, h3e]
  · have hid : primaryAssociatePi m -
        (6 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 5) =
          (1 + (m : 𝓞 _)) * (eisensteinOmega - 4) := by
      rw [primaryAssociatePi_of_mod_three_eq_two hm]
      push_cast
      ring
    have hmk : mk (primaryAssociatePi m) =
        mk (6 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 5) := by
      rw [← sub_eq_zero, ← map_sub, hid]
      simp [h4]
    rw [hmk]
    simp [evalModLambdaPrimary, hm, e, mk, h6e, h5e]

private theorem zmodEquivQuot_evalModLambdaConjPrimary (m : ℕ) :
    have : (Ideal.span {lambdaConjPrimary}).IsMaximal :=
      ((Ideal.span_singleton_prime prime_lambdaConjPrimary.ne_zero).mpr
        prime_lambdaConjPrimary).isMaximal (by simpa using prime_lambdaConjPrimary.ne_zero)
    have hnorm : Ideal.absNorm (Ideal.span {lambdaConjPrimary}) = 7 := by
      rw [Ideal.absNorm_span_singleton, norm_lambdaConjPrimary]
      rfl
    zmodEquivQuotOfPrimeNorm (Ideal.span {lambdaConjPrimary}) (by decide : Nat.Prime 7) hnorm
        (evalModLambdaConjPrimary m) =
      Ideal.Quotient.mk (Ideal.span {lambdaConjPrimary}) (primaryAssociatePi m) := by
  have : (Ideal.span {lambdaConjPrimary}).IsMaximal :=
    ((Ideal.span_singleton_prime prime_lambdaConjPrimary.ne_zero).mpr
      prime_lambdaConjPrimary).isMaximal (by simpa using prime_lambdaConjPrimary.ne_zero)
  have hnorm : Ideal.absNorm (Ideal.span {lambdaConjPrimary}) = 7 := by
    rw [Ideal.absNorm_span_singleton, norm_lambdaConjPrimary]
    rfl
  let mk := Ideal.Quotient.mk (Ideal.span {lambdaConjPrimary})
  let e :=
    zmodEquivQuotOfPrimeNorm (Ideal.span {lambdaConjPrimary}) (by decide : Nat.Prime 7) hnorm
  have h7 : mk (7 : 𝓞 (CyclotomicField 3 ℚ)) = 0 := mk_lambdaConjPrimary_seven
  have h2 : mk eisensteinOmega = mk (2 : 𝓞 (CyclotomicField 3 ℚ)) :=
    mk_lambdaConjPrimary_eisensteinOmega
  have h2e : e 2 = mk 2 := by
    simpa [e, mk] using zmodEquivQuotOfPrimeNorm_natCast
      (Ideal.span {lambdaConjPrimary}) (by decide : Nat.Prime 7) hnorm 2
  have h3e : e 3 = mk 3 := by
    simpa [e, mk] using zmodEquivQuotOfPrimeNorm_natCast
      (Ideal.span {lambdaConjPrimary}) (by decide : Nat.Prime 7) hnorm 3
  have h4e : e 4 = mk 4 := by
    simpa [e, mk] using zmodEquivQuotOfPrimeNorm_natCast
      (Ideal.span {lambdaConjPrimary}) (by decide : Nat.Prime 7) hnorm 4
  have h5e : e 5 = mk 5 := by
    simpa [e, mk] using zmodEquivQuotOfPrimeNorm_natCast
      (Ideal.span {lambdaConjPrimary}) (by decide : Nat.Prime 7) hnorm 5
  have h6e : e 6 = mk 6 := by
    simpa [e, mk] using zmodEquivQuotOfPrimeNorm_natCast
      (Ideal.span {lambdaConjPrimary}) (by decide : Nat.Prime 7) hnorm 6
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm | hm | hm
  · have hid : primaryAssociatePi m -
        ((m : 𝓞 (CyclotomicField 3 ℚ)) + 6) =
          (m : 𝓞 _) * (eisensteinOmega - 2) - 7 := by
      rw [primaryAssociatePi_of_mod_three_eq_zero hm]
      push_cast
      ring
    have hmk : mk (primaryAssociatePi m) =
        mk ((m : 𝓞 (CyclotomicField 3 ℚ)) + 6) := by
      rw [← sub_eq_zero, ← map_sub, hid]
      simp [h2, h7]
    rw [hmk]
    simp [evalModLambdaConjPrimary, hm, e, mk, h6e]
  · have hid : primaryAssociatePi m -
        (2 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 5) =
          (-1 - 2 * (m : 𝓞 _)) * (eisensteinOmega - 2) - 7 * ((m : 𝓞 _) + 1) := by
      rw [primaryAssociatePi_of_mod_three_eq_one hm]
      push_cast
      ring
    have hmk : mk (primaryAssociatePi m) =
        mk (2 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 5) := by
      rw [← sub_eq_zero, ← map_sub, hid]
      simp [h2, h7]
    rw [hmk]
    simp [evalModLambdaConjPrimary, hm, e, mk, h2e, h5e]
  · have hid : primaryAssociatePi m -
        (4 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 3) =
          (1 + (m : 𝓞 _)) * (eisensteinOmega - 2) := by
      rw [primaryAssociatePi_of_mod_three_eq_two hm]
      push_cast
      ring
    have hmk : mk (primaryAssociatePi m) =
        mk (4 * (m : 𝓞 (CyclotomicField 3 ℚ)) + 3) := by
      rw [← sub_eq_zero, ← map_sub, hid]
      simp [h2]
    rw [hmk]
    simp [evalModLambdaConjPrimary, hm, e, mk, h4e, h3e]

private theorem four_pow_expModLambdaPrimary (r : ℕ) (h : evalModLambdaPrimary r ≠ 0) :
    (4 : ZMod 7) ^ expModLambdaPrimary r = evalModLambdaPrimary r ^ 2 := by
  rw [expModLambdaPrimary]
  generalize evalModLambdaPrimary r = x at h ⊢
  revert x
  decide

private theorem two_pow_expModLambdaConjPrimary (r : ℕ) (h : evalModLambdaConjPrimary r ≠ 0) :
    (2 : ZMod 7) ^ expModLambdaConjPrimary r = evalModLambdaConjPrimary r ^ 2 := by
  rw [expModLambdaConjPrimary]
  generalize evalModLambdaConjPrimary r = x at h ⊢
  revert x
  decide

private theorem symbol_primaryAssociatePi_lambdaPrimary {m : ℕ}
    (heval : evalModLambdaPrimary m ≠ 0) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {lambdaPrimary}) 3
        (Ideal.Quotient.mk _ (primaryAssociatePi m)) =
      eisensteinOmega ^ (expModLambdaPrimary m) := by
  have : (Ideal.span {lambdaPrimary}).IsMaximal :=
    ((Ideal.span_singleton_prime prime_lambdaPrimary.ne_zero).mpr prime_lambdaPrimary).isMaximal
      (by simpa using prime_lambdaPrimary.ne_zero)
  have hnorm : Ideal.absNorm (Ideal.span {lambdaPrimary}) = 7 := by
    rw [Ideal.absNorm_span_singleton, norm_lambdaPrimary]
    rfl
  let e := zmodEquivQuotOfPrimeNorm (Ideal.span {lambdaPrimary}) (by decide : Nat.Prime 7) hnorm
  have hmk : e (evalModLambdaPrimary m) =
      Ideal.Quotient.mk (Ideal.span {lambdaPrimary}) (primaryAssociatePi m) :=
    zmodEquivQuot_evalModLambdaPrimary m
  have hx0 : Ideal.Quotient.mk (Ideal.span {lambdaPrimary}) (primaryAssociatePi m) ≠ 0 := by
    rw [← hmk]
    exact (map_ne_zero_iff e e.injective).mpr heval
  have hpow3 : (eisensteinOmega ^ expModLambdaPrimary m) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, eisensteinOmega_pow_three, one_pow]
  have hcop : (Ideal.absNorm (Ideal.span {lambdaPrimary})).Coprime 3 := by
    rw [hnorm]
    decide
  rw [Ideal.powerResidueSymbolIdeal_of_isMaximal,
    Ideal.powerResidueSymbol_eq_iff hcop hpow3]
  rw [hnorm]
  norm_num only
  have h4 : Ideal.Quotient.mk (Ideal.span {lambdaPrimary}) eisensteinOmega = e 4 :=
    mk_lambdaPrimary_eisensteinOmega.trans
      (by simpa using (zmodEquivQuotOfPrimeNorm_natCast
        (Ideal.span {lambdaPrimary}) (by decide : Nat.Prime 7) hnorm 4).symm)
  rw [map_pow, h4, ← hmk, ← map_pow, ← map_pow, four_pow_expModLambdaPrimary m heval]

private theorem symbol_primaryAssociatePi_lambdaConjPrimary {m : ℕ}
    (heval : evalModLambdaConjPrimary m ≠ 0) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {lambdaConjPrimary}) 3
        (Ideal.Quotient.mk _ (primaryAssociatePi m)) =
      eisensteinOmega ^ (expModLambdaConjPrimary m) := by
  have : (Ideal.span {lambdaConjPrimary}).IsMaximal :=
    ((Ideal.span_singleton_prime prime_lambdaConjPrimary.ne_zero).mpr
      prime_lambdaConjPrimary).isMaximal (by simpa using prime_lambdaConjPrimary.ne_zero)
  have hnorm : Ideal.absNorm (Ideal.span {lambdaConjPrimary}) = 7 := by
    rw [Ideal.absNorm_span_singleton, norm_lambdaConjPrimary]
    rfl
  let e :=
    zmodEquivQuotOfPrimeNorm (Ideal.span {lambdaConjPrimary}) (by decide : Nat.Prime 7) hnorm
  have hmk : e (evalModLambdaConjPrimary m) =
      Ideal.Quotient.mk (Ideal.span {lambdaConjPrimary}) (primaryAssociatePi m) :=
    zmodEquivQuot_evalModLambdaConjPrimary m
  have hx0 : Ideal.Quotient.mk (Ideal.span {lambdaConjPrimary}) (primaryAssociatePi m) ≠ 0 := by
    rw [← hmk]
    exact (map_ne_zero_iff e e.injective).mpr heval
  have hpow3 : (eisensteinOmega ^ expModLambdaConjPrimary m) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, eisensteinOmega_pow_three, one_pow]
  have hcop : (Ideal.absNorm (Ideal.span {lambdaConjPrimary})).Coprime 3 := by
    rw [hnorm]
    decide
  rw [Ideal.powerResidueSymbolIdeal_of_isMaximal,
    Ideal.powerResidueSymbol_eq_iff hcop hpow3]
  rw [hnorm]
  norm_num only
  have h2 : Ideal.Quotient.mk (Ideal.span {lambdaConjPrimary}) eisensteinOmega = e 2 :=
    mk_lambdaConjPrimary_eisensteinOmega.trans
      (by simpa using (zmodEquivQuotOfPrimeNorm_natCast
        (Ideal.span {lambdaConjPrimary}) (by decide : Nat.Prime 7) hnorm 2).symm)
  rw [map_pow, h2, ← hmk, ← map_pow, ← map_pow, two_pow_expModLambdaConjPrimary m heval]

private theorem hexagonalNumber_mod_seven_eq_mod_21 (m : ℕ) :
    hexagonalNumber m % 7 = hexagonalNumber (m % 21) % 7 := by
  have h : ((hexagonalNumber m : ℕ) : ZMod 7) = ((hexagonalNumber (m % 21) : ℕ) : ZMod 7) := by
    rw [hexagonalNumber_def, hexagonalNumber_def]
    push_cast
    rw [natCast_mod_21_zmod7]
  simpa [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using h

private theorem finite_mod_21_check :
    ∀ r ∈ Finset.range 21,
      hexagonalNumber r % 7 ≠ 0 →
        evalModLambdaPrimary r ≠ 0 ∧
        evalModLambdaConjPrimary r ≠ 0 ∧
        (3 ∣ expModLambdaPrimary r + expModLambdaConjPrimary r ↔
          r ∈ cubicResidueClassesMod21) := by
  decide

/-- **Proposition 4.7 (Cubic character of $7$, general family)**: for $p = 3m^2 + 3m + 1$ prime
with $p \ne 7$, $7$ is a cubic residue modulo $p$ if and only if
$m \equiv 0, 2, 10, 18$, or $20 \pmod{21}$. -/
theorem isCube_seven_zmod_hexagonal_iff {m : ℕ}
    (hp : (hexagonalNumber m).Prime) (hp7 : hexagonalNumber m ≠ 7) :
    (∃ x : ZMod (hexagonalNumber m), x ^ 3 = (7 : ZMod (hexagonalNumber m))) ↔
      m % 21 ∈ cubicResidueClassesMod21 := by
  have hndvd7 : ¬ (7 ∣ hexagonalNumber m) := fun hdvd ↦
    hp7 ((hp.dvd_iff_eq (by decide : (7 : ℕ) ≠ 1)).mp hdvd)
  have hmod7 : hexagonalNumber (m % 21) % 7 ≠ 0 := by
    rw [← hexagonalNumber_mod_seven_eq_mod_21]
    intro h0
    exact hndvd7 (Nat.dvd_of_mod_eq_zero h0)
  obtain ⟨he1, he2, hiff⟩ :=
    finite_mod_21_check (m % 21) (Finset.mem_range.mpr (Nat.mod_lt m (by decide))) hmod7
  have he1' : evalModLambdaPrimary m ≠ 0 := by
    rwa [evalModLambdaPrimary_mod_21]
  have he2' : evalModLambdaConjPrimary m ≠ 0 := by
    rwa [evalModLambdaConjPrimary_mod_21]
  rw [isCube_seven_zmod_hexagonal_iff_symbol_eq_one hp hp7,
    symbol_seven_eisensteinPi_eq_mul hp hp7,
    symbol_primaryAssociatePi_lambdaPrimary he1',
    symbol_primaryAssociatePi_lambdaConjPrimary he2',
    ← pow_add, eisensteinOmega_isPrimitiveRoot.pow_eq_one_iff_dvd,
    expModLambdaPrimary_mod_21, expModLambdaConjPrimary_mod_21, hiff]

/-- Exactly $15$ of the $21$ residue classes modulo $21$ are admissible ($7 \nmid H(r)$). -/
theorem admissibleClassesMod21_card :
    ((Finset.range 21).filter (fun r ↦ ¬ 7 ∣ hexagonalNumber r)).card = 15 := by
  decide

/-- All $5$ cubic-residue classes modulo $21$ lie among the $15$ admissible classes. -/
theorem cubicResidueClassesMod21_subset_admissible :
    cubicResidueClassesMod21 ⊆ (Finset.range 21).filter (fun r ↦ ¬ 7 ∣ hexagonalNumber r) := by
  decide

/-- **Proposition 4.4 (Cubic character of $7$ for $m \equiv 2 \pmod{3}$)**: for
$p = 3m^2 + 3m + 1$ prime with $p \ne 7$ and $m \equiv 2 \pmod{3}$, $7$ is a cubic residue modulo
$p$ if and only if $m \equiv 2$ or $6 \pmod{7}$. -/
theorem isCube_seven_zmod_hexagonal_iff_of_mod_three_eq_two {m : ℕ}
    (hp : (hexagonalNumber m).Prime) (hp7 : hexagonalNumber m ≠ 7) (hm3 : m % 3 = 2) :
    (∃ x : ZMod (hexagonalNumber m), x ^ 3 = (7 : ZMod (hexagonalNumber m))) ↔
      (m % 7 = 2 ∨ m % 7 = 6) := by
  rw [isCube_seven_zmod_hexagonal_iff hp hp7, cubicResidueClassesMod21_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ### 4. The Deterministic Witness $w_3 = 7$ -/

private theorem not_seven_dvd_subfamilyM_add_one (a b : ℕ) :
    ¬ (7 ∣ subfamilyM a b + 1) := by
  rw [subfamilyM_add_one]
  intro h
  rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 7)).mp h with h2 | h3
  · exact absurd (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 7) h2) (by decide)
  · exact absurd (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 7) h3) (by decide)

private theorem subfamilyM_mod_three_eq_two {b : ℕ} (hb : 1 ≤ b) (a : ℕ) :
    subfamilyM a b % 3 = 2 := by
  have hdvd : 3 ∣ subfamilyM a b + 1 := by
    rw [subfamilyM_add_one]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [pow_succ']
    exact ⟨2 ^ a * 3 ^ k, by ring⟩
  omega

private theorem subfamilyM_mod_seven_eq_two_iff (a b : ℕ) :
    subfamilyM a b % 7 = 2 ↔ ((a : ZMod 3), (b : ZMod 6)) ∈ invalidW3Mod7Set := by
  have hmod : subfamilyM a b % 7 = 2 ↔ ((subfamilyM a b + 1 : ℕ) : ZMod 7) = 3 := by
    rw [← ZMod.natCast_mod (subfamilyM a b + 1) 7]
    have hlt : (subfamilyM a b + 1) % 7 < 7 := Nat.mod_lt _ (by decide)
    have h1 : subfamilyM a b % 7 = 2 ↔ (subfamilyM a b + 1) % 7 = 3 := by omega
    rw [h1]
    generalize (subfamilyM a b + 1) % 7 = r at hlt ⊢
    interval_cases r <;> decide
  rw [hmod, subfamilyM_add_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat]
  have ha2 : (2 : ZMod 7) ^ a = (2 : ZMod 7) ^ (a % 3) := by
    conv_lhs => rw [← Nat.div_add_mod a 3]
    rw [pow_add, pow_mul, (by decide : (2 : ZMod 7) ^ 3 = 1), one_pow, one_mul]
  have hb3 : (3 : ZMod 7) ^ b = (3 : ZMod 7) ^ (b % 6) := by
    conv_lhs => rw [← Nat.div_add_mod b 6]
    rw [pow_add, pow_mul, (by decide : (3 : ZMod 7) ^ 6 = 1), one_pow, one_mul]
  have haZ : (a : ZMod 3) = ((a % 3 : ℕ) : ZMod 3) := by
    rw [← ZMod.natCast_mod a 3]
  have hbZ : (b : ZMod 6) = ((b % 6 : ℕ) : ZMod 6) := by
    rw [← ZMod.natCast_mod b 6]
  rw [ha2, hb3, haZ, hbZ]
  have har : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hbr : b % 6 < 6 := Nat.mod_lt b (by decide)
  generalize a % 3 = r at har ⊢
  generalize b % 6 = s at hbr ⊢
  interval_cases r <;> interval_cases s <;> decide

/-- **Theorem 4.5 (Characterization of witness $w_3 = 7$, congruence form)**: for $p = p(a, b)$
prime with $a, b \ge 1$, $w_3 = 7$ is a valid Pocklington witness if and only if
$m(a, b) \not\equiv 2 \pmod{7}$. -/
theorem isPocklingtonWitness_subfamilyP_three_seven_iff_mod_seven {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : (subfamilyP a b).Prime) :
    IsPocklingtonWitness (subfamilyP a b) 3 7 ↔ subfamilyM a b % 7 ≠ 2 := by
  set p := subfamilyP a b
  have hp7 : p ≠ 7 := subfamilyP_ne_seven ha hb
  have h3 : 3 ∣ p - 1 := by
    refine ⟨subfamilyM a b * (subfamilyM a b + 1), ?_⟩
    rw [show p = subfamilyP a b from rfl, subfamilyP_eq, mul_assoc]
    exact Nat.add_sub_cancel _ 1
  let _ : Fact p.Prime := ⟨hp⟩
  have h7z : (7 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h0
    exact hp7 (((by decide : Nat.Prime 7).dvd_iff_eq hp.ne_one).mp hdvd).symm
  have hfermat : (7 : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one h7z
  have hwit : IsPocklingtonWitness p 3 7 ↔ ¬ (∃ x : ZMod p, x ^ 3 = (7 : ZMod p)) := by
    rw [isPocklingtonWitness_iff, Nat.cast_ofNat, isCube_zmod_iff_pow_div_three_eq_one hp h3 h7z]
    refine ⟨fun h hpow ↦ ?_, fun hne ↦ ⟨hfermat, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)⟩⟩
    · have hu := h.2
      rw [hpow, sub_self] at hu
      exact not_isUnit_zero hu
  rw [hwit]
  have hp_hex : (hexagonalNumber (subfamilyM a b)).Prime := hp
  have hp7_hex : hexagonalNumber (subfamilyM a b) ≠ 7 := hp7
  rw [show (∃ x : ZMod p, x ^ 3 = (7 : ZMod p)) ↔
        ∃ x : ZMod (hexagonalNumber (subfamilyM a b)),
          x ^ 3 = (7 : ZMod (hexagonalNumber (subfamilyM a b))) from Iff.rfl,
    isCube_seven_zmod_hexagonal_iff_of_mod_three_eq_two hp_hex hp7_hex
      (subfamilyM_mod_three_eq_two hb a)]
  have hnot6 : subfamilyM a b % 7 ≠ 6 := by
    intro h6
    apply not_seven_dvd_subfamilyM_add_one a b
    omega
  omega

/-- **Theorem 4.5 (Characterization of witness $w_3 = 7$, residue-pair form)**: for $p = p(a, b)$
prime with $a, b \ge 1$, $w_3 = 7$ is a valid Pocklington witness if and only if
$(a \bmod 3, b \bmod 6) \notin \{(0, 1), (1, 5), (2, 3)\}$. -/
theorem isPocklingtonWitness_subfamilyP_three_seven_iff {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : (subfamilyP a b).Prime) :
    IsPocklingtonWitness (subfamilyP a b) 3 7 ↔
      ((a : ZMod 3), (b : ZMod 6)) ∉ invalidW3Mod7Set := by
  rw [isPocklingtonWitness_subfamilyP_three_seven_iff_mod_seven ha hb hp,
    not_iff_not, subfamilyM_mod_seven_eq_two_iff]

end Papers.arxiv_2606_18859
