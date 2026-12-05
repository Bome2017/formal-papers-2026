module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Baker, "The sesquicentennial of the
   prime number $2^{127} - 1$", arXiv:2608.05319, https://arxiv.org/abs/2608.05319. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.LucasLehmer
public import Papers.arxiv_2608_05319.ChebyshevIteration
public import Papers.arxiv_2608_05319.FibonacciLucas

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Lucas–Lehmer Primality Test and the Primality of $M_{127} = 2^{127} - 1$

This module formalizes the proof of the Lucas–Lehmer test (Theorem 1, `thm:maintheorem`) and
its application to Lucas's 1876 prime $M_{127} = 2^{127} - 1$ from Matthew Baker, *The
sesquicentennial of the prime number $2^{127} - 1$* (`arXiv:2608.05319`).

## Main declarations

- `natCard_quadraticExtension` and `star_eq_pow_mersenne`: cardinality $|K| = q^2$ and
  Frobenius identification $\bar{\alpha} = \alpha^q$ in $K = \mathbb{F}_q(\sqrt{3})$.
- `circleGroup` and `natCard_circleGroup`: the cyclic subgroup
  $C = \{\alpha \in K^\times : \alpha \bar{\alpha} = 1\}$ of order $q + 1 = 2^p$.
- `alphaZero` and `orderOf_alphaZeroCircle`: the element $\alpha_0 = 2 + \sqrt{3} \in C$ and the
  claim that $\alpha_0$ generates $C$ (having multiplicative order $2^p$).
- `lucas_lehmer_necessity` and `lucas_lehmer_sufficiency`: both directions of Theorem 1.
- `lucas_lehmer_theorem`: Theorem 1 (`thm:maintheorem`), showing that for $p \ge 3$ prime,
  $q = 2^p - 1$ is prime if and only if $s_{p-2} \equiv 0 \pmod{q}$.
- `mersenne_127_eq`, `mersenne_127_dvd_lucas`, and `mersenne_127_prime`: the decimal expansion
  $M_{127} = 170141183460469231731687303715884105727$, divisibility $M_{127} \mid L_{2^{126}}$,
  and the primality of $M_{127}$.

## Source correspondence

- `Lucas-Lehmer.tex`: equations (102)–(107) and (189)–(194) for
  $M_{127}$, Theorem 1 `thm:maintheorem` (lines 220–228), and its proof (lines 250–362).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_05319

section ForwardDirection

/-- Cardinality of the quadratic extension $K = \mathbb{F}_q(\sqrt{3})$ is $q^2$. -/
theorem natCard_quadraticExtension (q : ℕ) :
    Nat.card (QuadraticAlgebra (ZMod q) 3 0) = q ^ 2 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd 3 0), Nat.card_prod, Nat.card_zmod, sq]

/-- Conjugation $\alpha \mapsto \bar{\alpha}$ on $K = \mathbb{F}_q(\sqrt{3})$ coincides with the
Frobenius automorphism $\alpha \mapsto \alpha^q$ (`Lucas-Lehmer.tex` lines 263–265). -/
theorem star_eq_pow_mersenne {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    [Fact (mersenne p).Prime] (z : QuadraticAlgebra (ZMod (mersenne p)) 3 0) :
    star z = z ^ mersenne p := by
  have hq : (mersenne p).Prime := Fact.out
  have hq_odd : Odd (mersenne p) := mersenne_odd.mpr (by omega)
  have hleg3 : legendreSym (mersenne p) 3 = -1 :=
    legendreSym_mersenne_three hp3 (hp.odd_of_ne_two (by omega))
  have hω_pow : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (mersenne p)) 3 0) ^ mersenne p =
      -QuadraticAlgebra.omega := by
    have hq_split : mersenne p = 2 * (mersenne p / 2) + 1 :=
      (Nat.two_mul_div_two_add_one_of_odd hq_odd).symm
    calc
      (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (mersenne p)) 3 0) ^ mersenne p
        = QuadraticAlgebra.omega ^ (2 * (mersenne p / 2) + 1) := by rw [← hq_split]
      _ = (QuadraticAlgebra.omega ^ 2) ^ (mersenne p / 2) * QuadraticAlgebra.omega := by ring
      _ = (QuadraticAlgebra.C (3 : ZMod (mersenne p))) ^ (mersenne p / 2) *
            QuadraticAlgebra.omega := by
          have hω2 : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (mersenne p)) 3 0) ^ 2 =
              QuadraticAlgebra.C 3 := by
            ext <;> simp [sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
          rw [hω2]
      _ = QuadraticAlgebra.C ((3 : ZMod (mersenne p)) ^ (mersenne p / 2)) *
            QuadraticAlgebra.omega := by
          rw [← QuadraticAlgebra.C_pow]
      _ = QuadraticAlgebra.C ((legendreSym (mersenne p) 3 : ℤ) : ZMod (mersenne p)) *
            QuadraticAlgebra.omega := by
          congr 2
          simpa using (legendreSym.eq_pow (mersenne p) (3 : ℤ)).symm
      _ = -QuadraticAlgebra.omega := by
          rw [hleg3]
          ext <;> simp
  have hz : z = QuadraticAlgebra.C z.re +
      QuadraticAlgebra.C z.im * QuadraticAlgebra.omega := by
    ext <;> simp
  have hchar : CharP (QuadraticAlgebra (ZMod (mersenne p)) 3 0) (mersenne p) :=
    charP_of_injective_algebraMap QuadraticAlgebra.C_injective (mersenne p)
  rw [hz, add_pow_char, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
    ZMod.pow_card, ZMod.pow_card, hω_pow]
  ext <;> simp

/-- The circle group $C = \{\alpha \in K^\times : \alpha \bar{\alpha} = 1\}$ inside
$K^\times$ (`Lucas-Lehmer.tex` lines 266–270). -/
def circleGroup (p : ℕ) :
    Subgroup (QuadraticAlgebra (ZMod (mersenne p)) 3 0)ˣ where
  carrier := {u | (u : QuadraticAlgebra (ZMod (mersenne p)) 3 0) *
    star (u : QuadraticAlgebra (ZMod (mersenne p)) 3 0) = 1}
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, star_mul] at hu hv ⊢
    calc
      (u : QuadraticAlgebra (ZMod (mersenne p)) 3 0) * v * (star ↑v * star ↑u)
        = (u : QuadraticAlgebra (ZMod (mersenne p)) 3 0) *
            ((v : QuadraticAlgebra (ZMod (mersenne p)) 3 0) * star ↑v) * star ↑u := by ring
      _ = (u : QuadraticAlgebra (ZMod (mersenne p)) 3 0) * 1 * star ↑u := by rw [hv]
      _ = 1 := by simpa using hu
  one_mem' := by simp
  inv_mem' {u} hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hmul := congrArg (((u⁻¹ : (QuadraticAlgebra (ZMod (mersenne p)) 3 0)ˣ) :
      QuadraticAlgebra (ZMod (mersenne p)) 3 0) * ·) hu
    rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at hmul
    have hstar_inv : star ((u⁻¹ : (QuadraticAlgebra (ZMod (mersenne p)) 3 0)ˣ) :
        QuadraticAlgebra (ZMod (mersenne p)) 3 0) =
        (u : QuadraticAlgebra (ZMod (mersenne p)) 3 0) := by
      rw [← hmul, star_star]
    rw [hstar_inv, Units.inv_mul]

/-- Membership criterion for the circle group $C$. -/
theorem mem_circleGroup_iff (p : ℕ) (u : (QuadraticAlgebra (ZMod (mersenne p)) 3 0)ˣ) :
    u ∈ circleGroup p ↔
      (u : QuadraticAlgebra (ZMod (mersenne p)) 3 0) *
        star (u : QuadraticAlgebra (ZMod (mersenne p)) 3 0) = 1 := by
  simp [circleGroup, Set.mem_ofPred_eq]

/-- Characterization $C = \{\alpha \in K^\times : \alpha^{q+1} = 1\} = \{\alpha \in K^\times :
\alpha^{2^p} = 1\}$ (`Lucas-Lehmer.tex` lines 268–270). -/
theorem mem_circleGroup_iff_pow_two_pow_eq_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    [Fact (mersenne p).Prime] (u : (QuadraticAlgebra (ZMod (mersenne p)) 3 0)ˣ) :
    u ∈ circleGroup p ↔ u ^ (2 ^ p) = 1 := by
  rw [mem_circleGroup_iff, star_eq_pow_mersenne hp hp3, ← pow_succ', succ_mersenne,
    ← Units.val_pow_eq_pow_val, Units.val_eq_one]

private theorem pow_injective_of_lt_orderOf' {G : Type*} [Group G] {g : G} {a b : ℕ}
    (ha : a < orderOf g) (hb : b < orderOf g) (hab : g ^ a = g ^ b) : a = b := by
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha hab.symm (Nat.le_of_not_ge hle)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hk_lt : k < orderOf g := by omega
  have hmul : g ^ a * 1 = g ^ a * g ^ k := by
    rw [mul_one, ← pow_add, hab]
  have hk1 : g ^ k = 1 := (mul_left_cancel hmul).symm
  have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hk1
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · ring
  · exfalso
    exact Nat.not_lt_of_ge (Nat.le_of_dvd hk_pos hdvd) hk_lt

private theorem natCard_pow_eq_one_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {d : ℕ} (hd : d ∣ Nat.card G) :
    Nat.card {x : G // x ^ d = 1} = d := by
  have instFinG : Fintype G := Fintype.ofFinite G
  set n := Nat.card G with hn_def
  have hn_pos : 0 < n := Nat.card_pos
  obtain ⟨m, hm⟩ := hd
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · simp at hm; omega
    · exact hpos
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hm; omega
    · exact hpos
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = n := orderOf_eq_card_of_forall_mem_zpowers hg
  let enum : Fin n → G := fun k ↦ g ^ k.val
  have henum_inj : Function.Injective enum := by
    intro a b hab
    have ha : a.val < orderOf g := by rw [hord]; exact a.isLt
    have hb : b.val < orderOf g := by rw [hord]; exact b.isLt
    exact Fin.ext (pow_injective_of_lt_orderOf' ha hb hab)
  have henum_surj : Function.Surjective enum := by
    have hcard_fin : Fintype.card (Fin n) = Fintype.card G := by
      rw [Fintype.card_fin, hn_def, Nat.card_eq_fintype_card]
    exact (Fintype.bijective_iff_injective_and_card enum).mpr ⟨henum_inj, hcard_fin⟩ |>.2
  let f : Fin d → {x : G // x ^ d = 1} := fun i ↦
    ⟨g ^ (i.val * m), by
      rw [← pow_mul, mul_assoc, mul_comm m d, ← hm, ← hord, mul_comm i.val (orderOf g),
        pow_mul, pow_orderOf_eq_one, one_pow]⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : g ^ (i.val * m) = g ^ (j.val * m) := congrArg Subtype.val hij
    have hi_lt : i.val * m < orderOf g := by
      rw [hord, hm]
      exact Nat.mul_lt_mul_of_pos_right i.isLt hm_pos
    have hj_lt : j.val * m < orderOf g := by
      rw [hord, hm]
      exact Nat.mul_lt_mul_of_pos_right j.isLt hm_pos
    have heq := pow_injective_of_lt_orderOf' hi_lt hj_lt hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm_pos heq)
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := henum_surj x
    obtain ⟨k', hk'_lt⟩ := k
    have hpow : g ^ (k' * d) = 1 := by
      rw [pow_mul]
      exact hx
    have hdvd : d * m ∣ k' * d := by
      rw [← hm, ← hord]
      exact orderOf_dvd_of_pow_eq_one hpow
    have hk_lt : k' < d * m := by
      rw [← hm]
      exact hk'_lt
    rw [mul_comm d m] at hdvd
    have hm_dvd : m ∣ k' := Nat.dvd_of_mul_dvd_mul_right hd_pos hdvd
    obtain ⟨i, hi_eq⟩ := hm_dvd
    have hi_lt : i < d := by
      have hlt : m * i < d * m := by
        rw [← hi_eq]
        exact hk_lt
      rw [mul_comm] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    refine ⟨⟨i, hi_lt⟩, Subtype.ext ?_⟩
    dsimp only [f, enum]
    rw [mul_comm, ← hi_eq]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm.trans (Nat.card_fin d)

/-- For $q = 2^p - 1$ prime ($p \ge 3$ prime), the circle group $C$ is cyclic of order
$q + 1 = 2^p$ (`Lucas-Lehmer.tex` lines 271–272). -/
theorem natCard_circleGroup {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    [Fact (mersenne p).Prime] :
    Nat.card (circleGroup p) = 2 ^ p := by
  have hnsq3 : ¬ IsSquare (3 : ZMod (mersenne p)) := not_isSquare_three_zmod_mersenne hp hp3
  have hnsq3_fact : Fact (¬ IsSquare (3 : ZMod (mersenne p))) := ⟨hnsq3⟩
  let K := QuadraticAlgebra (ZMod (mersenne p)) 3 0
  have instFinK : Finite K := Finite.of_equiv (ZMod (mersenne p) × ZMod (mersenne p))
    (QuadraticAlgebra.equivProd 3 0).symm
  have hcardK : Nat.card K = (mersenne p) ^ 2 := natCard_quadraticExtension (mersenne p)
  have hcardU : Nat.card Kˣ = (mersenne p) ^ 2 - 1 := by
    rw [Nat.card_units, hcardK]
  have hdvd : 2 ^ p ∣ Nat.card Kˣ := by
    rw [hcardU, ← succ_mersenne p]
    refine ⟨mersenne p - 1, ?_⟩
    have hpos : 1 ≤ mersenne p := mersenne_pos.mpr (by omega)
    zify [hpos, show 1 ≤ mersenne p ^ 2 by nlinarith]
    ring
  let e : circleGroup p ≃ {u : Kˣ // u ^ (2 ^ p) = 1} :=
    Equiv.subtypeEquivRight fun u ↦ mem_circleGroup_iff_pow_two_pow_eq_one hp hp3 u
  rw [Nat.card_congr e, natCard_pow_eq_one_of_isCyclic hdvd]

/-- The element $\alpha_0 = 2 + \sqrt{3}$ in $\mathbb{F}_q(\sqrt{3})$. -/
def alphaZero (q : ℕ) : QuadraticAlgebra (ZMod q) 3 0 :=
  ⟨2, 1⟩

@[simp]
theorem alphaZero_mul_star (q : ℕ) :
    alphaZero q * star (alphaZero q) = 1 := by
  ext <;> simp [alphaZero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num

@[simp]
theorem alphaZero_add_star (q : ℕ) :
    alphaZero q + star (alphaZero q) = 4 := by
  ext <;> simp [alphaZero, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num

/-- $\alpha_0 = 2 + \sqrt{3}$ bundled as a unit in $K^\times$. -/
def alphaZeroUnit (q : ℕ) : (QuadraticAlgebra (ZMod q) 3 0)ˣ where
  val := alphaZero q
  inv := star (alphaZero q)
  val_inv := alphaZero_mul_star q
  inv_val := by rw [mul_comm, alphaZero_mul_star]

/-- $\alpha_0 = 2 + \sqrt{3}$ lies in the circle group $C$ (`Lucas-Lehmer.tex` line 274). -/
def alphaZeroCircle (p : ℕ) : circleGroup p :=
  ⟨alphaZeroUnit (mersenne p), (mem_circleGroup_iff p (alphaZeroUnit (mersenne p))).mpr
    (alphaZero_mul_star (mersenne p))⟩

/-- Claim (`Lucas-Lehmer.tex` lines 279–302): $\alpha_0 = 2 + \sqrt{3}$ is not a square in $C$. -/
theorem not_isSquare_alphaZeroCircle {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    [Fact (mersenne p).Prime] :
    ¬ IsSquare (alphaZeroCircle p) := by
  rintro ⟨c, hc⟩
  have hnsq3 : ¬ IsSquare (3 : ZMod (mersenne p)) := not_isSquare_three_zmod_mersenne hp hp3
  have hnsq3_fact : Fact (¬ IsSquare (3 : ZMod (mersenne p))) := ⟨hnsq3⟩
  let K := QuadraticAlgebra (ZMod (mersenne p)) 3 0
  let z : K := ((c : Kˣ) : K)
  have hz_norm : z * star z = 1 := c.property
  have hz_star_inv : star z = z⁻¹ := eq_inv_of_mul_eq_one_right hz_norm
  have hsq_z : z ^ 2 = alphaZero (mersenne p) := by
    have hval := congrArg (fun x : circleGroup p ↦ ((x : Kˣ) : K)) hc
    simpa [alphaZeroCircle, alphaZeroUnit, sq] using hval.symm
  have hsq_star : (star z) ^ 2 = star (alphaZero (mersenne p)) := by
    rw [← star_pow, hsq_z]
  have hsum_sq : z ^ 2 + star z ^ 2 = QuadraticAlgebra.C (4 : ZMod (mersenne p)) := by
    rw [hsq_z, hsq_star, alphaZero_add_star]
    ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  let b : ZMod (mersenne p) := 2 * z.re
  have hb_eq : z + star z = QuadraticAlgebra.C b := by
    ext
    · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star, QuadraticAlgebra.re_C]
      dsimp [b]
      ring
    · rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_star, QuadraticAlgebra.im_C]
      ring
  have hcheb' : (QuadraticAlgebra.C (b ^ 2 - 2) : K) =
      QuadraticAlgebra.C (4 : ZMod (mersenne p)) := by
    calc
      (QuadraticAlgebra.C (b ^ 2 - 2) : K)
        = (QuadraticAlgebra.C b) ^ 2 - 2 := by
            ext <;> simp [sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      _ = (chebyshevT K).eval (z + star z) := by rw [hb_eq, eval_chebyshevT]
      _ = (chebyshevT K).eval (z + z⁻¹) := by rw [hz_star_inv]
      _ = z ^ 2 + z⁻¹ ^ 2 := chebyshevT_add_inv (c : Kˣ).ne_zero
      _ = z ^ 2 + star z ^ 2 := by rw [← hz_star_inv]
      _ = QuadraticAlgebra.C 4 := hsum_sq
  have hre := congrArg QuadraticAlgebra.re hcheb'
  simp only [QuadraticAlgebra.re_C] at hre
  have hb6 : b ^ 2 = 6 := by linear_combination hre
  exact not_isSquare_six_zmod_mersenne hp hp3 ⟨b, by simpa [sq] using hb6.symm⟩

/-- Claim (`Lucas-Lehmer.tex` line 279): $\alpha_0 = 2 + \sqrt{3}$ has order $2^p = |C|$ and
therefore generates the cyclic group $C$. -/
theorem orderOf_alphaZeroCircle {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    [Fact (mersenne p).Prime] :
    orderOf (alphaZeroCircle p) = 2 ^ p := by
  have hnsq3 : ¬ IsSquare (3 : ZMod (mersenne p)) := not_isSquare_three_zmod_mersenne hp hp3
  have hnsq3_fact : Fact (¬ IsSquare (3 : ZMod (mersenne p))) := ⟨hnsq3⟩
  let K := QuadraticAlgebra (ZMod (mersenne p)) 3 0
  have instFinK : Finite K := Finite.of_equiv (ZMod (mersenne p) × ZMod (mersenne p))
    (QuadraticAlgebra.equivProd 3 0).symm
  have hcardC : Nat.card (circleGroup p) = 2 ^ p := natCard_circleGroup hp hp3
  have hdvd : orderOf (alphaZeroCircle p) ∣ 2 ^ p := hcardC ▸ orderOf_dvd_natCard _
  obtain ⟨k, hk_le, hord_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  suffices k = p by simpa [this] using hord_eq
  by_contra hne
  have hk_lt : k < p := lt_of_le_of_ne hk_le hne
  have hpow_half : alphaZeroCircle p ^ (2 ^ (p - 1)) = 1 := by
    have hdvd_half : 2 ^ k ∣ 2 ^ (p - 1) := Nat.pow_dvd_pow 2 (Nat.le_pred_of_lt hk_lt)
    rw [← hord_eq] at hdvd_half
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd_half
  have hcyc : IsCyclic (circleGroup p) := Subgroup.isCyclic (circleGroup p)
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hg_ord : orderOf g = 2 ^ p := hcardC ▸ orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = alphaZeroCircle p := by
    obtain ⟨z, hz⟩ := hg (alphaZeroCircle p)
    dsimp only at hz
    refine ⟨(z % (2 ^ p : ℤ)).toNat, ?_⟩
    have hz_mod : g ^ (z % (2 ^ p : ℤ)) = g ^ z := by
      have hper : g ^ (2 ^ p : ℤ) = 1 := by
        have hnat : g ^ (2 ^ p) = 1 := hg_ord ▸ pow_orderOf_eq_one g
        exact_mod_cast hnat
      conv_rhs => rw [← Int.emod_add_mul_ediv z (2 ^ p), zpow_add, zpow_mul, hper, one_zpow,
        mul_one]
    have hnonneg : 0 ≤ z % (2 ^ p : ℤ) := Int.emod_nonneg _ (by positivity)
    rw [← hz, ← hz_mod, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
  have hgm_half : g ^ (m * 2 ^ (p - 1)) = 1 := by
    rw [pow_mul, hm, hpow_half]
  have hdvd_m : 2 ^ p ∣ m * 2 ^ (p - 1) := by
    rw [← hg_ord]
    exact orderOf_dvd_of_pow_eq_one hgm_half
  have hp_split : 2 ^ p = 2 * 2 ^ (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hp_split] at hdvd_m
  have htwo_dvd : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos _) hdvd_m
  obtain ⟨r, rfl⟩ := htwo_dvd
  apply not_isSquare_alphaZeroCircle hp hp3
  refine ⟨g ^ r, ?_⟩
  rw [← hm, two_mul, pow_add]

/-- Necessity direction ($\Rightarrow$) of Theorem 1 (`Lucas-Lehmer.tex` lines 251–325):
for $p \ge 3$ prime, if $q = 2^p - 1$ is prime, then $s_{p-2} \equiv 0 \pmod{q}$. -/
theorem lucas_lehmer_necessity {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq_prime : (mersenne p).Prime) :
    lucasLehmerSeq (p - 2) ≡ 0 [ZMOD (mersenne p)] := by
  have hq_fact : Fact (mersenne p).Prime := ⟨hq_prime⟩
  have hnsq3 : ¬ IsSquare (3 : ZMod (mersenne p)) := not_isSquare_three_zmod_mersenne hp hp3
  have hnsq3_fact : Fact (¬ IsSquare (3 : ZMod (mersenne p))) := ⟨hnsq3⟩
  let K := QuadraticAlgebra (ZMod (mersenne p)) 3 0
  have hord := orderOf_alphaZeroCircle hp hp3
  have hpow_2p : alphaZero (mersenne p) ^ (2 ^ p) = 1 := by
    have h1 : alphaZeroCircle p ^ (2 ^ p) = 1 := hord ▸ pow_orderOf_eq_one _
    exact congrArg (fun x : circleGroup p ↦ ((x : Kˣ) : K)) h1
  have hpow_half_ne : alphaZero (mersenne p) ^ (2 ^ (p - 1)) ≠ 1 := by
    intro h1
    have h1' : alphaZeroCircle p ^ (2 ^ (p - 1)) = 1 :=
      Subtype.ext (Units.ext h1)
    have hdvd : 2 ^ p ∣ 2 ^ (p - 1) := hord ▸ orderOf_dvd_of_pow_eq_one h1'
    have hle : 2 ^ p ≤ 2 ^ (p - 1) := Nat.le_of_dvd (Nat.two_pow_pos _) hdvd
    have hlt : 2 ^ (p - 1) < 2 ^ p := Nat.pow_lt_pow_right one_lt_two (by omega)
    omega
  have hpow_half_sq : (alphaZero (mersenne p) ^ (2 ^ (p - 1))) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, show p - 1 + 1 = p by omega, hpow_2p]
  have hpow_half : alphaZero (mersenne p) ^ (2 ^ (p - 1)) = -1 := by
    rcases sq_eq_one_iff.mp hpow_half_sq with h1 | hneg1
    · exact absurd h1 hpow_half_ne
    · exact hneg1
  have hα_inv : alphaZero (mersenne p) + (alphaZero (mersenne p))⁻¹ = 4 := by
    have hinv : (alphaZero (mersenne p))⁻¹ = star (alphaZero (mersenne p)) :=
      inv_eq_of_mul_eq_one_right (alphaZero_mul_star (mersenne p))
    rw [hinv, alphaZero_add_star]
  have hiter_pred :
      ((fun x : K ↦ (chebyshevT K).eval x)^[p - 1]) 4 = -2 := by
    rw [iterate_chebyshevT_four hα_inv (p - 1), hpow_half]
    norm_num
  have hiter_prev :
      ((fun x : K ↦ (chebyshevT K).eval x)^[p - 2]) 4 = 0 := by
    have hp_step : p - 1 = (p - 2) + 1 := by omega
    rw [hp_step, Function.iterate_succ_apply'] at hiter_pred
    exact (chebyshevT_eq_neg_two_iff _).mp hiter_pred
  rw [← intCast_lucasLehmerSeq_eq_iterate (p - 2)] at hiter_prev
  have hzero_zmod : (lucasLehmerSeq (p - 2) : ZMod (mersenne p)) = 0 := by
    have hre := congrArg QuadraticAlgebra.re hiter_prev
    rw [QuadraticAlgebra.re_intCast] at hre
    exact hre
  rw [Int.modEq_zero_iff_dvd]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero_zmod

end ForwardDirection

section BackwardDirection

private theorem orderOf_unit_eq_two_pow_of_iterate_eq_zero {F : Type*} [Field F]
    (hchar2 : (2 : F) ≠ 0) {p : ℕ} (hp3 : 3 ≤ p) (u : Fˣ)
    (hu_add : (u : F) + (u : F)⁻¹ = 4)
    (hiter : ((fun x : F ↦ (chebyshevT F).eval x)^[p - 2]) 4 = 0) :
    orderOf u = 2 ^ p := by
  have hiter1 : ((fun x : F ↦ (chebyshevT F).eval x)^[p - 1]) 4 = -2 := by
    rw [show p - 1 = (p - 2) + 1 by omega, Function.iterate_succ_apply', hiter, eval_chebyshevT]
    norm_num
  have hiter2 : ((fun x : F ↦ (chebyshevT F).eval x)^[p]) 4 = 2 := by
    rw [show p = (p - 1) + 1 by omega, Function.iterate_succ_apply', hiter1, eval_chebyshevT]
    norm_num
  have h2p_eq : (u : F) ^ (2 ^ p) + ((u : F) ^ (2 ^ p))⁻¹ = 2 := by
    rw [← iterate_chebyshevT_four hu_add p, hiter2]
  have h2p : u ^ (2 ^ p) = 1 := by
    have h1 := (add_inv_eq_two_iff (pow_ne_zero _ u.ne_zero)).mp h2p_eq
    exact Units.ext h1
  have hhalf_eq : (u : F) ^ (2 ^ (p - 1)) + ((u : F) ^ (2 ^ (p - 1)))⁻¹ = -2 := by
    rw [← iterate_chebyshevT_four hu_add (p - 1), hiter1]
  have hhalf_ne : u ^ (2 ^ (p - 1)) ≠ 1 := by
    intro h1
    have h1' : (u : F) ^ (2 ^ (p - 1)) = 1 := congrArg Units.val h1
    rw [h1', inv_one] at hhalf_eq
    have hfour : (4 : F) = 0 := by linear_combination hhalf_eq
    have htwo_sq : (2 : F) ^ 2 = 0 := by linear_combination hfour
    exact hchar2 (sq_eq_zero_iff.mp htwo_sq)
  have hp_split : p = (p - 1) + 1 := by omega
  rw [hp_split] at h2p ⊢
  exact orderOf_eq_prime_pow hhalf_ne h2p

private theorem prime_divisor_sq_gt_mersenne {p ℓ : ℕ} (hp3 : 3 ≤ p) (hℓ : ℓ.Prime)
    (hℓ_dvd : ℓ ∣ mersenne p)
    (hres : lucasLehmerSeq (p - 2) ≡ 0 [ZMOD (mersenne p)]) :
    mersenne p < ℓ ^ 2 := by
  have hℓ_fact : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_ne2 : ℓ ≠ 2 := by
    intro hℓ2
    have hodd : Odd (mersenne p) := mersenne_odd.mpr (by omega)
    exact hodd.not_two_dvd_nat (hℓ2 ▸ hℓ_dvd)
  have htwo_ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have hd : ℓ ∣ 2 := by
      have : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
      rwa [ZMod.natCast_eq_zero_iff] at this
    exact hℓ_ne2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hℓ.ne_one)
  have hdvd_seq : (ℓ : ℤ) ∣ lucasLehmerSeq (p - 2) :=
    dvd_trans (Int.ofNat_dvd.mpr hℓ_dvd) (Int.modEq_zero_iff_dvd.mp hres)
  have hseq_zero : (lucasLehmerSeq (p - 2) : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_seq
  have hdvd_sq_sub_one : 2 ^ p ∣ ℓ ^ 2 - 1 := by
    by_cases hsq3 : IsSquare (3 : ZMod ℓ)
    · obtain ⟨r, hr⟩ := hsq3
      have hr2 : r ^ 2 = 3 := by simpa [sq] using hr.symm
      have hprod : (2 + r) * (2 - r) = 1 := by
        calc
          (2 + r) * (2 - r) = 4 - r ^ 2 := by ring
          _ = 1 := by rw [hr2]; norm_num
      let u : (ZMod ℓ)ˣ := ⟨2 + r, 2 - r, hprod, by rw [mul_comm, hprod]⟩
      have hu_add : (u : ZMod ℓ) + (u : ZMod ℓ)⁻¹ = 4 := by
        have hinv : (u : ZMod ℓ)⁻¹ = 2 - r := inv_eq_of_mul_eq_one_right hprod
        change (2 + r) + (2 + r)⁻¹ = 4
        rw [hinv]
        ring
      have hiter : ((fun x : ZMod ℓ ↦ (chebyshevT (ZMod ℓ)).eval x)^[p - 2]) 4 = 0 := by
        rw [← intCast_lucasLehmerSeq_eq_iterate (p - 2), hseq_zero]
      have hord := orderOf_unit_eq_two_pow_of_iterate_eq_zero htwo_ne hp3 u hu_add hiter
      have hdvd_pred : 2 ^ p ∣ ℓ - 1 := by
        have hcard : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
          rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
        rw [← hcard, ← hord]
        exact orderOf_dvd_natCard u
      have hpred_dvd : ℓ - 1 ∣ ℓ ^ 2 - 1 := by
        refine ⟨ℓ + 1, ?_⟩
        have h1 : 1 ≤ ℓ := hℓ.one_lt.le
        zify [h1, show 1 ≤ ℓ ^ 2 by nlinarith]
        ring
      exact dvd_trans hdvd_pred hpred_dvd
    · have hnsq3_fact : Fact (¬ IsSquare (3 : ZMod ℓ)) := ⟨hsq3⟩
      let K := QuadraticAlgebra (ZMod ℓ) 3 0
      have instFinK : Finite K := Finite.of_equiv (ZMod ℓ × ZMod ℓ)
        (QuadraticAlgebra.equivProd 3 0).symm
      have htwoK : (2 : K) ≠ 0 := by
        intro h
        have hre := congrArg QuadraticAlgebra.re h
        rw [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_zero] at hre
        exact htwo_ne hre
      let u : Kˣ := alphaZeroUnit ℓ
      have hu_add : (u : K) + (u : K)⁻¹ = 4 := by
        change alphaZero ℓ + (alphaZero ℓ)⁻¹ = 4
        have hinv : (alphaZero ℓ)⁻¹ = star (alphaZero ℓ) :=
          inv_eq_of_mul_eq_one_right (alphaZero_mul_star ℓ)
        rw [hinv, alphaZero_add_star]
      have hzeroK : (lucasLehmerSeq (p - 2) : K) = 0 := by
        ext
        · rw [QuadraticAlgebra.re_intCast, hseq_zero, QuadraticAlgebra.re_zero]
        · rw [QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_zero]
      have hiter : ((fun x : K ↦ (chebyshevT K).eval x)^[p - 2]) 4 = 0 := by
        rw [← intCast_lucasLehmerSeq_eq_iterate (p - 2), hzeroK]
      have hord := orderOf_unit_eq_two_pow_of_iterate_eq_zero htwoK hp3 u hu_add hiter
      have hcardU : Nat.card Kˣ = ℓ ^ 2 - 1 := by
        rw [Nat.card_units, natCard_quadraticExtension ℓ]
      rw [← hcardU, ← hord]
      exact orderOf_dvd_natCard u
  have hℓ2_pos : 0 < ℓ ^ 2 - 1 := by
    have h2 : 2 ≤ ℓ := hℓ.two_le
    have h4 : 4 ≤ ℓ ^ 2 := by nlinarith
    omega
  have hle : 2 ^ p ≤ ℓ ^ 2 - 1 := Nat.le_of_dvd hℓ2_pos hdvd_sq_sub_one
  dsimp [mersenne]
  omega

/-- Sufficiency direction ($\Leftarrow$) of Theorem 1 (`Lucas-Lehmer.tex` lines 329–361):
for $p \ge 3$ prime, if $s_{p-2} \equiv 0 \pmod{2^p - 1}$, then $q = 2^p - 1$ is prime. -/
theorem lucas_lehmer_sufficiency {p : ℕ} (hp3 : 3 ≤ p)
    (hres : lucasLehmerSeq (p - 2) ≡ 0 [ZMOD (mersenne p)]) :
    (mersenne p).Prime := by
  have hMp_gt1 : 1 < mersenne p := one_lt_mersenne.mpr (by omega)
  by_contra hnot_prime
  have hsq_le : (mersenne p).minFac ^ 2 ≤ mersenne p :=
    Nat.minFac_sq_le_self hMp_gt1.le hnot_prime
  have hmin_prime : (mersenne p).minFac.Prime := Nat.minFac_prime hMp_gt1.ne'
  have hmin_dvd : (mersenne p).minFac ∣ mersenne p := Nat.minFac_dvd (mersenne p)
  have hgt := prime_divisor_sq_gt_mersenne hp3 hmin_prime hmin_dvd hres
  omega

end BackwardDirection

/-- Theorem 1 (`thm:maintheorem`, `Lucas-Lehmer.tex` lines 220–228): for $p \ge 3$ prime,
$q = 2^p - 1$ is prime if and only if $s_{p-2} \equiv 0 \pmod{q}$. -/
theorem lucas_lehmer_theorem {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (mersenne p).Prime ↔ lucasLehmerSeq (p - 2) ≡ 0 [ZMOD (mersenne p)] :=
  ⟨lucas_lehmer_necessity hp hp3, lucas_lehmer_sufficiency hp3⟩

/-- Equivalence between the paper's congruence $s_{p-2} \equiv 0 \pmod{2^p - 1}$ and Mathlib's
`LucasLehmer.LucasLehmerTest p` for $p \ge 2$. -/
theorem lucas_lehmer_seq_modEq_iff_test {p : ℕ} (hp : 2 ≤ p) :
    lucasLehmerSeq (p - 2) ≡ 0 [ZMOD (mersenne p)] ↔ LucasLehmer.LucasLehmerTest p := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
  have hcomm : 2 + p' = p' + 2 := by ring
  rw [lucasLehmerSeq_eq_mathlib, Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    LucasLehmer.LucasLehmerTest, LucasLehmer.lucasLehmerResidue, hcomm,
    show p' + 2 - 2 = p' by omega]
  dsimp [mersenne]
  rw [LucasLehmer.sZMod_eq_s]
  exact Iff.rfl

/-- Explicit decimal expansion of $M_{127} = 2^{127} - 1$ (`Lucas-Lehmer.tex` line 105). -/
theorem mersenne_127_eq :
    mersenne 127 = 170141183460469231731687303715884105727 := by
  norm_num [mersenne]

/-- Primality of $M_{127} = 2^{127} - 1$ (`Lucas-Lehmer.tex` line 102) proved via Theorem 1. -/
theorem mersenne_127_prime : (mersenne 127).Prime := by
  rw [lucas_lehmer_theorem (by decide) (by decide), lucas_lehmer_seq_modEq_iff_test (by decide)]
  norm_num

private def step1 (q x : ℕ) : ℕ :=
  (x ^ 2 + (q - 2)) % q

private def step5 (q x : ℕ) : ℕ :=
  step1 q (step1 q (step1 q (step1 q (step1 q x))))

private def step25 (q x : ℕ) : ℕ :=
  step5 q (step5 q (step5 q (step5 q (step5 q x))))

private def step125 (q x : ℕ) : ℕ :=
  step25 q (step25 q (step25 q (step25 q (step25 q x))))

private theorem step125_eq_iterate (q x : ℕ) : step125 q x = (step1 q)^[125] x :=
  rfl

private theorem two_le_lucas_two_pow_succ (k : ℕ) : 2 ≤ lucasTwoPow (k + 1) := by
  rw [lucasTwoPow_def]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hpos
  have hidx : 2 ^ (k + 1) = 2 * r + 2 := by omega
  rw [hidx, lucas_add_two]
  have h1 : 1 ≤ lucas (2 * r) := by
    induction (2 * r) using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more m ih1 ih2 => rw [lucas_add_two]; omega
  have h2 : 1 ≤ lucas (2 * r + 1) := by
    induction (2 * r + 1) using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more m ih1 ih2 => rw [lucas_add_two]; omega
  omega

private theorem lucasTwoPowMod_cast_eq (i : ℕ) :
    ((step1 (mersenne 127))^[i] (3 % mersenne 127) : ZMod (mersenne 127)) =
      (lucasTwoPow (i + 1) : ZMod (mersenne 127)) := by
  have h2le : 2 ≤ mersenne 127 := by decide
  induction i with
  | zero =>
    simp
  | succ k ih =>
    have hrec := lucasTwoPow_succ (k := k + 1) (by omega)
    have hpos : 2 ≤ lucasTwoPow (k + 1) := two_le_lucas_two_pow_succ k
    have hge2 : 2 ≤ lucasTwoPow (k + 1) ^ 2 := by nlinarith
    rw [Function.iterate_succ_apply', step1, ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow, ih,
      hrec]
    zify [h2le, hge2]
    have hzero : ((mersenne 127 : ℕ) : ZMod (mersenne 127)) = 0 :=
      ZMod.natCast_self (mersenne 127)
    calc
      (lucasTwoPow (k + 1) : ZMod (mersenne 127)) ^ 2 +
          (((mersenne 127 : ℕ) : ZMod (mersenne 127)) - 2)
        = (lucasTwoPow (k + 1) : ZMod (mersenne 127)) ^ 2 + (0 - 2) := by rw [hzero]
      _ = (lucasTwoPow (k + 1) : ZMod (mersenne 127)) ^ 2 - 2 := by ring

/-- Divisibility $M_{127} \mid L_{2^{126}}$ (`Lucas-Lehmer.tex` line 189), verified via Lucas's
squaring recurrence $r_1 = 3$, $r_{k+1} = r_k^2 - 2$ modulo $M_{127}$. -/
theorem mersenne_127_dvd_lucas : mersenne 127 ∣ lucas (2 ^ 126) := by
  have hstep_zero : step125 (mersenne 127) (3 % mersenne 127) = 0 := by
    rw [mersenne_127_eq]
    set q : ℕ := 170141183460469231731687303715884105727
    have h0 : 3 % q = 3 := by norm_num
    have h1 : step5 q 3 = 23725150497407 := by norm_num [step5, step1]
    have h2 : step5 q 23725150497407 = 119093374737774941856311333667076322210 := by
      norm_num [step5, step1]
    have h3 : step5 q 119093374737774941856311333667076322210 =
        164462686858043602650488756134115824638 := by norm_num [step5, step1]
    have h4 : step5 q 164462686858043602650488756134115824638 =
        9320123375521017743215132617828467136 := by norm_num [step5, step1]
    have h5 : step5 q 9320123375521017743215132617828467136 =
        82121902918870856653936242605472269888 := by norm_num [step5, step1]
    have h6 : step5 q 82121902918870856653936242605472269888 =
        43171721832551278254638043673147495491 := by norm_num [step5, step1]
    have h7 : step5 q 43171721832551278254638043673147495491 =
        165918783497540146505902295190755815560 := by norm_num [step5, step1]
    have h8 : step5 q 165918783497540146505902295190755815560 =
        66519465706354475419935862853103136132 := by norm_num [step5, step1]
    have h9 : step5 q 66519465706354475419935862853103136132 =
        24912709475342851678859307380891791587 := by norm_num [step5, step1]
    have h10 : step5 q 24912709475342851678859307380891791587 =
        140175717371215234226268728991116494852 := by norm_num [step5, step1]
    have h11 : step5 q 140175717371215234226268728991116494852 =
        119044929556924189030017245484688000393 := by norm_num [step5, step1]
    have h12 : step5 q 119044929556924189030017245484688000393 =
        136924549966731254452885658248065130803 := by norm_num [step5, step1]
    have h13 : step5 q 136924549966731254452885658248065130803 =
        122233421262958390824941663077635533451 := by norm_num [step5, step1]
    have h14 : step5 q 122233421262958390824941663077635533451 =
        34804288874322011893218855937535317814 := by norm_num [step5, step1]
    have h15 : step5 q 34804288874322011893218855937535317814 =
        71154828107617135018038625224792966004 := by norm_num [step5, step1]
    have h16 : step5 q 71154828107617135018038625224792966004 =
        150619200357718747253118971809113683675 := by norm_num [step5, step1]
    have h17 : step5 q 150619200357718747253118971809113683675 =
        17921610763729560233094790604272715663 := by norm_num [step5, step1]
    have h18 : step5 q 17921610763729560233094790604272715663 =
        63370195396147061974924804066878553725 := by norm_num [step5, step1]
    have h19 : step5 q 63370195396147061974924804066878553725 =
        92338864582807584841041437627767042995 := by norm_num [step5, step1]
    have h20 : step5 q 92338864582807584841041437627767042995 =
        44609210840945091231379018542524959532 := by norm_num [step5, step1]
    have h21 : step5 q 44609210840945091231379018542524959532 =
        18338616731259605472257255911112290769 := by norm_num [step5, step1]
    have h22 : step5 q 18338616731259605472257255911112290769 =
        120802788244323493108606092801223499113 := by norm_num [step5, step1]
    have h23 : step5 q 120802788244323493108606092801223499113 =
        104236566750083417699013715535172075479 := by norm_num [step5, step1]
    have h24 : step5 q 104236566750083417699013715535172075479 =
        123276973645062021155467826835733680350 := by norm_num [step5, step1]
    have h25 : step5 q 123276973645062021155467826835733680350 = 0 := by norm_num [step5, step1]
    dsimp only [step125, step25]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25]
  have hiter_zero : ((step1 (mersenne 127))^[125]) (3 % mersenne 127) = 0 := by
    rw [← step125_eq_iterate]
    exact hstep_zero
  generalize hn : (125 : ℕ) = n at hiter_zero ⊢
  have hcast := lucasTwoPowMod_cast_eq n
  rw [hiter_zero, Nat.cast_zero] at hcast
  rw [lucasTwoPow_def] at hcast
  generalize he : (2 ^ (n + 1) : ℕ) = e at hcast
  have he_eq : e = 2 ^ 126 := by
    rw [← he, ← hn]
  rw [← he_eq]
  exact (ZMod.natCast_eq_zero_iff (lucas e) (mersenne 127)).mp hcast.symm

end Papers.arxiv_2608_05319
