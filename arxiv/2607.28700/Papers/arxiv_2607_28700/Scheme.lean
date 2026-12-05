module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "Bridging
   the Gap Between PHE and FHE: A Performance and Trade-off Analysis of The Somewhat Homomorphic
   BGN Cryptosystem", arXiv:2607.28700, https://arxiv.org/abs/2607.28700. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28700.Pairing

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# The Boneh–Goh–Nissim (BGN) Somewhat Homomorphic Cryptosystem (`arXiv:2607.28700`, §§2–3)

This module formalizes the complete Boneh–Goh–Nissim (BGN) cryptosystem presented in Sections
2.1–2.4 (Equations (1)–(14)) and Section 3 (Snippet 1, `main.tex:161-317`) of `arXiv:2607.28700`,
instantiated directly on the supersingular curve `E(𝔽_p) : y² = x³ + x` and the modified Weil
pairing `ê : E(𝔽_p)[n] × E(𝔽_p)[n] → μ_n(𝔽_{p²})`.

## Main definitions

* `Papers.arxiv_2607_28700.BGNKey`: a complete BGN key pair (`q₁, q₂, l, p, G, r₀`) satisfying
  all Section 2.1 key-generation constraints.
* `Papers.arxiv_2607_28700.BGNKey.encrypt₁` and `BGNKey.encryptT`: Layer-1 (`𝔾₁ = E(𝔽_p)`) and
  Layer-2 (`𝔾_T = μ_n(𝔽_{p²})`) ciphertexts (Equations (5), (10)).
* `Papers.arxiv_2607_28700.BGNKey.decrypt₁` and `BGNKey.decryptT`: two-tiered bounded discrete
  logarithm decryption over `[0, q₂)` (Section 2.4, Equations (12)–(14)).
* `Papers.arxiv_2607_28700.BGNCiphertext`: unified two-tiered ciphertext type supporting
  unlimited additions, scalar multiplications, cross-layer additions, and a single-multiplication
  depth guardrail (`mul` returns `none` on Layer-2 inputs, Section 3, `main.tex:264-316`).

## Main results

* `BGNKey.addOrderOf_h`: `h = (q₂ * r₀) • G` has exact order `q₁` (Equation (4), `main.tex:183`).
* `BGNKey.encrypt₁_add`, `BGNKey.encrypt₁_zsmul`: Layer-1 additive and scalar homomorphisms
  (Equations (6)–(7), `main.tex:198-203`).
* `BGNKey.pairing_encrypt₁_expand`, `BGNKey.pairing_encrypt₁`: Layer-2 bilinear pairing
  multiplication with explicit combined blinding scalar (Equations (9)–(10), `main.tex:215-220`).
* `BGNKey.encryptT_mul`, `BGNKey.encryptT_prod`, `BGNKey.cross_add_encrypt`: unbounded Layer-2
  and cross-layer homomorphic aggregation (Equation (11), `main.tex:226, 269`).
* `BGNKey.decrypt₁_encrypt₁`, `BGNKey.decryptT_encryptT`, `BGNKey.decryptT_pairing`: exact
  two-tiered decryption correctness for all messages in `[0, q₂)` (Equations (12)–(14)).
* `exists_bgnKey_of_params`, `nonempty_bgnKey_59`, `nonempty_bgnKey_947`: unconditional
  non-degenerate existence and concrete ground witnesses (`p = 59` and `p = 947`).
-/

public section

namespace Papers.arxiv_2607_28700

/-- A valid BGN key pair satisfying all Section 2.1 constraints (`main.tex:161-186`): distinct odd
primes `q₁, q₂`, cofactor `l > 0` divisible by `4`, prime modulus `p = q₁ * q₂ * l - 1`,
a base generator `G ∈ E(𝔽_p)` of exact order `n = q₁ * q₂`, and blinding scalar `r₀ ∈ [2, n - 1]`
coprime to `n`. The public key is `(bgnCurve (ZMod p), G, n, h, l)` and the private key is
`(q₁, q₂)`. -/
@[ext]
structure BGNKey (p : ℕ) [Fact p.Prime] where
  /-- First secret odd prime factor `q₁` (Equation (1)). -/
  q₁ : ℕ
  /-- Second secret odd prime factor `q₂` (Equation (1)). -/
  q₂ : ℕ
  /-- Positive cofactor `l` divisible by `4` (Equation (2)). -/
  l : ℕ
  /-- Primality of `q₁`. -/
  hq₁ : q₁.Prime
  /-- Primality of `q₂`. -/
  hq₂ : q₂.Prime
  /-- `q₁` is an odd prime. -/
  hq₁_odd : q₁ ≠ 2
  /-- `q₂` is an odd prime. -/
  hq₂_odd : q₂ ≠ 2
  /-- `q₁` and `q₂` are distinct. -/
  hq_ne : q₁ ≠ q₂
  /-- Positivity of cofactor `l`. -/
  hl_pos : 0 < l
  /-- `4 ∣ l`, ensuring `p ≡ 3 (mod 4)`. -/
  h4l : 4 ∣ l
  /-- Field characteristic relation `p = q₁ * q₂ * l - 1` (Equation (2)). -/
  hp_eq : p = q₁ * q₂ * l - 1
  /-- Base generator point `G ∈ E(𝔽_p)` (Step 4). -/
  G : (bgnCurve (ZMod p)).toAffine.Point
  /-- Exact additive order `addOrderOf G = q₁ * q₂` (Step 4). -/
  hG_ord : addOrderOf G = q₁ * q₂
  /-- Blinding scalar `r₀ ∈ [2, n - 1]` coprime to `n` (Step 5). -/
  r₀ : ℕ
  /-- Lower bound `2 ≤ r₀` (Step 5). -/
  hr₀_ge : 2 ≤ r₀
  /-- Upper bound `r₀ < q₁ * q₂` (Step 5). -/
  hr₀_lt : r₀ < q₁ * q₂
  /-- Coprimality `gcd(r₀, q₁ * q₂) = 1` (Step 5). -/
  hr₀_coprime : r₀.Coprime (q₁ * q₂)

namespace BGNKey

variable {p : ℕ} [Fact p.Prime] (key : BGNKey p)

/-- The composite RSA-like modulus `n = q₁ * q₂` (Equation (1), `main.tex:166`). -/
@[expose]
def n : ℕ :=
  key.q₁ * key.q₂

/-- `p + 1 = n * l` (Equations (2)–(3), `main.tex:170, 177`). -/
theorem p_add_one_eq : p + 1 = key.n * key.l :=
  (mod_four_eq_three_of_bgn_params key.hq₁ key.hq₂ key.hl_pos key.h4l key.hp_eq).1

/-- `p ≡ 3 (mod 4)` (Equation (2), `main.tex:172`). -/
theorem p_mod_four (key : BGNKey p) : p % 4 = 3 :=
  (mod_four_eq_three_of_bgn_params key.hq₁ key.hq₂ key.hl_pos key.h4l key.hp_eq).2

/-- `n` is odd (product of two odd primes). -/
theorem n_odd : Odd key.n := by
  have h1 : Odd key.q₁ := key.hq₁.odd_of_ne_two key.hq₁_odd
  have h2 : Odd key.q₂ := key.hq₂.odd_of_ne_two key.hq₂_odd
  exact h1.mul h2

/-- `n` is positive. -/
theorem n_pos : 0 < key.n :=
  Nat.mul_pos key.hq₁.pos key.hq₂.pos

/-- `n` is coprime to `p` (since `p + 1 = n * l`). -/
theorem n_coprime_p : key.n.Coprime p := by
  have hp1 := key.p_add_one_eq
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one ?_
  have hd1 : Nat.gcd key.n p ∣ p + 1 := by
    rw [hp1]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left key.n p) key.l
  have hd2 : Nat.gcd key.n p ∣ p := Nat.gcd_dvd_right key.n p
  exact (Nat.dvd_add_right hd2).mp hd1

/-- The public blinding point `u = r₀ • G` (Step 5, `main.tex:179`). -/
def u : (bgnCurve (ZMod p)).toAffine.Point :=
  key.r₀ • key.G

/-- The structural public key component `h = q₂ • u = (q₂ * r₀) • G`
(Equation (4), `main.tex:181`). -/
def h : (bgnCurve (ZMod p)).toAffine.Point :=
  key.q₂ • key.u

/-- Equation (4) (`main.tex:181`): `h = (q₂ * r₀) • G`. -/
theorem h_eq : key.h = (key.q₂ * key.r₀) • key.G := by
  simp [h, u, mul_smul]

/-- The public blinding point `u = r₀ • G` has exact order `n`. -/
theorem addOrderOf_u : addOrderOf key.u = key.n := by
  have hr₀_ne : key.r₀ ≠ 0 := by have := key.hr₀_ge; omega
  rw [u, addOrderOf_nsmul' key.G hr₀_ne, key.hG_ord, n]
  rw [Nat.gcd_comm, key.hr₀_coprime.gcd_eq_one, Nat.div_one]

/-- Section 2.1 (`main.tex:183`): `n • u = 0`. -/
theorem n_nsmul_u : key.n • key.u = 0 := by
  rw [← key.addOrderOf_u]
  exact addOrderOf_nsmul_eq_zero key.u

/-- Section 2.1 (`main.tex:183`): `q₁ • h = 0`. -/
theorem q₁_nsmul_h : key.q₁ • key.h = 0 := by
  rw [h, ← mul_smul]
  exact key.n_nsmul_u

/-- Integer-scalar form of `q₁ • h = 0`. -/
theorem q₁_zsmul_h : (key.q₁ : ℤ) • key.h = 0 := by
  simpa using key.q₁_nsmul_h

/-- Section 2.1 (`main.tex:183`): `h` possesses exact additive order `q₁`. -/
theorem addOrderOf_h : addOrderOf key.h = key.q₁ := by
  rw [h, addOrderOf_nsmul' key.u key.hq₂.ne_zero, key.addOrderOf_u]
  change (key.q₁ * key.q₂) / (key.q₁ * key.q₂).gcd key.q₂ = key.q₁
  rw [Nat.gcd_eq_right (dvd_mul_left key.q₂ key.q₁), Nat.mul_div_cancel _ key.hq₂.pos]

/-- `n • G = 0`, so `G` lies in `E(𝔽_p)[n]`. -/
theorem n_zsmul_G : (key.n : ℤ) • key.G = 0 := by
  have h1 : key.n • key.G = 0 := by
    change (key.q₁ * key.q₂) • key.G = 0
    rw [← key.hG_ord]
    exact addOrderOf_nsmul_eq_zero key.G
  simpa using h1

/-- `n • h = 0`, so `h` lies in `E(𝔽_p)[n]`. -/
theorem n_zsmul_h : (key.n : ℤ) • key.h = 0 := by
  have h1 : key.n • key.h = 0 := by
    change (key.q₁ * key.q₂) • key.h = 0
    rw [mul_comm, mul_smul, key.q₁_nsmul_h, smul_zero]
  simpa using h1

/-- The `n`-torsion subgroup `E(𝔽_p)[n]` supporting Layer-1 BGN ciphertexts. -/
abbrev TorsionG1 :=
  AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (key.n : ℤ)

/-- `G` viewed as an element of `E(𝔽_p)[n]`. -/
def GTorsion : key.TorsionG1 :=
  ⟨key.G, key.n_zsmul_G⟩

/-- `h` viewed as an element of `E(𝔽_p)[n]`. -/
def hTorsion : key.TorsionG1 :=
  ⟨key.h, key.n_zsmul_h⟩

/-- Coercion of `GTorsion` back to `E(𝔽_p)` equals `G`. -/
@[simp]
theorem coe_GTorsion : (key.GTorsion : (bgnCurve (ZMod p)).toAffine.Point) = key.G := by
  rfl

/-- Coercion of `hTorsion` back to `E(𝔽_p)` equals `h`. -/
@[simp]
theorem coe_hTorsion : (key.hTorsion : (bgnCurve (ZMod p)).toAffine.Point) = key.h := by
  rfl

/-- `hTorsion = (q₂ * r₀) • GTorsion` inside `E(𝔽_p)[n]`. -/
theorem hTorsion_eq : key.hTorsion = (key.q₂ * key.r₀) • key.GTorsion := by
  apply Subtype.ext
  exact key.h_eq

/-- Section 2.4.1 (`main.tex:248`): the Layer-1 decryption base point `P = q₁ • G`. -/
def decBase₁ : (bgnCurve (ZMod p)).toAffine.Point :=
  key.q₁ • key.G

/-- Section 2.4.1 (`main.tex:248`): `P = q₁ • G` has exact additive order `q₂`. -/
theorem addOrderOf_decBase₁ : addOrderOf key.decBase₁ = key.q₂ := by
  rw [decBase₁, addOrderOf_nsmul' key.G key.hq₁.ne_zero, key.hG_ord]
  rw [Nat.gcd_eq_right (dvd_mul_right key.q₁ key.q₂), Nat.mul_div_cancel_left _ key.hq₁.pos]

/-- The multiplicative target group `𝔾_T = μ_n(𝔽_{p²}) ⊆ 𝔽_{p²}^*` (Section 2.3, `main.tex:211`). -/
abbrev TargetGroup :=
  rootsOfUnity key.n (BGNTargetField p)

/-- The BGN bilinear pairing `e : 𝔾₁[n] × 𝔾₁[n] → 𝔾_T` (Equation (8), `main.tex:209`). -/
noncomputable def pairing (P Q : key.TorsionG1) : key.TargetGroup :=
  modifiedWeilPairingMul key.p_mod_four key.n_coprime_p P Q

/-- The target generator `g = e(G, G) ∈ 𝔾_T` (Section 2.3, `main.tex:218`). -/
noncomputable def targetGen : key.TargetGroup :=
  key.pairing key.GTorsion key.GTorsion

/-- The target blinding element `h_T = e(G, h) ∈ 𝔾_T` (Section 2.3, `main.tex:218`). -/
noncomputable def targetBlind : key.TargetGroup :=
  key.pairing key.GTorsion key.hTorsion

/-- Non-degeneracy (`main.tex:207, 218`): `g = e(G, G)` has exact multiplicative order `n`. -/
theorem orderOf_targetGen : orderOf key.targetGen = key.n :=
  orderOf_modifiedWeilPairingMul_self key.p_mod_four key.n_coprime_p key.n_odd
    key.GTorsion key.hG_ord

/-- Identity `e(G, G)^n = 1` (`main.tex:218`). -/
theorem targetGen_pow_n : key.targetGen ^ key.n = 1 :=
  modifiedWeilPairingMul_pow_n key.p_mod_four key.n_coprime_p key.GTorsion key.GTorsion

/-- `h_T = e(G, h) = g ^ (q₂ * r₀)`. -/
theorem targetBlind_eq_pow : key.targetBlind = key.targetGen ^ (key.q₂ * key.r₀) := by
  rw [targetBlind, key.hTorsion_eq, pairing, modifiedWeilPairingMul_nsmul_right]
  rfl

/-- `e(h, G) = e(G, h) = h_T` (symmetry on `⟨G⟩`, `main.tex:216-220`). -/
theorem pairing_h_G : key.pairing key.hTorsion key.GTorsion = key.targetBlind := by
  rw [pairing, key.hTorsion_eq, modifiedWeilPairingMul_nsmul_left, key.targetBlind_eq_pow]
  rfl

/-- `e(h, h) = h_T ^ (q₂ * r₀)` (`main.tex:216-220`). -/
theorem pairing_h_h :
    key.pairing key.hTorsion key.hTorsion = key.targetBlind ^ (key.q₂ * key.r₀) := by
  rw [pairing, key.hTorsion_eq, modifiedWeilPairingMul_nsmul_left, ← key.hTorsion_eq]
  rfl

/-- Section 2.4.2 (`main.tex:251`): `h_T` has exact multiplicative order `q₁`. -/
theorem orderOf_targetBlind : orderOf key.targetBlind = key.q₁ := by
  have hqr_ne : key.q₂ * key.r₀ ≠ 0 := by
    have := key.hr₀_ge
    exact mul_ne_zero key.hq₂.ne_zero (by omega)
  rw [key.targetBlind_eq_pow, orderOf_pow' key.targetGen hqr_ne, key.orderOf_targetGen]
  have hgcd : key.n.gcd (key.q₂ * key.r₀) = key.q₂ := by
    change (key.q₁ * key.q₂).gcd (key.q₂ * key.r₀) = key.q₂
    rw [mul_comm key.q₁ key.q₂, Nat.gcd_mul_left]
    have hcop : key.q₁.Coprime key.r₀ :=
      (Nat.coprime_mul_iff_right.mp key.hr₀_coprime).1.symm
    rw [hcop.gcd_eq_one, mul_one]
  rw [hgcd]
  exact Nat.mul_div_cancel key.q₁ key.hq₂.pos

/-- Section 2.4.2 (`main.tex:251`): `h_T ^ q₁ = 1`. -/
theorem targetBlind_pow_q₁ : key.targetBlind ^ key.q₁ = 1 := by
  rw [← key.orderOf_targetBlind]
  exact pow_orderOf_eq_one key.targetBlind

/-- Section 2.4.2 (`main.tex:255`): the Layer-2 decryption base `g_base = g ^ q₁ ∈ 𝔾_T`. -/
noncomputable def decBaseT : key.TargetGroup :=
  key.targetGen ^ key.q₁

/-- Section 2.4.2 (`main.tex:260`): `g_base = g ^ q₁` has exact multiplicative order `q₂`. -/
theorem orderOf_decBaseT : orderOf key.decBaseT = key.q₂ := by
  rw [decBaseT, orderOf_pow' key.targetGen key.hq₁.ne_zero, key.orderOf_targetGen]
  change (key.q₁ * key.q₂) / (key.q₁ * key.q₂).gcd key.q₁ = key.q₂
  rw [Nat.gcd_eq_right (dvd_mul_right key.q₁ key.q₂), Nat.mul_div_cancel_left _ key.hq₁.pos]

/-! ### Section 2.2: Homomorphic Encryption and Layer-1 Addition (`𝔾₁`) -/

/-- Equation (5) (`main.tex:194`): Layer-1 encryption `C = m • G + r • h ∈ 𝔾₁`. -/
def encrypt₁ (m r : ℤ) : (bgnCurve (ZMod p)).toAffine.Point :=
  m • key.G + r • key.h

/-- Layer-1 encryption viewed inside the `n`-torsion subgroup `E(𝔽_p)[n]`. -/
def encrypt₁Torsion (m r : ℤ) : key.TorsionG1 :=
  m • key.GTorsion + r • key.hTorsion

/-- Coercion of `encrypt₁Torsion` back to `E(𝔽_p)` equals `encrypt₁`. -/
@[simp]
theorem coe_encrypt₁Torsion (m r : ℤ) :
    (key.encrypt₁Torsion m r : (bgnCurve (ZMod p)).toAffine.Point) = key.encrypt₁ m r := by
  rfl

/-- Equation (6) (`main.tex:198`): Layer-1 homomorphic addition
`Enc₁(m₁, r₁) + Enc₁(m₂, r₂) = Enc₁(m₁ + m₂, r₁ + r₂)`. -/
theorem encrypt₁_add (m₁ r₁ m₂ r₂ : ℤ) :
    key.encrypt₁ m₁ r₁ + key.encrypt₁ m₂ r₂ = key.encrypt₁ (m₁ + m₂) (r₁ + r₂) := by
  simp only [encrypt₁, add_smul]
  abel

/-- Torsion-subgroup form of Layer-1 homomorphic addition (Equation (6)). -/
theorem encrypt₁Torsion_add (m₁ r₁ m₂ r₂ : ℤ) :
    key.encrypt₁Torsion m₁ r₁ + key.encrypt₁Torsion m₂ r₂ =
      key.encrypt₁Torsion (m₁ + m₂) (r₁ + r₂) :=
  Subtype.ext (key.encrypt₁_add m₁ r₁ m₂ r₂)

/-- Equation (7) (`main.tex:202`): Layer-1 homomorphic scalar multiplication by `k : ℤ`. -/
theorem encrypt₁_zsmul (k m r : ℤ) :
    k • key.encrypt₁ m r = key.encrypt₁ (k * m) (k * r) := by
  simp only [encrypt₁, smul_add, mul_zsmul]

/-- Torsion-subgroup form of Layer-1 homomorphic scalar multiplication (Equation (7)). -/
theorem encrypt₁Torsion_zsmul (k m r : ℤ) :
    k • key.encrypt₁Torsion m r = key.encrypt₁Torsion (k * m) (k * r) :=
  Subtype.ext (key.encrypt₁_zsmul k m r)

/-- Equation (7) (`main.tex:202`) for natural-number scalars `k : ℕ`. -/
theorem encrypt₁_nsmul (k : ℕ) (m r : ℤ) :
    k • key.encrypt₁ m r = key.encrypt₁ ((k : ℤ) * m) ((k : ℤ) * r) := by
  simpa using key.encrypt₁_zsmul (k : ℤ) m r

/-- Layer-1 homomorphic negation (`-Enc₁(m, r) = Enc₁(-m, -r)`). -/
theorem encrypt₁_neg (m r : ℤ) :
    -key.encrypt₁ m r = key.encrypt₁ (-m) (-r) := by
  simp only [encrypt₁, neg_add, neg_smul]

/-- Layer-1 homomorphic subtraction (`Enc₁(m₁, r₁) - Enc₁(m₂, r₂) = Enc₁(m₁ - m₂, r₁ - r₂)`). -/
theorem encrypt₁_sub (m₁ r₁ m₂ r₂ : ℤ) :
    key.encrypt₁ m₁ r₁ - key.encrypt₁ m₂ r₂ = key.encrypt₁ (m₁ - m₂) (r₁ - r₂) := by
  rw [sub_eq_add_neg, key.encrypt₁_neg, key.encrypt₁_add]
  simp only [sub_eq_add_neg]

/-- Arbitrary finite homomorphic summation in `𝔾₁` (`main.tex:204`). -/
theorem encrypt₁_sum {ι : Type*} (s : Finset ι) (m r : ι → ℤ) :
    ∑ i ∈ s, key.encrypt₁ (m i) (r i) = key.encrypt₁ (∑ i ∈ s, m i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [encrypt₁]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, key.encrypt₁_add]

/-- Arbitrary finite homomorphic linear combination in `𝔾₁` (encrypted × plain dot product,
`main.tex:493`). -/
theorem encrypt₁_linear_comb {ι : Type*} (s : Finset ι) (w m r : ι → ℤ) :
    ∑ i ∈ s, w i • key.encrypt₁ (m i) (r i) =
      key.encrypt₁ (∑ i ∈ s, w i * m i) (∑ i ∈ s, w i * r i) := by
  simp_rw [key.encrypt₁_zsmul]
  exact key.encrypt₁_sum s (fun i ↦ w i * m i) (fun i ↦ w i * r i)

/-- Blinding-coset characterization: two ciphertexts in `⟨G⟩` strip to the same decryption value
`q₁ • C₁ = q₁ • C₂` if and only if their difference lies in the blinding subgroup `⟨h⟩`. -/
theorem stripBlind₁_eq_iff_sub_mem_zmultiples_h
    {C₁ C₂ : (bgnCurve (ZMod p)).toAffine.Point}
    (hC₁ : C₁ ∈ AddSubgroup.zmultiples key.G) (hC₂ : C₂ ∈ AddSubgroup.zmultiples key.G) :
    key.q₁ • C₁ = key.q₁ • C₂ ↔ C₁ - C₂ ∈ AddSubgroup.zmultiples key.h := by
  constructor
  · intro hEq
    have hmemG : C₁ - C₂ ∈ AddSubgroup.zmultiples key.G := sub_mem hC₁ hC₂
    obtain ⟨k, hk⟩ := hmemG
    dsimp only at hk
    have hq1_zero : ((key.q₁ : ℤ) * k) • key.G = 0 := by
      rw [mul_zsmul, hk, natCast_zsmul, smul_sub, hEq, sub_self]
    have hdvd : (key.n : ℤ) ∣ (key.q₁ : ℤ) * k := by
      have hord : (addOrderOf key.G : ℤ) ∣ (key.q₁ : ℤ) * k :=
        addOrderOf_dvd_iff_zsmul_eq_zero.mpr hq1_zero
      simpa [key.hG_ord, n] using hord
    have hq2_dvd : (key.q₂ : ℤ) ∣ k := by
      have h1 : (key.q₁ : ℤ) * (key.q₂ : ℤ) ∣ (key.q₁ : ℤ) * k := by
        simpa [n, Nat.cast_mul] using hdvd
      exact (mul_dvd_mul_iff_left (by exact_mod_cast key.hq₁.ne_zero)).mp h1
    obtain ⟨t, rfl⟩ := hq2_dvd
    -- Invert `r₀` modulo `q₁` to express `t • (q₂ • G)` as an integer multiple of `h`.
    have hcop : key.r₀.Coprime key.q₁ := (Nat.coprime_mul_iff_right.mp key.hr₀_coprime).1
    let a : ℤ := Nat.gcdA key.r₀ key.q₁
    let b : ℤ := Nat.gcdB key.r₀ key.q₁
    have hab : (key.r₀.gcd key.q₁ : ℤ) = (key.r₀ : ℤ) * a + (key.q₁ : ℤ) * b :=
      Nat.gcd_eq_gcd_ab key.r₀ key.q₁
    rw [hcop.gcd_eq_one, Nat.cast_one] at hab
    refine ⟨t * a, ?_⟩
    dsimp only
    rw [← hk, key.h_eq]
    have hcomb : (t * a) • ((key.q₂ * key.r₀ : ℕ) • key.G) = ((key.q₂ : ℤ) * t) • key.G := by
      have hdiff : ((t * a) * ((key.q₂ * key.r₀ : ℕ) : ℤ) - (key.q₂ : ℤ) * t) • key.G = 0 := by
        have hfac :
            (t * a) * ((key.q₂ * key.r₀ : ℕ) : ℤ) - (key.q₂ : ℤ) * t =
              (-t * b) * ((key.q₁ * key.q₂ : ℕ) : ℤ) := by
          have hab' : (key.r₀ : ℤ) * a - 1 = -(key.q₁ : ℤ) * b := by linarith
          push_cast
          calc (t * a) * ((key.q₂ : ℤ) * (key.r₀ : ℤ)) - (key.q₂ : ℤ) * t
              = (key.q₂ : ℤ) * t * ((key.r₀ : ℤ) * a - 1) := by ring
            _ = (key.q₂ : ℤ) * t * (-(key.q₁ : ℤ) * b) := by rw [hab']
            _ = (-t * b) * ((key.q₁ : ℤ) * (key.q₂ : ℤ)) := by ring
        rw [hfac, mul_zsmul, show ((key.q₁ * key.q₂ : ℕ) : ℤ) • key.G = 0 from key.n_zsmul_G,
          smul_zero]
      rw [← natCast_zsmul, ← mul_zsmul]
      exact sub_eq_zero.mp (by rwa [sub_smul] at hdiff)
    exact hcomb
  · rintro ⟨t, ht⟩
    have hsub : key.q₁ • (C₁ - C₂) = 0 := by
      rw [← ht, ← natCast_zsmul, ← mul_zsmul, mul_comm (key.q₁ : ℤ) t, mul_zsmul, key.q₁_zsmul_h,
        smul_zero]
    rw [smul_sub] at hsub
    exact sub_eq_zero.mp hsub

/-! ### Section 2.3: Bilinear Pairings and Layer-2 Multiplication (`𝔾_T`) -/

/-- Equation (10) (`main.tex:220`): Layer-2 target-group ciphertext `g^m · h_T^R ∈ 𝔾_T`. -/
noncomputable def encryptT (m R : ℤ) : key.TargetGroup :=
  key.targetGen ^ m * key.targetBlind ^ R

/-- Equation (9) (`main.tex:216`): exact four-term bilinear expansion of `e(C₁, C₂)`. -/
theorem pairing_encrypt₁_expand (m₁ r₁ m₂ r₂ : ℤ) :
    key.pairing (key.encrypt₁Torsion m₁ r₁) (key.encrypt₁Torsion m₂ r₂) =
      key.pairing key.GTorsion key.GTorsion ^ (m₁ * m₂) *
      key.pairing key.GTorsion key.hTorsion ^ (m₁ * r₂) *
      key.pairing key.hTorsion key.GTorsion ^ (r₁ * m₂) *
      key.pairing key.hTorsion key.hTorsion ^ (r₁ * r₂) := by
  simp only [encrypt₁Torsion, pairing, modifiedWeilPairingMul_add_left,
    modifiedWeilPairingMul_add_right, modifiedWeilPairingMul_zsmul_left,
    modifiedWeilPairingMul_zsmul_right, mul_zpow, ← zpow_mul]
  ac_rfl

/-- Equation (10) (`main.tex:220`): Layer-2 homomorphic multiplication
`e(Enc₁(m₁, r₁), Enc₁(m₂, r₂)) = g^(m₁ * m₂) · h_T^R` with explicit combined blinding scalar
`R = m₁ * r₂ + r₁ * m₂ + (q₂ * r₀) * r₁ * r₂`. -/
theorem pairing_encrypt₁ (m₁ r₁ m₂ r₂ : ℤ) :
    key.pairing (key.encrypt₁Torsion m₁ r₁) (key.encrypt₁Torsion m₂ r₂) =
      key.encryptT (m₁ * m₂) (m₁ * r₂ + r₁ * m₂ + ((key.q₂ * key.r₀ : ℕ) : ℤ) * (r₁ * r₂)) := by
  rw [key.pairing_encrypt₁_expand, key.pairing_h_G, key.pairing_h_h]
  change key.targetGen ^ (m₁ * m₂) * key.targetBlind ^ (m₁ * r₂) *
      key.targetBlind ^ (r₁ * m₂) * (key.targetBlind ^ (key.q₂ * key.r₀)) ^ (r₁ * r₂) =
    key.targetGen ^ (m₁ * m₂) *
      key.targetBlind ^ (m₁ * r₂ + r₁ * m₂ + ((key.q₂ * key.r₀ : ℕ) : ℤ) * (r₁ * r₂))
  rw [← zpow_natCast key.targetBlind (key.q₂ * key.r₀), ← zpow_mul, mul_assoc, mul_assoc,
    ← zpow_add, ← zpow_add, add_assoc]

/-- Equation (11) (`main.tex:226`): Layer-2 homomorphic aggregation by multiplication in `𝔾_T`. -/
theorem encryptT_mul (a R₁ b R₂ : ℤ) :
    key.encryptT a R₁ * key.encryptT b R₂ = key.encryptT (a + b) (R₁ + R₂) := by
  simp only [encryptT, zpow_add]
  ac_rfl

/-- Layer-2 homomorphic scalar multiplication by `k : ℤ` via exponentiation in `𝔾_T`. -/
theorem encryptT_zpow (k a R : ℤ) :
    (key.encryptT a R) ^ k = key.encryptT (k * a) (k * R) := by
  simp only [encryptT, mul_zpow, ← zpow_mul, mul_comm _ k]

/-- Unbounded homomorphic aggregation of products in `𝔾_T` (`main.tex:224-229`). -/
theorem encryptT_prod {ι : Type*} (s : Finset ι) (a R : ι → ℤ) :
    ∏ i ∈ s, key.encryptT (a i) (R i) = key.encryptT (∑ i ∈ s, a i) (∑ i ∈ s, R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [encryptT]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih, key.encryptT_mul]

/-- Lifting a Layer-1 ciphertext into `𝔾_T` via pairing with `G`, enabling cross-layer homomorphic
addition (`main.tex:269`). -/
noncomputable def lift₁ (C : key.TorsionG1) : key.TargetGroup :=
  key.pairing C key.GTorsion

/-- Lifting `Enc₁(m, r)` yields `Enc_T(m, r)`. -/
theorem lift₁_encrypt₁ (m r : ℤ) :
    key.lift₁ (key.encrypt₁Torsion m r) = key.encryptT m r := by
  rw [lift₁, encrypt₁Torsion, pairing, modifiedWeilPairingMul_add_left,
    modifiedWeilPairingMul_zsmul_left, modifiedWeilPairingMul_zsmul_left]
  change key.targetGen ^ m * (key.pairing key.hTorsion key.GTorsion) ^ r = key.encryptT m r
  rw [key.pairing_h_G]
  rfl

/-- Section 3 (`main.tex:269`): cross-layer homomorphic addition combining a Layer-1 ciphertext with
a Layer-2 post-multiplication ciphertext. -/
theorem cross_add_encrypt (m₁ r₁ m₂ R₂ : ℤ) :
    key.lift₁ (key.encrypt₁Torsion m₁ r₁) * key.encryptT m₂ R₂ =
      key.encryptT (m₁ + m₂) (r₁ + R₂) := by
  rw [key.lift₁_encrypt₁, key.encryptT_mul]

/-! ### Section 2.4: Two-Tiered Decryption and the Discrete Logarithm Bottleneck -/

/-- Equation (12) (`main.tex:246`): multiplying a Layer-1 ciphertext by `q₁` strips the blinding
term `r • h` completely, isolating `m • P` where `P = q₁ • G`. -/
theorem stripBlind₁ (m r : ℤ) :
    key.q₁ • key.encrypt₁ m r = m • key.decBase₁ := by
  rw [encrypt₁, smul_add, ← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul,
    mul_comm (key.q₁ : ℤ) m, mul_comm (key.q₁ : ℤ) r, mul_zsmul, mul_zsmul, key.q₁_zsmul_h,
    smul_zero, add_zero]
  simp [decBase₁]

/-- Bounded discrete-logarithm uniqueness in `𝔾₁` over `[0, q₂)` (`main.tex:248`). -/
theorem decBase₁_nsmul_inj {m₁ m₂ : ℕ} (h₁ : m₁ < key.q₂) (h₂ : m₂ < key.q₂) :
    m₁ • key.decBase₁ = m₂ • key.decBase₁ ↔ m₁ = m₂ := by
  rw [nsmul_eq_nsmul_iff_modEq, key.addOrderOf_decBase₁]
  exact ⟨fun h ↦ by simpa [Nat.ModEq, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using h,
    fun h ↦ h ▸ Nat.ModEq.rfl⟩

/-- Section 2.4.1 (`main.tex:248`): Layer-1 decryption via bounded discrete-logarithm search over
`[0, q₂)`. -/
noncomputable def decrypt₁ (C : (bgnCurve (ZMod p)).toAffine.Point) : Option ℕ := by
  classical
  exact (List.range key.q₂).find? fun m ↦ m • key.decBase₁ = key.q₁ • C

/-- Helper: `List.find?` on `List.range B` returns `some m` whenever `m < B` is the unique
solution in `[0, B)`. -/
private lemma list_range_find?_eq_some {B m : ℕ} {P : ℕ → Bool}
    (hm : m < B) (hP : P m = true) (huniq : ∀ j < B, P j = true → j = m) :
    (List.range B).find? P = some m := by
  rw [List.find?_eq_some_iff_append]
  refine ⟨hP, List.range m, (List.range (B - m - 1)).map (· + (m + 1)), ?_, ?_⟩
  · have hsplit : B = m + 1 + (B - m - 1) := by omega
    conv_lhs => rw [hsplit]
    rw [List.range_add, List.range_succ, List.append_assoc, List.singleton_append]
    congr 1
    ext i
    simp [add_comm]
  · intro x hx
    have hxlt : x < m := List.mem_range.mp hx
    cases hPx : P x with
    | false => rfl
    | true =>
      have heq := huniq x (lt_trans hxlt hm) hPx
      omega

/-- Exact Layer-1 decryption correctness (`main.tex:246-248`): for every plaintext `m ∈ [0, q₂)` and
arbitrary blinding factor `r : ℤ`, `decrypt₁ (Enc₁(m, r)) = some m`. -/
theorem decrypt₁_encrypt₁ {m : ℕ} (hm : m < key.q₂) (r : ℤ) :
    key.decrypt₁ (key.encrypt₁ (m : ℤ) r) = some m := by
  classical
  simp only [decrypt₁, key.stripBlind₁, natCast_zsmul]
  refine list_range_find?_eq_some hm (by simp) fun j hj hEq ↦ ?_
  have hEq' : j • key.decBase₁ = m • key.decBase₁ := by simpa using hEq
  exact (key.decBase₁_nsmul_inj hj hm).mp hEq'

/-- Layer-1 decryption of homomorphic addition (Equations (6) + (12)). -/
theorem decrypt₁_add {m₁ m₂ : ℕ} (hm : m₁ + m₂ < key.q₂) (r₁ r₂ : ℤ) :
    key.decrypt₁ (key.encrypt₁ (m₁ : ℤ) r₁ + key.encrypt₁ (m₂ : ℤ) r₂) = some (m₁ + m₂) := by
  rw [key.encrypt₁_add, ← Nat.cast_add]
  exact key.decrypt₁_encrypt₁ hm (r₁ + r₂)

/-- Layer-1 decryption of homomorphic scalar multiplication (Equations (7) + (12)). -/
theorem decrypt₁_nsmul {k m : ℕ} (hkm : k * m < key.q₂) (r : ℤ) :
    key.decrypt₁ (k • key.encrypt₁ (m : ℤ) r) = some (k * m) := by
  rw [key.encrypt₁_nsmul, ← Nat.cast_mul]
  exact key.decrypt₁_encrypt₁ hkm ((k : ℤ) * r)

/-- Equation (13) (`main.tex:253`): raising a Layer-2 ciphertext `Enc_T(m, R)` to the power `q₁`
eliminates the target blinding factor `h_T^R` completely, yielding `g_base ^ m`. -/
theorem stripBlindT (m R : ℤ) :
    (key.encryptT m R) ^ key.q₁ = key.decBaseT ^ m := by
  rw [encryptT, mul_pow, ← zpow_natCast (key.targetGen ^ m), ← zpow_natCast (key.targetBlind ^ R),
    ← zpow_mul, ← zpow_mul, mul_comm m (key.q₁ : ℤ), mul_comm R (key.q₁ : ℤ), zpow_mul, zpow_mul,
    zpow_natCast, zpow_natCast, key.targetBlind_pow_q₁, one_zpow, mul_one, decBaseT]

/-- Equation (13) (`main.tex:253`) directly on a paired product `e(C₁, C₂)`. -/
theorem stripBlindT_pairing (m₁ r₁ m₂ r₂ : ℤ) :
    (key.pairing (key.encrypt₁Torsion m₁ r₁) (key.encrypt₁Torsion m₂ r₂)) ^ key.q₁ =
      key.decBaseT ^ (m₁ * m₂) := by
  rw [key.pairing_encrypt₁, key.stripBlindT]

/-- Equation (14) (`main.tex:257-260`): bounded discrete-logarithm uniqueness in `𝔾_T` over
`[0, q₂)`. -/
theorem decBaseT_pow_inj {m₁ m₂ : ℕ} (h₁ : m₁ < key.q₂) (h₂ : m₂ < key.q₂) :
    key.decBaseT ^ m₁ = key.decBaseT ^ m₂ ↔ m₁ = m₂ := by
  rw [pow_eq_pow_iff_modEq, key.orderOf_decBaseT]
  exact ⟨fun h ↦ by simpa [Nat.ModEq, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using h,
    fun h ↦ h ▸ Nat.ModEq.rfl⟩

/-- Section 2.4.2 (`main.tex:255-260`): Layer-2 decryption via bounded target-group discrete
logarithm search over `[0, q₂)`. -/
noncomputable def decryptT (C : key.TargetGroup) : Option ℕ := by
  classical
  exact (List.range key.q₂).find? fun m ↦ key.decBaseT ^ m = C ^ key.q₁

/-- Exact Layer-2 decryption correctness (`main.tex:253-260`): for every `m ∈ [0, q₂)` and
arbitrary target blinding scalar `R : ℤ`, `decryptT (Enc_T(m, R)) = some m`. -/
theorem decryptT_encryptT {m : ℕ} (hm : m < key.q₂) (R : ℤ) :
    key.decryptT (key.encryptT (m : ℤ) R) = some m := by
  classical
  simp only [decryptT, key.stripBlindT, zpow_natCast]
  refine list_range_find?_eq_some hm (by simp) fun j hj hEq ↦ ?_
  have hEq' : key.decBaseT ^ j = key.decBaseT ^ m := by simpa using hEq
  exact (key.decBaseT_pow_inj hj hm).mp hEq'

/-- Exact decryption of a homomorphic ciphertext-ciphertext multiplication (Equations (9)–(10),
(13)–(14)). -/
theorem decryptT_pairing {m₁ m₂ : ℕ} (hm : m₁ * m₂ < key.q₂) (r₁ r₂ : ℤ) :
    key.decryptT (key.pairing (key.encrypt₁Torsion (m₁ : ℤ) r₁)
      (key.encrypt₁Torsion (m₂ : ℤ) r₂)) = some (m₁ * m₂) := by
  rw [key.pairing_encrypt₁, ← Nat.cast_mul]
  exact key.decryptT_encryptT hm _

/-- Exact decryption of Equation (11) (`main.tex:226`): summing two encrypted products in `𝔾_T`. -/
theorem decryptT_mul_pairing {m₁ m₂ m₃ m₄ : ℕ} (hm : m₁ * m₂ + m₃ * m₄ < key.q₂)
    (r₁ r₂ r₃ r₄ : ℤ) :
    key.decryptT
      (key.pairing (key.encrypt₁Torsion (m₁ : ℤ) r₁) (key.encrypt₁Torsion (m₂ : ℤ) r₂) *
       key.pairing (key.encrypt₁Torsion (m₃ : ℤ) r₃) (key.encrypt₁Torsion (m₄ : ℤ) r₄)) =
      some (m₁ * m₂ + m₃ * m₄) := by
  rw [key.pairing_encrypt₁, key.pairing_encrypt₁, key.encryptT_mul]
  have hcast : ((m₁ : ℤ) * (m₂ : ℤ) + (m₃ : ℤ) * (m₄ : ℤ)) = ((m₁ * m₂ + m₃ * m₄ : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast]
  exact key.decryptT_encryptT hm _

end BGNKey

/-! ### Section 3: Unified Two-Tiered Ciphertext API and Depth-1 Guardrail -/

/-- A two-tiered BGN ciphertext residing either in the linear Layer-1 curve group `𝔾₁[n]` or in the
multiplicative Layer-2 target group `𝔾_T = μ_n(𝔽_{p²})` (Section 3, `main.tex:264-316`). -/
inductive BGNCiphertext {p : ℕ} [Fact p.Prime] (key : BGNKey p)
  | /-- A Layer-1 ciphertext in `E(𝔽_p)[n]`, supporting addition, scalar multiplication, and one
    subsequent ciphertext-ciphertext multiplication. -/
    layer1 (point : key.TorsionG1)
  | /-- A Layer-2 post-multiplication ciphertext in `μ_n(𝔽_{p²})`, supporting unlimited additions
    and scalar multiplications, but no further ciphertext-ciphertext multiplication. -/
    layer2 (target : key.TargetGroup)

namespace BGNCiphertext

variable {p : ℕ} [Fact p.Prime] {key : BGNKey p}

/-- Fresh encryption produces a Layer-1 ciphertext (Snippet 1, `main.tex:293-294`). -/
def encrypt (key : BGNKey p) (m r : ℤ) : BGNCiphertext key :=
  .layer1 (key.encrypt₁Torsion m r)

/-- Homomorphic addition across both layers, including cross-layer addition between a Layer-1
ciphertext and a Layer-2 ciphertext via `lift₁` (Section 3, `main.tex:269, 297, 302`). -/
noncomputable def add : BGNCiphertext key → BGNCiphertext key → BGNCiphertext key
  | .layer1 c₁, .layer1 c₂ => .layer1 (c₁ + c₂)
  | .layer2 c₁, .layer2 c₂ => .layer2 (c₁ * c₂)
  | .layer1 c₁, .layer2 c₂ => .layer2 (key.lift₁ c₁ * c₂)
  | .layer2 c₁, .layer1 c₂ => .layer2 (c₁ * key.lift₁ c₂)

/-- Homomorphic scalar multiplication across both layers (Section 3, `main.tex:268, 299, 303`). -/
noncomputable def zsmul (k : ℤ) : BGNCiphertext key → BGNCiphertext key
  | .layer1 c => .layer1 (k • c)
  | .layer2 c => .layer2 (c ^ k)

/-- Homomorphic ciphertext-ciphertext multiplication with the defensive single-multiplication
guardrail (Section 3, `main.tex:272, 298, 306-310`): succeeds on two Layer-1 ciphertexts and
returns `none` whenever either operand is already in Layer 2. -/
noncomputable def mul : BGNCiphertext key → BGNCiphertext key → Option (BGNCiphertext key)
  | .layer1 c₁, .layer1 c₂ => some (.layer2 (key.pairing c₁ c₂))
  | .layer2 _, _ => none
  | _, .layer2 _ => none

/-- Two-tiered decryption dispatching to `decrypt₁` on Layer 1 and `decryptT` on Layer 2
(Section 2.4 & Snippet 1, `main.tex:313-315`). -/
noncomputable def decrypt : BGNCiphertext key → Option ℕ
  | .layer1 c => key.decrypt₁ c.1
  | .layer2 c => key.decryptT c

/-- Snippet 1 (`main.tex:297, 313`): `decrypt (c1 + c2) = some (m1 + m2)`. -/
theorem decrypt_add_encrypt {m₁ m₂ : ℕ} (hm : m₁ + m₂ < key.q₂) (r₁ r₂ : ℤ) :
    (add (encrypt key m₁ r₁) (encrypt key m₂ r₂)).decrypt = some (m₁ + m₂) := by
  exact key.decrypt₁_add hm r₁ r₂

/-- Snippet 1 (`main.tex:298, 314`): `c1 * c2 = some c4` with `decrypt c4 = some (m1 * m2)`. -/
theorem decrypt_mul_encrypt {m₁ m₂ : ℕ} (hm : m₁ * m₂ < key.q₂) (r₁ r₂ : ℤ) :
    ∃ c₄, mul (encrypt key m₁ r₁) (encrypt key m₂ r₂) = some c₄ ∧
      c₄.decrypt = some (m₁ * m₂) := by
  refine ⟨.layer2 (key.pairing (key.encrypt₁Torsion m₁ r₁) (key.encrypt₁Torsion m₂ r₂)), rfl, ?_⟩
  exact key.decryptT_pairing hm r₁ r₂

/-- Snippet 1 (`main.tex:299, 315`): `decrypt (k * c1) = some (k * m1)`. -/
theorem decrypt_zsmul_encrypt {k m : ℕ} (hkm : k * m < key.q₂) (r : ℤ) :
    (zsmul (k : ℤ) (encrypt key m r)).decrypt = some (k * m) := by
  simp only [zsmul, encrypt, decrypt, key.encrypt₁Torsion_zsmul, BGNKey.coe_encrypt₁Torsion]
  rw [← Nat.cast_mul]
  exact key.decrypt₁_encrypt₁ hkm _

/-- Snippet 1 (`main.tex:266, 302`): `c6 = (c1 + c2) + (c1 + c2)` decrypts to `2 * (m1 + m2)`. -/
theorem decrypt_double_add {m₁ m₂ : ℕ} (hm : 2 * (m₁ + m₂) < key.q₂) (r₁ r₂ : ℤ) :
    let c₃ := add (encrypt key m₁ r₁) (encrypt key m₂ r₂)
    (add c₃ c₃).decrypt = some (2 * (m₁ + m₂)) := by
  simp only [add, encrypt, decrypt, key.encrypt₁Torsion_add, BGNKey.coe_encrypt₁Torsion]
  have hcast : (((m₁ : ℤ) + (m₂ : ℤ)) + ((m₁ : ℤ) + (m₂ : ℤ))) = ((2 * (m₁ + m₂) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast]
  exact key.decrypt₁_encrypt₁ hm _

/-- Snippet 1 (`main.tex:266, 303`): `c7 = k * (k * c1)` decrypts to `k * k * m1`. -/
theorem decrypt_iterated_zsmul {k m : ℕ} (hkm : k * (k * m) < key.q₂) (r : ℤ) :
    (zsmul (k : ℤ) (zsmul (k : ℤ) (encrypt key m r))).decrypt = some (k * (k * m)) := by
  simp only [zsmul, encrypt, decrypt, key.encrypt₁Torsion_zsmul, BGNKey.coe_encrypt₁Torsion]
  have hcast : ((k : ℤ) * ((k : ℤ) * (m : ℤ))) = ((k * (k * m) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast]
  exact key.decrypt₁_encrypt₁ hkm _

/-- Section 3 (`main.tex:269`): cross-layer addition of a Layer-1 sum `c3 = c1 + c2` with a
Layer-2 product `c4 = c1 * c2` decrypts to `m1 + m2 + m1 * m2`. -/
theorem decrypt_cross_layer_add {m₁ m₂ : ℕ} (hm : m₁ + m₂ + m₁ * m₂ < key.q₂) (r₁ r₂ : ℤ) :
    let c₃ := add (encrypt key m₁ r₁) (encrypt key m₂ r₂)
    let c₄ : BGNCiphertext key :=
      .layer2 (key.pairing (key.encrypt₁Torsion m₁ r₁) (key.encrypt₁Torsion m₂ r₂))
    (add c₃ c₄).decrypt = some (m₁ + m₂ + m₁ * m₂) := by
  simp only [add, encrypt, decrypt, key.encrypt₁Torsion_add, key.pairing_encrypt₁,
    key.cross_add_encrypt]
  have hcast : ((m₁ : ℤ) + (m₂ : ℤ) + (m₁ : ℤ) * (m₂ : ℤ)) = ((m₁ + m₂ + m₁ * m₂ : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast]
  exact key.decryptT_encryptT hm _

/-- Section 3 guardrail (`main.tex:272, 306-310`): multiplying a Layer-2 ciphertext on the left
(such as `c4 * c1`) is rejected (`none`), enforcing multiplicative depth 1. -/
@[simp]
theorem mul_layer2_left (c : key.TargetGroup) (d : BGNCiphertext key) :
    mul (.layer2 c) d = none := by
  rfl

/-- Section 3 guardrail (`main.tex:272, 306-310`): multiplying a Layer-2 ciphertext on the right
is rejected (`none`). -/
@[simp]
theorem mul_layer2_right (c : BGNCiphertext key) (d : key.TargetGroup) :
    mul c (.layer2 d) = none := by
  cases c <;> rfl

end BGNCiphertext

/-! ### Unconditional Existence and Concrete Ground Non-Vacuity Witnesses -/

/-- Unconditional existence of a complete `BGNKey` for any valid parameter tuple `(q₁, q₂, l, p)`
satisfying Equations (1)–(2) (`main.tex:164-186`). -/
theorem exists_bgnKey_of_params {q₁ q₂ l p : ℕ} [Fact p.Prime]
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁2 : q₁ ≠ 2) (hq₂2 : q₂ ≠ 2) (hne : q₁ ≠ q₂)
    (hl_pos : 0 < l) (h4l : 4 ∣ l) (hp_eq : p = q₁ * q₂ * l - 1) :
    Nonempty (BGNKey p) := by
  obtain ⟨Q, hQ⟩ := exists_cofactor_generator hq₁ hq₂ hq₁2 hq₂2 hne hl_pos h4l hp_eq
  have hq₁_ge : 3 ≤ q₁ := by
    have := hq₁.two_le
    omega
  have hq₂_ge : 3 ≤ q₂ := by
    have := hq₂.two_le
    omega
  have hodd : Odd (q₁ * q₂) := (hq₁.odd_of_ne_two hq₁2).mul (hq₂.odd_of_ne_two hq₂2)
  exact ⟨{
    q₁ := q₁
    q₂ := q₂
    l := l
    hq₁ := hq₁
    hq₂ := hq₂
    hq₁_odd := hq₁2
    hq₂_odd := hq₂2
    hq_ne := hne
    hl_pos := hl_pos
    h4l := h4l
    hp_eq := hp_eq
    G := l • Q
    hG_ord := hQ
    r₀ := 2
    hr₀_ge := le_rfl
    hr₀_lt := by nlinarith
    hr₀_coprime := Nat.coprime_two_left.mpr hodd }⟩

/-- Concrete non-degenerate ground witness for `BGNKey`: `q₁ = 3, q₂ = 5, l = 4, n = 15, p = 59`
(`59 = 3 * 5 * 4 - 1`, prime, `59 ≡ 3 (mod 4)`). -/
theorem nonempty_bgnKey_59 :
    ∃ (hp : Fact (Nat.Prime 59)) (key : @BGNKey 59 hp),
      key.q₁ = 3 ∧ key.q₂ = 5 ∧ key.l = 4 := by
  have hp : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  obtain ⟨Q, hQ⟩ := exists_cofactor_generator (q₁ := 3) (q₂ := 5) (l := 4) (p := 59)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  exact ⟨hp, {
    q₁ := 3
    q₂ := 5
    l := 4
    hq₁ := by norm_num
    hq₂ := by norm_num
    hq₁_odd := by omega
    hq₂_odd := by omega
    hq_ne := by omega
    hl_pos := by omega
    h4l := by omega
    hp_eq := by norm_num
    G := 4 • Q
    hG_ord := hQ
    r₀ := 2
    hr₀_ge := by omega
    hr₀_lt := by omega
    hr₀_coprime := by decide }, rfl, rfl, rfl⟩

/-- Concrete non-degenerate ground witness with large plaintext range `q₂ = 79 > 53`:
`q₁ = 3, q₂ = 79, l = 4, n = 237, p = 947` (`947 = 3 * 79 * 4 - 1`, prime, `947 ≡ 3 (mod 4)`),
large enough to execute both Snippet 2 vector benchmarks (`23` and `53`) unconditionally. -/
theorem nonempty_bgnKey_947 :
    ∃ (hp : Fact (Nat.Prime 947)) (key : @BGNKey 947 hp),
      key.q₁ = 3 ∧ key.q₂ = 79 ∧ key.l = 4 := by
  have hp : Fact (Nat.Prime 947) := ⟨by norm_num⟩
  obtain ⟨Q, hQ⟩ := exists_cofactor_generator (q₁ := 3) (q₂ := 79) (l := 4) (p := 947)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  exact ⟨hp, {
    q₁ := 3
    q₂ := 79
    l := 4
    hq₁ := by norm_num
    hq₂ := by norm_num
    hq₁_odd := by omega
    hq₂_odd := by omega
    hq_ne := by omega
    hl_pos := by omega
    h4l := by omega
    hp_eq := by norm_num
    G := 4 • Q
    hG_ord := hQ
    r₀ := 2
    hr₀_ge := by omega
    hr₀_lt := by omega
    hr₀_coprime := by decide }, rfl, rfl, rfl⟩

end Papers.arxiv_2607_28700
