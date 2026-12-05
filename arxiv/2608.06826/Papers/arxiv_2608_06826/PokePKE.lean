module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeonhak Kim, Suhri Kim, "POKEx:
   Performance analysis of POKE-key exchange and SIDH-variants", arXiv:2608.06826,
   https://arxiv.org/abs/2608.06826, DOI: https://doi.org/10.1109/ACCESS.2026.3660893. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2608_06826.Preliminaries
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.ZMod.Units
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion

/-!
# POKÉ Public-Key Encryption Scheme and Perfect Correctness

Formalizes the POKÉ public-key encryption scheme (Section 3.1, `main.tex:240-357`, Figure 1)
of *POKEx: Performance analysis of POKE-key exchange and SIDH-variants* (`arXiv:2608.06826`)
on genuine `Mathlib` / `TauCeti` supersingular elliptic curves, Vélu isogenies, torsion bases,
and `SL₂(ℤ/5^c ℤ)` masking matrices, and packages it as a `Cslib.Crypto.Protocols.ExplicitCoinPKE`.

## Main definitions

* `Papers.arxiv_2608_06826.PokeSetup`: domain parameters `(E₀, (P₀, Q₀), (R₀, S₀), (X₀, Y₀))`
  on a supersingular elliptic curve `E₀` over a finite field `F` with full rational
  `2^a`-, `3^b`-, and `5^c`-torsion bases (`main.tex:247`).
* `Papers.arxiv_2608_06826.PokePublicKey`, `Papers.arxiv_2608_06826.PokeSecretKey`,
  `Papers.arxiv_2608_06826.PokeCoins`, `Papers.arxiv_2608_06826.PokeCiphertextHeader`,
  `Papers.arxiv_2608_06826.PokeSharedSecret`, `Papers.arxiv_2608_06826.PokeCiphertext`:
  genuine elliptic-curve key, coin, ciphertext, and shared-secret carriers (`main.tex:252-274`).
* `Papers.arxiv_2608_06826.PokeIsogenyWitness`: Alice's secret `q(2^a - q)`-isogeny
  `ψ : E₀ → E_A` (`main.tex:251, 388-389`).
* `Papers.arxiv_2608_06826.pokePublicKeyOfIsogeny`, `Papers.arxiv_2608_06826.pokeEncapCore`,
  `Papers.arxiv_2608_06826.pokeEncryptDet`, `Papers.arxiv_2608_06826.pokeRecoverSecret`,
  `Papers.arxiv_2608_06826.pokeDecrypt`: POKÉ KeyGen, Encryption, and Decryption
  (`main.tex:250-281`).
* `Papers.arxiv_2608_06826.pokeExplicitCoinPKE`: `ExplicitCoinPKE` packaging of POKÉ PKE.

## Main results

* `Papers.arxiv_2608_06826.poke_pushforward_kernel_eq`: Bob's masked `3^b`-kernel on `E_A`
  equals the pushforward `ψ(⟨R₀ + [δ] S₀⟩)`.
* `Papers.arxiv_2608_06826.poke_existsUnique_pushforward_isogeny`: existence and uniqueness of
  the pushforward isogeny `ψ' : E_B → E_AB` completing the commutative square
  `ψ' ∘ φ_B = φ_B' ∘ ψ`.
* `Papers.arxiv_2608_06826.poke_unmasked_2a_action`: `(P_B, Q_B)` is a `ℤ/2^a ℤ`-basis of
  `E_B[2^a]` and `ψ'` satisfies `ψ'(P_B) = [α₂⁻¹] P_AB` and `ψ'(Q_B) = [β₂⁻¹] Q_AB`
  (`main.tex:281`).
* `Papers.arxiv_2608_06826.poke_shared_secret_eq`: Alice's recovered torsion points
  `([δ₅] ψ'(X_B), [δ₅] ψ'(Y_B))` equal Bob's `D₅ · (φ_B'(X_A), φ_B'(Y_A))` (`main.tex:278, 345`).
* `Papers.arxiv_2608_06826.poke_decrypt_encryptDet` and
  `Papers.arxiv_2608_06826.poke_deltaCorrect_zero`: perfect correctness (`0`-correctness) of
  POKÉ PKE (`main.tex:535`).
* `Papers.arxiv_2608_06826.poke_alg1_swapped_kernel_counterexample`: counterexample witnessing
  that swapping `(R₀, S₀)` in Algorithm 1 line 394 / Figure 2 line 456 breaks kernel matching at
  `δ = 0`.
-/

public section

namespace Papers.arxiv_2608_06826

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

/-! ### Helper Finite Encodings for Curve/Point Tuples -/

/-- Coordinate encoding of a Weierstrass curve into `F⁵`. -/
private def encodeCurve {F : Type} (W : WeierstrassCurve F) : F × F × F × F × F :=
  (W.a₁, W.a₂, W.a₃, W.a₄, W.a₆)

/-- Coordinate encoding of an affine curve point into `Option (F × F)`. -/
private def encodePoint {F : Type} [Field F] {W : WeierstrassCurve F} :
    W.toAffine.Point → Option (F × F)
  | .zero => none
  | @WeierstrassCurve.Affine.Point.some _ _ _ x y _ => some (x, y)

private theorem encodeCurve_injective {F : Type} : Function.Injective (@encodeCurve F) := by
  rintro ⟨a₁, a₂, a₃, a₄, a₆⟩ ⟨b₁, b₂, b₃, b₄, b₆⟩ h
  simp only [encodeCurve, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem encodePoint_injective {F : Type} [Field F] {W : WeierstrassCurve F} :
    Function.Injective (@encodePoint F _ W) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => cases h
  | some x₁ y₁ hP =>
    cases Q with
    | zero => cases h
    | some x₂ y₂ hQ =>
      simp only [encodePoint, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

/-! ### POKÉ Domain Parameters (`main.tex:247`) -/

/-- Domain parameters for the POKÉ PKE and POKEx KEM (`main.tex:247`): a supersingular elliptic
curve `E₀` over a finite field `F` of prime characteristic `p` coprime to `2, 3, 5`, equipped
with full rational `2^a`-, `3^b`-, and `5^c`-torsion bases `(P₀, Q₀)`, `(R₀, S₀)`, `(X₀, Y₀)`,
and plaintext bit-length `n` (e.g. `n = 256`). -/
structure PokeSetup (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p a b c n : ℕ) where
  /-- Characteristic `p` is prime. -/
  hp : p.Prime
  /-- `F` has characteristic `p`. -/
  hchar : CharP F p
  /-- `2 ≤ a` so that odd `q ∈ (0, 2^a)` satisfies `4 q (2^a - q) < (2^a)²`. -/
  ha : 2 ≤ a
  /-- `1 ≤ b`. -/
  hb : 1 ≤ b
  /-- `1 ≤ c`. -/
  hc : 1 ≤ c
  /-- `2` is invertible in `F`. -/
  h2 : (2 : F) ≠ 0
  /-- `3` is invertible in `F`. -/
  h3 : (3 : F) ≠ 0
  /-- `5` is invertible in `F`. -/
  h5 : (5 : F) ≠ 0
  /-- Starting elliptic curve `E₀ / F`. -/
  E₀ : WeierstrassCurve F
  /-- `E₀` is nonsingular (elliptic). -/
  isElliptic : E₀.IsElliptic
  /-- `E₀` is supersingular. -/
  isSupersingular : E₀.IsSupersingular p
  /-- Basis `(P₀, Q₀)` of `E₀[2^a]` over `ℤ/2^a ℤ`. -/
  basis2 : Module.Basis (Fin 2) (ZMod (2 ^ a))
    (AddSubgroup.torsionBy E₀.toAffine.Point ((2 ^ a : ℕ) : ℤ))
  /-- Basis `(R₀, S₀)` of `E₀[3^b]` over `ℤ/3^b ℤ`. -/
  basis3 : Module.Basis (Fin 2) (ZMod (3 ^ b))
    (AddSubgroup.torsionBy E₀.toAffine.Point ((3 ^ b : ℕ) : ℤ))
  /-- Basis `(X₀, Y₀)` of `E₀[5^c]` over `ℤ/5^c ℤ`. -/
  basis5 : Module.Basis (Fin 2) (ZMod (5 ^ c))
    (AddSubgroup.torsionBy E₀.toAffine.Point ((5 ^ c : ℕ) : ℤ))

namespace PokeSetup

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p a b c n : ℕ}
  (S : PokeSetup F p a b c n)

/-- First `2^a`-torsion basis point `P₀ ∈ E₀[2^a]`. -/
noncomputable def P₀ : AddSubgroup.torsionBy S.E₀.toAffine.Point ((2 ^ a : ℕ) : ℤ) := S.basis2 0

/-- Second `2^a`-torsion basis point `Q₀ ∈ E₀[2^a]`. -/
noncomputable def Q₀ : AddSubgroup.torsionBy S.E₀.toAffine.Point ((2 ^ a : ℕ) : ℤ) := S.basis2 1

/-- First `3^b`-torsion basis point `R₀ ∈ E₀[3^b]`. -/
noncomputable def R₀ : AddSubgroup.torsionBy S.E₀.toAffine.Point ((3 ^ b : ℕ) : ℤ) := S.basis3 0

/-- Second `3^b`-torsion basis point `S₀ ∈ E₀[3^b]`. -/
noncomputable def S₀ : AddSubgroup.torsionBy S.E₀.toAffine.Point ((3 ^ b : ℕ) : ℤ) := S.basis3 1

/-- First `5^c`-torsion basis point `X₀ ∈ E₀[5^c]`. -/
noncomputable def X₀ : AddSubgroup.torsionBy S.E₀.toAffine.Point ((5 ^ c : ℕ) : ℤ) := S.basis5 0

/-- Second `5^c`-torsion basis point `Y₀ ∈ E₀[5^c]`. -/
noncomputable def Y₀ : AddSubgroup.torsionBy S.E₀.toAffine.Point ((5 ^ c : ℕ) : ℤ) := S.basis5 1

/-- `E₀[2^a]` has full cardinality `(2^a)²`. -/
theorem card_torsion2 :
    Nat.card (AddSubgroup.torsionBy S.E₀.toAffine.Point ((2 ^ a : ℕ) : ℤ)) = (2 ^ a) ^ 2 := by
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  rw [Nat.card_congr S.basis2.equivFun.toEquiv]
  simp [Nat.card_eq_fintype_card, sq]

/-- For every `δ : ZMod (3^b)`, `R₀ + δ • S₀` has exact additive order `3^b`, so the subgroup
`⟨R₀ + δ • S₀⟩` has cardinality `3^b`. -/
theorem card_zmultiples_R₀_add_smul_S₀ (δ : ZMod (3 ^ b)) :
    Nat.card (AddSubgroup.zmultiples (S.R₀ + δ • S.S₀).1) = 3 ^ b := by
  have : NeZero (3 ^ b) := ⟨by positivity⟩
  rw [Nat.card_zmultiples]
  have hord_sub : addOrderOf (S.R₀ + δ • S.S₀) = 3 ^ b := by
    refine addOrderOf_eq_iff (by positivity) |>.mpr ⟨?_, fun m hm hpos => ?_⟩
    · exact AddSubgroup.torsionBy.nsmul (S.R₀ + δ • S.S₀)
    · intro hzero
      have hcoord := congrArg (fun x => S.basis3.repr x 0) hzero
      simp only [map_nsmul, map_zero, map_add, map_smul, Finsupp.coe_add,
        Finsupp.coe_smul, Finsupp.coe_zero, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
        PokeSetup.R₀, PokeSetup.S₀, Module.Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, add_zero,
        nsmul_eq_mul, mul_one] at hcoord
      have hdvd : 3 ^ b ∣ m := (ZMod.natCast_eq_zero_iff m (3 ^ b)).mp hcoord
      exact Nat.not_lt.mpr (Nat.le_of_dvd hpos hdvd) hm
  have hord_val : addOrderOf (S.R₀ + δ • S.S₀).1 = addOrderOf (S.R₀ + δ • S.S₀) :=
    AddSubgroup.addOrderOf_coe _
  rw [hord_val, hord_sub]

end PokeSetup

/-! ### Keys, Coins, Ciphertexts, and Shared Secrets (`main.tex:252-274`) -/

/-- POKÉ public key `(E_A, P_A, Q_A, R_A, S_A, X_A, Y_A)` (`main.tex:252-256`, Alg. 1 line 397). -/
@[ext]
structure PokePublicKey (F : Type) [Field F] where
  /-- Alice's public elliptic curve `E_A`. -/
  E_A : WeierstrassCurve F
  /-- Masked `2^a`-torsion point `P_A = [α₂] ψ(P₀)`. -/
  P_A : E_A.toAffine.Point
  /-- Masked `2^a`-torsion point `Q_A = [β₂] ψ(Q₀)`. -/
  Q_A : E_A.toAffine.Point
  /-- Masked `3^b`-torsion point `R_A = [γ₃] ψ(R₀)`. -/
  R_A : E_A.toAffine.Point
  /-- Masked `3^b`-torsion point `S_A = [γ₃] ψ(S₀)`. -/
  S_A : E_A.toAffine.Point
  /-- Masked `5^c`-torsion point `X_A = [δ₅] ψ(X₀)`. -/
  X_A : E_A.toAffine.Point
  /-- Masked `5^c`-torsion point `Y_A = [δ₅] ψ(Y₀)`. -/
  Y_A : E_A.toAffine.Point

/-- POKÉ secret key `(q, α₂, β₂, δ₅)` (`main.tex:259`). -/
@[ext]
structure PokeSecretKey (a c : ℕ) where
  /-- Secret degree parameter `q ∈ (0, 2^a)`. -/
  q : ℕ
  /-- Secret `2^a`-torsion mask `α₂ ∈ (ℤ/2^a ℤ)ˣ`. -/
  α₂ : (ZMod (2 ^ a))ˣ
  /-- Secret `2^a`-torsion mask `β₂ ∈ (ℤ/2^a ℤ)ˣ`. -/
  β₂ : (ZMod (2 ^ a))ˣ
  /-- Secret `5^c`-torsion mask `δ₅ ∈ (ℤ/5^c ℤ)ˣ`. -/
  δ₅ : (ZMod (5 ^ c))ˣ
  deriving DecidableEq

/-- Explicit encryption coins `(δ, ω₂, D₅)` for POKÉ encryption (`main.tex:262-268`). -/
@[ext]
structure PokeCoins (a b c : ℕ) where
  /-- Kernel scalar `δ ∈ ℤ/3^b ℤ` defining `ker φ_B = ⟨R₀ + [δ] S₀⟩`. -/
  δ : ZMod (3 ^ b)
  /-- Ephemeral `2^a`-torsion mask `ω₂ ∈ (ℤ/2^a ℤ)ˣ`. -/
  ω₂ : (ZMod (2 ^ a))ˣ
  /-- Ephemeral `5^c`-torsion masking matrix `D₅ ∈ SL₂(ℤ/5^c ℤ)`. -/
  D₅ : Matrix.SpecialLinearGroup (Fin 2) (ZMod (5 ^ c))
  deriving DecidableEq

/-- `PokeCoins a b c` is finite and nonempty whenever `1 ≤ a, b, c` (in fact for all `a, b, c`). -/
instance instFintypePokeCoins (a b c : ℕ) : Fintype (PokeCoins a b c) :=
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  have : NeZero (3 ^ b) := ⟨by positivity⟩
  have : NeZero (5 ^ c) := ⟨by positivity⟩
  Fintype.ofEquiv
    (ZMod (3 ^ b) × (ZMod (2 ^ a))ˣ × Matrix.SpecialLinearGroup (Fin 2) (ZMod (5 ^ c)))
    { toFun := fun ⟨δ, ω₂, D₅⟩ => ⟨δ, ω₂, D₅⟩
      invFun := fun r => (r.δ, r.ω₂, r.D₅)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

instance instNonemptyPokeCoins (a b c : ℕ) : Nonempty (PokeCoins a b c) :=
  ⟨⟨0, 1, 1⟩⟩

/-- Elliptic-curve portion of a POKÉ ciphertext `(E_B, P_B, Q_B, X_B, Y_B, E_AB, P_AB, Q_AB)`
(`main.tex:271`). -/
@[ext]
structure PokeCiphertextHeader (F : Type) [Field F] where
  /-- Bob's curve `E_B = E₀ / ⟨R₀ + [δ] S₀⟩`. -/
  E_B : WeierstrassCurve F
  /-- Masked point `P_B = [ω₂] φ_B(P₀)`. -/
  P_B : E_B.toAffine.Point
  /-- Masked point `Q_B = [ω₂⁻¹] φ_B(Q₀)`. -/
  Q_B : E_B.toAffine.Point
  /-- First `5^c`-torsion ciphertext point `X_B`. -/
  X_B : E_B.toAffine.Point
  /-- Second `5^c`-torsion ciphertext point `Y_B`. -/
  Y_B : E_B.toAffine.Point
  /-- Shared image curve `E_AB = E_A / ⟨R_A + [δ] S_A⟩`. -/
  E_AB : WeierstrassCurve F
  /-- Masked point `P_AB = [ω₂] φ_B'(P_A)`. -/
  P_AB : E_AB.toAffine.Point
  /-- Masked point `Q_AB = [ω₂⁻¹] φ_B'(Q_A)`. -/
  Q_AB : E_AB.toAffine.Point

/-- Shared secret `(E_AB, X_AB, Y_AB)` fed into the KDF in POKÉ (`main.tex:272, 278, 513`). -/
@[ext]
structure PokeSharedSecret (F : Type) [Field F] where
  /-- Target elliptic curve `E_AB`. -/
  E_AB : WeierstrassCurve F
  /-- First shared `5^c`-torsion point `X_AB`. -/
  X_AB : E_AB.toAffine.Point
  /-- Second shared `5^c`-torsion point `Y_AB`. -/
  Y_AB : E_AB.toAffine.Point

/-- Full POKÉ ciphertext `(header, payload)` where `payload = m ⊕ KDF(X_AB, Y_AB)`
(`main.tex:271-272`). -/
@[ext]
structure PokeCiphertext (F : Type) [Field F] (n : ℕ) where
  /-- Curve and torsion-point header. -/
  header : PokeCiphertextHeader F
  /-- Masked `n`-bit plaintext `m ⊕ KDF(X_AB, Y_AB)`. -/
  payload : BitString n

instance instDecidableEqPokeSharedSecret {F : Type} [Field F] [DecidableEq F] :
    DecidableEq (PokeSharedSecret F) := fun s₁ s₂ => by
  let decCurve : DecidableEq (WeierstrassCurve F) := fun W₁ W₂ =>
    if h1 : W₁.a₁ = W₂.a₁ then if h2 : W₁.a₂ = W₂.a₂ then if h3 : W₁.a₃ = W₂.a₃ then
      if h4 : W₁.a₄ = W₂.a₄ then if h6 : W₁.a₆ = W₂.a₆ then
        isTrue (by cases W₁; cases W₂; simp_all)
      else isFalse (by intro h; cases h; exact h6 rfl)
      else isFalse (by intro h; cases h; exact h4 rfl)
      else isFalse (by intro h; cases h; exact h3 rfl)
      else isFalse (by intro h; cases h; exact h2 rfl)
      else isFalse (by intro h; cases h; exact h1 rfl)
  let decPt : ∀ W : WeierstrassCurve F, DecidableEq W.toAffine.Point := fun _ P Q =>
    match P, Q with
    | .zero, .zero => isTrue rfl
    | .zero, .some _ _ _ => isFalse (by intro h; cases h)
    | .some _ _ _, .zero => isFalse (by intro h; cases h)
    | .some x₁ y₁ _, .some x₂ y₂ _ =>
      if hx : x₁ = x₂ then if hy : y₁ = y₂ then isTrue (by subst hx; subst hy; rfl)
        else isFalse (by intro h; cases h; exact hy rfl)
      else isFalse (by intro h; cases h; exact hx rfl)
  rcases s₁ with ⟨E₁, X₁, Y₁⟩
  rcases s₂ with ⟨E₂, X₂, Y₂⟩
  cases decCurve E₁ E₂ with
  | isFalse hE => exact isFalse (by intro h; cases h; exact hE rfl)
  | isTrue hE =>
    subst hE
    cases decPt E₁ X₁ X₂ with
    | isFalse hX => exact isFalse (by intro h; cases h; exact hX rfl)
    | isTrue hX =>
      subst hX
      cases decPt E₁ Y₁ Y₂ with
      | isFalse hY => exact isFalse (by intro h; cases h; exact hY rfl)
      | isTrue hY => subst hY; exact isTrue rfl

instance instDecidableEqPokeCiphertextHeader {F : Type} [Field F] [DecidableEq F] :
    DecidableEq (PokeCiphertextHeader F) := fun h₁ h₂ => by
  let decCurve : DecidableEq (WeierstrassCurve F) := fun W₁ W₂ =>
    if h1 : W₁.a₁ = W₂.a₁ then if h2 : W₁.a₂ = W₂.a₂ then if h3 : W₁.a₃ = W₂.a₃ then
      if h4 : W₁.a₄ = W₂.a₄ then if h6 : W₁.a₆ = W₂.a₆ then
        isTrue (by cases W₁; cases W₂; simp_all)
      else isFalse (by intro h; cases h; exact h6 rfl)
      else isFalse (by intro h; cases h; exact h4 rfl)
      else isFalse (by intro h; cases h; exact h3 rfl)
      else isFalse (by intro h; cases h; exact h2 rfl)
      else isFalse (by intro h; cases h; exact h1 rfl)
  let decPt : ∀ W : WeierstrassCurve F, DecidableEq W.toAffine.Point := fun _ P Q =>
    match P, Q with
    | .zero, .zero => isTrue rfl
    | .zero, .some _ _ _ => isFalse (by intro h; cases h)
    | .some _ _ _, .zero => isFalse (by intro h; cases h)
    | .some x₁ y₁ _, .some x₂ y₂ _ =>
      if hx : x₁ = x₂ then if hy : y₁ = y₂ then isTrue (by subst hx; subst hy; rfl)
        else isFalse (by intro h; cases h; exact hy rfl)
      else isFalse (by intro h; cases h; exact hx rfl)
  rcases h₁ with ⟨EB₁, PB₁, QB₁, XB₁, YB₁, EAB₁, PAB₁, QAB₁⟩
  rcases h₂ with ⟨EB₂, PB₂, QB₂, XB₂, YB₂, EAB₂, PAB₂, QAB₂⟩
  cases decCurve EB₁ EB₂ with
  | isFalse hEB => exact isFalse (by intro h; cases h; exact hEB rfl)
  | isTrue hEB =>
    subst hEB
    cases decCurve EAB₁ EAB₂ with
    | isFalse hEAB => exact isFalse (by intro h; cases h; exact hEAB rfl)
    | isTrue hEAB =>
      subst hEAB
      cases decPt EB₁ PB₁ PB₂ with
      | isFalse h => exact isFalse (by intro he; cases he; exact h rfl)
      | isTrue h =>
        subst h
        cases decPt EB₁ QB₁ QB₂ with
        | isFalse h => exact isFalse (by intro he; cases he; exact h rfl)
        | isTrue h =>
          subst h
          cases decPt EB₁ XB₁ XB₂ with
          | isFalse h => exact isFalse (by intro he; cases he; exact h rfl)
          | isTrue h =>
            subst h
            cases decPt EB₁ YB₁ YB₂ with
            | isFalse h => exact isFalse (by intro he; cases he; exact h rfl)
            | isTrue h =>
              subst h
              cases decPt EAB₁ PAB₁ PAB₂ with
              | isFalse h => exact isFalse (by intro he; cases he; exact h rfl)
              | isTrue h =>
                subst h
                cases decPt EAB₁ QAB₁ QAB₂ with
                | isFalse h => exact isFalse (by intro he; cases he; exact h rfl)
                | isTrue h => subst h; exact isTrue rfl

instance instDecidableEqPokeCiphertext {F : Type} [Field F] [DecidableEq F] {n : ℕ} :
    DecidableEq (PokeCiphertext F n) := fun c₁ c₂ =>
  match c₁, c₂ with
  | ⟨h₁, p₁⟩, ⟨h₂, p₂⟩ =>
    match decEq h₁ h₂, decEq p₁ p₂ with
    | isTrue rfl, isTrue rfl => isTrue rfl
    | isFalse hh, _ => isFalse (by intro h; cases h; exact hh rfl)
    | _, isFalse hp => isFalse (by intro h; cases h; exact hp rfl)

instance instFinitePokeCiphertextHeader {F : Type} [Field F] [Finite F] :
    Finite (PokeCiphertextHeader F) := by
  let enc : PokeCiphertextHeader F →
      (F × F × F × F × F) × (F × F × F × F × F) ×
      Option (F × F) × Option (F × F) × Option (F × F) × Option (F × F) ×
      Option (F × F) × Option (F × F) :=
    fun h => (encodeCurve h.E_B, encodeCurve h.E_AB, encodePoint h.P_B, encodePoint h.Q_B,
      encodePoint h.X_B, encodePoint h.Y_B, encodePoint h.P_AB, encodePoint h.Q_AB)
  refine Finite.of_injective enc ?_
  rintro ⟨EB₁, PB₁, QB₁, XB₁, YB₁, EAB₁, PAB₁, QAB₁⟩
         ⟨EB₂, PB₂, QB₂, XB₂, YB₂, EAB₂, PAB₂, QAB₂⟩ h
  simp only [enc, Prod.mk.injEq] at h
  rcases h with ⟨hEB, hEAB, hPB, hQB, hXB, hYB, hPAB, hQAB⟩
  have rflEB : EB₁ = EB₂ := encodeCurve_injective hEB
  have rflEAB : EAB₁ = EAB₂ := encodeCurve_injective hEAB
  subst rflEB
  subst rflEAB
  rw [encodePoint_injective hPB, encodePoint_injective hQB, encodePoint_injective hXB,
    encodePoint_injective hYB, encodePoint_injective hPAB, encodePoint_injective hQAB]

instance instFinitePokeSharedSecret {F : Type} [Field F] [Finite F] :
    Finite (PokeSharedSecret F) := by
  let enc : PokeSharedSecret F →
      (F × F × F × F × F) × Option (F × F) × Option (F × F) :=
    fun s => (encodeCurve s.E_AB, encodePoint s.X_AB, encodePoint s.Y_AB)
  refine Finite.of_injective enc ?_
  rintro ⟨E₁, X₁, Y₁⟩ ⟨E₂, X₂, Y₂⟩ h
  simp only [enc, Prod.mk.injEq] at h
  rcases h with ⟨hE, hX, hY⟩
  have rflE : E₁ = E₂ := encodeCurve_injective hE
  subst rflE
  rw [encodePoint_injective hX, encodePoint_injective hY]

instance instFinitePokeCiphertext {F : Type} [Field F] [Finite F] {n : ℕ} :
    Finite (PokeCiphertext F n) :=
  Finite.of_injective (fun c : PokeCiphertext F n => (c.header, c.payload)) fun c₁ c₂ h => by
    cases c₁; cases c₂; simp_all

/-! ### Alice's Secret Isogeny Witness and Key Generation (`main.tex:250-260, 388-397`) -/

/-- A valid secret `q(2^a - q)`-isogeny `ψ : E₀ → E_A` generated in Step 2 of POKÉ / POKEx KeyGen
(`main.tex:251, 388-389`), where `q(2^a - q)` is coprime to `2, 3, 5`. -/
structure PokeIsogenyWitness {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n) where
  /-- Secret degree parameter `q ∈ (0, 2^a)`. -/
  q : ℕ
  /-- `0 < q`. -/
  hq_pos : 0 < q
  /-- `q < 2^a`. -/
  hq_lt : q < 2 ^ a
  /-- `q(2^a - q)` is coprime to `2 · 3 · 5 = 30`. -/
  hcop : Nat.Coprime (q * (2 ^ a - q)) 30
  /-- Target curve `E_A`. -/
  E_A : WeierstrassCurve F
  /-- `E_A` is elliptic. -/
  isElliptic : E_A.IsElliptic
  /-- Secret isogeny `ψ : E₀ → E_A`. -/
  ψ : Isogeny S.E₀.toAffine E_A.toAffine
  /-- `deg ψ = q(2^a - q)`. -/
  hdeg : ψ.degree = q * (2 ^ a - q)

/-- Construct Alice's public key `(E_A, P_A, Q_A, R_A, S_A, X_A, Y_A)` from her secret isogeny
witness `w` and random masks `α₂, β₂ ∈ (ℤ/2^a ℤ)ˣ`, `γ₃ ∈ (ℤ/3^b ℤ)ˣ`, `δ₅ ∈ (ℤ/5^c ℤ)ˣ`
(`main.tex:252-256`, `486-488`). -/
@[expose] noncomputable def pokePublicKeyOfIsogeny {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n) (w : PokeIsogenyWitness S)
    (α₂ β₂ : (ZMod (2 ^ a))ˣ) (γ₃ : (ZMod (3 ^ b))ˣ) (δ₅ : (ZMod (5 ^ c))ˣ) :
    PokePublicKey F :=
  let _ : S.E₀.IsElliptic := S.isElliptic
  let _ : w.E_A.IsElliptic := w.isElliptic
  let f := (Hom.ofIsogeny w.ψ).pointMap
  { E_A := w.E_A
    P_A := α₂.val.val • f S.P₀.1
    Q_A := β₂.val.val • f S.Q₀.1
    R_A := γ₃.val.val • f S.R₀.1
    S_A := γ₃.val.val • f S.S₀.1
    X_A := δ₅.val.val • f S.X₀.1
    Y_A := δ₅.val.val • f S.Y₀.1 }

/-- POKÉ Key Generation (`main.tex:250-260`): samples a valid secret isogeny witness `w` from
`sampleIsog` and uniformly random masks `α₂, β₂, γ₃, δ₅`, outputting `(pk, sk)`. -/
noncomputable def pokeKeyGen {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S)) :
    ProbComp (PokePublicKey F × PokeSecretKey a c) :=
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  have : NeZero (3 ^ b) := ⟨by positivity⟩
  have : NeZero (5 ^ c) := ⟨by positivity⟩
  do
    let w ← sampleIsog
    let α₂ ← ProbComp.uniform (ZMod (2 ^ a))ˣ
    let β₂ ← ProbComp.uniform (ZMod (2 ^ a))ˣ
    let γ₃ ← ProbComp.uniform (ZMod (3 ^ b))ˣ
    let δ₅ ← ProbComp.uniform (ZMod (5 ^ c))ˣ
    return (pokePublicKeyOfIsogeny S w α₂ β₂ γ₃ δ₅, ⟨w.q, α₂, β₂, δ₅⟩)

/-! ### POKÉ Encryption and Decryption (`main.tex:261-281`) -/

/-- Finiteness of the affine point set of any Weierstrass curve over a finite field. -/
theorem finite_point_of_finite {F : Type} [Field F] [Finite F] (W : WeierstrassCurve F) :
    Finite W.toAffine.Point :=
  Finite.of_injective (@encodePoint F _ W) encodePoint_injective

/-- Bob's deterministic elliptic-curve computation in POKÉ encryption (`main.tex:262-268`):
from `pk` and explicit coins `r = (δ, ω₂, D₅)`, computes the Vélu isogenies `φ_B : E₀ → E_B` and
`φ_B' : E_A → E_AB`, the masked ciphertext header `(E_B, P_B, Q_B, X_B, Y_B, E_AB, P_AB, Q_AB)`,
and the shared secret `(E_AB, X_AB, Y_AB)`. -/
noncomputable def pokeEncapCore {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (pk : PokePublicKey F) (r : PokeCoins a b c) :
    PokeCiphertextHeader F × PokeSharedSecret F := by
  classical
  let : S.E₀.IsElliptic := S.isElliptic
  let : Finite (S.E₀.toAffine⁄F).toAffine.Point := finite_point_of_finite _
  let H_B : AddSubgroup (S.E₀.toAffine⁄F).toAffine.Point :=
    (AddSubgroup.zmultiples (S.R₀ + r.δ • S.S₀).1).map
      (Point.equivBaseChangeSelf S.E₀.toAffine).toAddMonoidHom
  let E_B : WeierstrassCurve F := veluCurve S.E₀.toAffine H_B
  let φ_B : Isogeny S.E₀.toAffine E_B.toAffine := veluIsogeny S.E₀.toAffine H_B
  let : E_B.IsElliptic := isElliptic_veluCurve S.E₀.toAffine H_B
  let fB := (Hom.ofIsogeny φ_B).pointMap
  let P_B : E_B.toAffine.Point := r.ω₂.val.val • fB S.P₀.1
  let Q_B : E_B.toAffine.Point := (r.ω₂⁻¹).val.val • fB S.Q₀.1
  let X_B : E_B.toAffine.Point :=
    (r.D₅.1 0 0).val • fB S.X₀.1 + (r.D₅.1 0 1).val • fB S.Y₀.1
  let Y_B : E_B.toAffine.Point :=
    (r.D₅.1 1 0).val • fB S.X₀.1 + (r.D₅.1 1 1).val • fB S.Y₀.1
  by_cases hEA : pk.E_A.IsElliptic
  · let : pk.E_A.IsElliptic := hEA
    let : Finite (pk.E_A.toAffine⁄F).toAffine.Point := finite_point_of_finite _
    let H_B' : AddSubgroup (pk.E_A.toAffine⁄F).toAffine.Point :=
      (AddSubgroup.zmultiples (pk.R_A + r.δ.val • pk.S_A)).map
        (Point.equivBaseChangeSelf pk.E_A.toAffine).toAddMonoidHom
    let E_AB : WeierstrassCurve F := veluCurve pk.E_A.toAffine H_B'
    let φ_B' : Isogeny pk.E_A.toAffine E_AB.toAffine := veluIsogeny pk.E_A.toAffine H_B'
    let : E_AB.IsElliptic := isElliptic_veluCurve pk.E_A.toAffine H_B'
    let fB' := (Hom.ofIsogeny φ_B').pointMap
    let P_AB : E_AB.toAffine.Point := r.ω₂.val.val • fB' pk.P_A
    let Q_AB : E_AB.toAffine.Point := (r.ω₂⁻¹).val.val • fB' pk.Q_A
    let X_AB : E_AB.toAffine.Point :=
      (r.D₅.1 0 0).val • fB' pk.X_A + (r.D₅.1 0 1).val • fB' pk.Y_A
    let Y_AB : E_AB.toAffine.Point :=
      (r.D₅.1 1 0).val • fB' pk.X_A + (r.D₅.1 1 1).val • fB' pk.Y_A
    exact (⟨E_B, P_B, Q_B, X_B, Y_B, E_AB, P_AB, Q_AB⟩, ⟨E_AB, X_AB, Y_AB⟩)
  · exact (⟨E_B, P_B, Q_B, X_B, Y_B, S.E₀, 0, 0⟩, ⟨S.E₀, 0, 0⟩)

/-- Deterministic POKÉ encryption `POKE.ENC(pk, m; r)` with fixed key-derivation function `kdf`
(`main.tex:271-274`): computes `(header, S) = pokeEncapCore pk r` and masks `m` by `m ⊕ kdf S`. -/
noncomputable def pokeEncryptDet {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (kdf : PokeSharedSecret F → BitString n)
    (pk : PokePublicKey F) (m : BitString n) (r : PokeCoins a b c) :
    PokeCiphertext F n :=
  let res := pokeEncapCore S pk r
  ⟨res.1, m + kdf res.2⟩

/-- Alice's shared-secret recovery in POKÉ decryption (`main.tex:276-281`): given `sk = (q, α₂, β₂,
δ₅)` and a ciphertext header `(E_B, P_B, Q_B, X_B, Y_B, E_AB, P_AB, Q_AB)`, recovers the unique
`q(2^a - q)`-isogeny `ψ' : E_B → E_AB` satisfying `ψ'(P_B) = [α₂⁻¹] P_AB` and
`ψ'(Q_B) = [β₂⁻¹] Q_AB`, and evaluates `([δ₅] ψ'(X_B), [δ₅] ψ'(Y_B))`. -/
noncomputable def pokeRecoverSecret {F : Type} [Field F] [DecidableEq F] {a c : ℕ}
    (sk : PokeSecretKey a c) (hdr : PokeCiphertextHeader F) :
    Option (PokeSharedSecret F) := by
  classical
  by_cases hE : hdr.E_B.IsElliptic ∧ hdr.E_AB.IsElliptic
  · let : hdr.E_B.IsElliptic := hE.1
    let : hdr.E_AB.IsElliptic := hE.2
    let P : Isogeny hdr.E_B.toAffine hdr.E_AB.toAffine → Prop := fun ψ' =>
      ψ'.degree = sk.q * (2 ^ a - sk.q) ∧
        (Hom.ofIsogeny ψ').pointMap hdr.P_B = (sk.α₂⁻¹).val.val • hdr.P_AB ∧
        (Hom.ofIsogeny ψ').pointMap hdr.Q_B = (sk.β₂⁻¹).val.val • hdr.Q_AB
    by_cases hex : ∃! ψ', P ψ'
    · let ψ' := Classical.choose hex.exists
      exact some ⟨hdr.E_AB,
        sk.δ₅.val.val • (Hom.ofIsogeny ψ').pointMap hdr.X_B,
        sk.δ₅.val.val • (Hom.ofIsogeny ψ').pointMap hdr.Y_B⟩
    · exact none
  · exact none

/-- POKÉ decryption `POKE.DEC(sk, ct)` with fixed key-derivation function `kdf` (`main.tex:279`):
recovers `sharedSecret` via `pokeRecoverSecret` and returns `ct.payload ⊕ kdf sharedSecret`. -/
noncomputable def pokeDecrypt {F : Type} [Field F] [DecidableEq F] {a c n : ℕ}
    (kdf : PokeSharedSecret F → BitString n)
    (sk : PokeSecretKey a c) (ct : PokeCiphertext F n) : Option (BitString n) :=
  (pokeRecoverSecret sk ct.header).map fun sec => ct.payload + kdf sec

/-- Package POKÉ PKE as an `ExplicitCoinPKE` (`Cslib.Crypto.Protocols.ExplicitCoinPKE`) with
uniform encryption coins `PokeCoins a b c` and message space `BitString n`. -/
noncomputable def pokeExplicitCoinPKE {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n) :
    ExplicitCoinPKE (PokePublicKey F) (PokeSecretKey a c) (BitString n) (PokeCoins a b c)
      (PokeCiphertext F n) where
  keyGen := pokeKeyGen S sampleIsog
  sampleCoins := ProbComp.uniform (PokeCoins a b c)
  encDet := pokeEncryptDet S kdf
  dec := pokeDecrypt kdf

/-- Key generation projection of `pokeExplicitCoinPKE`. -/
@[simp] theorem pokeExplicitCoinPKE_keyGen {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n) :
    (pokeExplicitCoinPKE S sampleIsog kdf).keyGen = pokeKeyGen S sampleIsog := by
  unfold pokeExplicitCoinPKE; rfl

/-- Coin-sampling projection of `pokeExplicitCoinPKE`. -/
@[simp] theorem pokeExplicitCoinPKE_sampleCoins {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n) :
    (pokeExplicitCoinPKE S sampleIsog kdf).sampleCoins = ProbComp.uniform (PokeCoins a b c) := by
  unfold pokeExplicitCoinPKE; rfl

/-- Deterministic encryption projection of `pokeExplicitCoinPKE`. -/
@[simp] theorem pokeExplicitCoinPKE_encDet {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n) :
    (pokeExplicitCoinPKE S sampleIsog kdf).encDet = pokeEncryptDet S kdf := by
  unfold pokeExplicitCoinPKE; rfl

/-- Decryption projection of `pokeExplicitCoinPKE`. -/
@[simp] theorem pokeExplicitCoinPKE_dec {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n) :
    (pokeExplicitCoinPKE S sampleIsog kdf).dec = pokeDecrypt kdf := by
  unfold pokeExplicitCoinPKE; rfl

/-! ### Algebraic Correctness of POKÉ PKE (`main.tex:275-282, 344-345, 535`) -/

section Correctness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p a b c n : ℕ}

omit [Fintype F] in
/-- Scalar action of `(x : ZMod N)` on `N`-torsion agrees with `(x.val : ℕ) • ·` on points. -/
private theorem zmod_val_nsmul_eq_smul {W : WeierstrassCurve F} {N : ℕ} [NeZero N]
    (x : ZMod N) (T : AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) :
    x.val • T.1 = (x • T).1 := by
  have h1 : x • T = x.val • T := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact Nat.cast_smul_eq_nsmul (ZMod N) x.val T
  rw [h1]
  rfl

/-- An isogeny of degree coprime to `N` induces a `ZMod N`-linear equivalence on `N`-torsion. -/
private noncomputable def torsionEquivOfCoprime {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂) (N : ℕ)
    (hcop : Nat.Coprime φ.degree N) :
    AddSubgroup.torsionBy W₁.Point (N : ℤ) ≃ₗ[ZMod N] AddSubgroup.torsionBy W₂.Point (N : ℤ) :=
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime φ.degree hcop
  let f := (Hom.ofIsogeny φ).torsionLinearMap N
  let g := (Hom.ofIsogeny φ.dual).torsionLinearMap N
  LinearEquiv.ofLinearMap f ((u⁻¹ : (ZMod N)ˣ).val • g)
    (by
      ext T
      have hcomp : (Hom.ofIsogeny φ).torsionLinearMap N
          ((Hom.ofIsogeny φ.dual).torsionLinearMap N T) = (u : ZMod N) • T := by
        apply Subtype.ext
        simp only [Hom.torsionLinearMap_apply, Isogeny.pointMap_pointMap_dual]
        have hu : (u : ZMod N) = (φ.degree : ZMod N) := by simp [u]
        rw [hu, Nat.cast_smul_eq_nsmul]
        rfl
      have heq : (f ∘ₗ ((u⁻¹ : (ZMod N)ˣ).val • g)) T = T := by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, f, g, map_smul, hcomp, smul_smul,
          Units.inv_mul, one_smul]
      exact congrArg Subtype.val heq)
    (by
      ext T
      have hcomp : (Hom.ofIsogeny φ.dual).torsionLinearMap N
          ((Hom.ofIsogeny φ).torsionLinearMap N T) = (u : ZMod N) • T := by
        apply Subtype.ext
        simp only [Hom.torsionLinearMap_apply, Isogeny.pointMap_dual_pointMap]
        have hu : (u : ZMod N) = (φ.degree : ZMod N) := by simp [u]
        rw [hu, Nat.cast_smul_eq_nsmul]
        rfl
      have heq : (((u⁻¹ : (ZMod N)ˣ).val • g) ∘ₗ f) T = T := by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, f, g, hcomp, smul_smul,
          Units.inv_mul, one_smul]
      exact congrArg Subtype.val heq)

/-- **Pushforward kernel equality** (`main.tex:262`): with `R_A = [γ₃] ψ(R₀)` and
`S_A = [γ₃] ψ(S₀)` for `γ₃ ∈ (ℤ/3^b ℤ)ˣ`, Bob's kernel `⟨R_A + [δ] S_A⟩` on `E_A` equals the
pushforward `ψ(⟨R₀ + [δ] S₀⟩)` and has order `3^b`. -/
theorem poke_pushforward_kernel_eq (S : PokeSetup F p a b c n) (w : PokeIsogenyWitness S)
    (α₂ β₂ : (ZMod (2 ^ a))ˣ) (γ₃ : (ZMod (3 ^ b))ˣ) (δ₅ : (ZMod (5 ^ c))ˣ)
    (δ : ZMod (3 ^ b)) :
    let _ : S.E₀.IsElliptic := S.isElliptic
    let _ : w.E_A.IsElliptic := w.isElliptic
    let pk := pokePublicKeyOfIsogeny S w α₂ β₂ γ₃ δ₅
    AddSubgroup.zmultiples (pk.R_A + δ.val • pk.S_A) =
      (AddSubgroup.zmultiples (S.R₀ + δ • S.S₀).1).map (Hom.ofIsogeny w.ψ).pointMapHom ∧
      Nat.card (AddSubgroup.zmultiples (pk.R_A + δ.val • pk.S_A)) = 3 ^ b := by
  let : S.E₀.IsElliptic := S.isElliptic
  let : w.E_A.IsElliptic := w.isElliptic
  have : NeZero (3 ^ b) := ⟨by positivity⟩
  let pk := pokePublicKeyOfIsogeny S w α₂ β₂ γ₃ δ₅
  let K₀ : AddSubgroup.torsionBy S.E₀.toAffine.Point ((3 ^ b : ℕ) : ℤ) := S.R₀ + δ • S.S₀
  let ψK₀ : AddSubgroup.torsionBy w.E_A.toAffine.Point ((3 ^ b : ℕ) : ℤ) :=
    (Hom.ofIsogeny w.ψ).torsionLinearMap (3 ^ b) K₀
  have hKA_eq : pk.R_A + δ.val • pk.S_A = ((γ₃ : ZMod (3 ^ b)) • ψK₀).1 := by
    have h1 : (γ₃ : ZMod (3 ^ b)) • ψK₀ =
        (γ₃ : ZMod (3 ^ b)) • ((Hom.ofIsogeny w.ψ).torsionLinearMap (3 ^ b) S.R₀) +
        δ • ((γ₃ : ZMod (3 ^ b)) • ((Hom.ofIsogeny w.ψ).torsionLinearMap (3 ^ b) S.S₀)) := by
      simp only [ψK₀, K₀, map_add, map_smul, smul_add, smul_comm (γ₃ : ZMod (3 ^ b)) δ]
    rw [h1]
    simp only [AddSubgroup.coe_add, pk, pokePublicKeyOfIsogeny]
    congr 1
    · rw [← zmod_val_nsmul_eq_smul, Hom.torsionLinearMap_apply]
    · rw [← zmod_val_nsmul_eq_smul, ← zmod_val_nsmul_eq_smul, Hom.torsionLinearMap_apply]
      rfl
  have hmap_zmult :
      (AddSubgroup.zmultiples K₀.1).map (Hom.ofIsogeny w.ψ).pointMapHom =
        AddSubgroup.zmultiples ψK₀.1 := by
    rw [AddMonoidHom.map_zmultiples, Hom.pointMapHom_apply, Hom.torsionLinearMap_apply]
  have hunit_zmult : AddSubgroup.zmultiples ((γ₃ : ZMod (3 ^ b)) • ψK₀).1 =
      AddSubgroup.zmultiples ψK₀.1 := by
    apply le_antisymm
    · rw [AddSubgroup.zmultiples_le, ← zmod_val_nsmul_eq_smul]
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
    · rw [AddSubgroup.zmultiples_le]
      have hinv : ψK₀.1 = (γ₃⁻¹).val.val • ((γ₃ : ZMod (3 ^ b)) • ψK₀).1 := by
        rw [zmod_val_nsmul_eq_smul, smul_smul, Units.inv_mul, one_smul]
      rw [hinv]
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
  have hsub_eq : AddSubgroup.zmultiples (pk.R_A + δ.val • pk.S_A) =
      (AddSubgroup.zmultiples K₀.1).map (Hom.ofIsogeny w.ψ).pointMapHom := by
    erw [hKA_eq, hunit_zmult, hmap_zmult]
  have hcop3 : Nat.Coprime w.ψ.degree (3 ^ b) := by
    rw [w.hdeg]
    exact (w.hcop.coprime_dvd_right (by norm_num : 3 ∣ 30)).pow_right b
  let e3 := torsionEquivOfCoprime w.ψ (3 ^ b) hcop3
  have hcard : Nat.card (AddSubgroup.zmultiples (pk.R_A + δ.val • pk.S_A)) = 3 ^ b := by
    have h1 : Nat.card (AddSubgroup.zmultiples ((γ₃ : ZMod (3 ^ b)) • ψK₀).1) = 3 ^ b := by
      rw [hunit_zmult, Nat.card_zmultiples]
      have hord : addOrderOf ψK₀ = addOrderOf K₀ := AddEquiv.addOrderOf_eq e3.toAddEquiv K₀
      rw [AddSubgroup.addOrderOf_coe, hord, ← AddSubgroup.addOrderOf_coe, ← Nat.card_zmultiples]
      exact S.card_zmultiples_R₀_add_smul_S₀ δ
    exact (congrArg (fun x : w.E_A.toAffine.Point => Nat.card (AddSubgroup.zmultiples x))
      hKA_eq).trans h1
  exact ⟨hsub_eq, hcard⟩

/-- **Existence and uniqueness of the pushforward isogeny `ψ' : E_B → E_AB`** completing the POKÉ
commutative square `ψ' ∘ φ_B = φ_B' ∘ ψ` with `deg ψ' = q(2^a - q)` (`main.tex:281, Fig. 1`). -/
theorem poke_existsUnique_pushforward_isogeny (S : PokeSetup F p a b c n)
    (w : PokeIsogenyWitness S)
    (α₂ β₂ : (ZMod (2 ^ a))ˣ) (γ₃ : (ZMod (3 ^ b))ˣ) (δ₅ : (ZMod (5 ^ c))ˣ)
    (δ : ZMod (3 ^ b)) :
    let _ : S.E₀.IsElliptic := S.isElliptic
    let _ : w.E_A.IsElliptic := w.isElliptic
    let _ : Finite (S.E₀.toAffine⁄F).toAffine.Point := finite_point_of_finite _
    let _ : Finite (w.E_A.toAffine⁄F).toAffine.Point := finite_point_of_finite _
    let pk := pokePublicKeyOfIsogeny S w α₂ β₂ γ₃ δ₅
    let H_B : AddSubgroup (S.E₀.toAffine⁄F).toAffine.Point :=
      (AddSubgroup.zmultiples (S.R₀ + δ • S.S₀).1).map
        (Point.equivBaseChangeSelf S.E₀.toAffine).toAddMonoidHom
    let H_B' : AddSubgroup (w.E_A.toAffine⁄F).toAffine.Point :=
      (AddSubgroup.zmultiples (pk.R_A + δ.val • pk.S_A)).map
        (Point.equivBaseChangeSelf w.E_A.toAffine).toAddMonoidHom
    let φ_B := veluIsogeny S.E₀.toAffine H_B
    let φ_B' := veluIsogeny w.E_A.toAffine H_B'
    ∃! ψ' : Isogeny (veluCurve S.E₀.toAffine H_B).toAffine (veluCurve w.E_A.toAffine H_B').toAffine,
      ψ'.comp φ_B = φ_B'.comp w.ψ ∧ ψ'.degree = w.q * (2 ^ a - w.q) := by
  let : S.E₀.IsElliptic := S.isElliptic
  let : w.E_A.IsElliptic := w.isElliptic
  let : Finite (S.E₀.toAffine⁄F).toAffine.Point := finite_point_of_finite _
  let : Finite (w.E_A.toAffine⁄F).toAffine.Point := finite_point_of_finite _
  let pk := pokePublicKeyOfIsogeny S w α₂ β₂ γ₃ δ₅
  let H_B : AddSubgroup (S.E₀.toAffine⁄F).toAffine.Point :=
    (AddSubgroup.zmultiples (S.R₀ + δ • S.S₀).1).map
      (Point.equivBaseChangeSelf S.E₀.toAffine).toAddMonoidHom
  let H_B' : AddSubgroup (w.E_A.toAffine⁄F).toAffine.Point :=
    (AddSubgroup.zmultiples (pk.R_A + δ.val • pk.S_A)).map
      (Point.equivBaseChangeSelf w.E_A.toAffine).toAddMonoidHom
  let φ_B := veluIsogeny S.E₀.toAffine H_B
  let φ_B' := veluIsogeny w.E_A.toAffine H_B'
  obtain ⟨hker_eq, hcard'⟩ := poke_pushforward_kernel_eq S w α₂ β₂ γ₃ δ₅ δ
  have hle : H_B ≤ (φ_B'.comp w.ψ).ker := by
    rintro _ ⟨P, hP, rfl⟩
    simp only [AddEquiv.coe_toAddMonoidHom]
    rw [mem_ker_iff_pointMap_eq_zero, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
      ← mem_ker_iff_pointMap_eq_zero, ker_veluIsogeny]
    refine ⟨(Hom.ofIsogeny w.ψ).pointMap P, ?_, rfl⟩
    rw [hker_eq]
    exact ⟨P, hP, Hom.pointMapHom_apply _ _⟩
  obtain ⟨ψ', hψ'_comm, hψ'_uniq⟩ :=
    (existsUnique_comp_veluIsogeny_eq_iff_le_ker S.E₀.toAffine H_B (φ_B'.comp w.ψ)).mpr hle
  have hdeg_φB : φ_B.degree = 3 ^ b := by
    rw [degree_veluIsogeny]
    exact (Nat.card_congr (AddSubgroup.equivMapOfInjective _ _
      (Point.equivBaseChangeSelf S.E₀.toAffine).injective).symm.toEquiv).trans
      (S.card_zmultiples_R₀_add_smul_S₀ δ)
  have hdeg_φB' : φ_B'.degree = 3 ^ b := by
    rw [degree_veluIsogeny]
    exact (Nat.card_congr (AddSubgroup.equivMapOfInjective _ _
      (Point.equivBaseChangeSelf w.E_A.toAffine).injective).symm.toEquiv).trans hcard'
  have hdeg_ψ' : ψ'.degree = w.q * (2 ^ a - w.q) := by
    have h := congrArg Isogeny.degree hψ'_comm
    rw [Isogeny.degree_comp, Isogeny.degree_comp, hdeg_φB, hdeg_φB', w.hdeg] at h
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ b) (by linarith)
  exact ⟨ψ', ⟨hψ'_comm, hdeg_ψ'⟩, fun χ ⟨hχ, _⟩ => hψ'_uniq χ hχ⟩

/-- Arithmetic inequality `4 * q * (2^a - q) < (2^a)²` for `a ≥ 2` and odd `q < 2^a`. -/
private theorem four_mul_degree_lt_sq {a q : ℕ} (ha : 2 ≤ a) (hq_lt : q < 2 ^ a)
    (hcop : Nat.Coprime (q * (2 ^ a - q)) 30) :
    4 * (q * (2 ^ a - q)) < (2 ^ a) ^ 2 := by
  have hc2 : Nat.Coprime q 2 :=
    (hcop.coprime_dvd_left (dvd_mul_right q _)).coprime_dvd_right (by norm_num : 2 ∣ 30)
  obtain ⟨k, rfl⟩ := Nat.coprime_two_right.mp hc2
  have h2a_div4 : 4 ∣ 2 ^ a := by
    have : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
    simpa using this
  obtain ⟨m, hm⟩ := h2a_div4
  have hne : (2 ^ a : ℤ) - 2 * (2 * (k : ℤ) + 1) ≠ 0 := by
    intro h0
    have h2q : (2 : ℤ) * (2 * (k : ℤ) + 1) = (4 : ℤ) * m := by
      have hm' : (2 ^ a : ℤ) = (4 : ℤ) * m := by exact_mod_cast hm
      linarith
    omega
  have hsq_pos : (0 : ℤ) < ((2 ^ a : ℤ) - 2 * (2 * (k : ℤ) + 1)) ^ 2 := sq_pos_of_ne_zero hne
  have hident : ((2 ^ a : ℤ) ^ 2) - 4 * ((2 * (k : ℤ) + 1) * ((2 ^ a : ℤ) - (2 * (k : ℤ) + 1))) =
      ((2 ^ a : ℤ) - 2 * (2 * (k : ℤ) + 1)) ^ 2 := by ring
  zify [hq_lt.le]
  linarith

omit [Fintype F] in
/-- Evaluating `pokeRecoverSecret` when a unique `q(2^a - q)`-isogeny matches the header's
unmasked `2^a`-torsion points (helper isolating `pokeRecoverSecret` from `veluCurve` terms). -/
private theorem pokeRecoverSecret_of_unique (sk : PokeSecretKey a c)
    (hdr : PokeCiphertextHeader F) [hdr.E_B.IsElliptic] [hdr.E_AB.IsElliptic]
    (ψ' : Isogeny hdr.E_B.toAffine hdr.E_AB.toAffine)
    (hψ'_deg : ψ'.degree = sk.q * (2 ^ a - sk.q))
    (hψ'_P : (Hom.ofIsogeny ψ').pointMap hdr.P_B = (sk.α₂⁻¹).val.val • hdr.P_AB)
    (hψ'_Q : (Hom.ofIsogeny ψ').pointMap hdr.Q_B = (sk.β₂⁻¹).val.val • hdr.Q_AB)
    (huniq : ∀ χ : Isogeny hdr.E_B.toAffine hdr.E_AB.toAffine,
      χ.degree = sk.q * (2 ^ a - sk.q) ∧
        (Hom.ofIsogeny χ).pointMap hdr.P_B = (sk.α₂⁻¹).val.val • hdr.P_AB ∧
        (Hom.ofIsogeny χ).pointMap hdr.Q_B = (sk.β₂⁻¹).val.val • hdr.Q_AB → χ = ψ') :
    pokeRecoverSecret sk hdr =
      some ⟨hdr.E_AB,
        sk.δ₅.val.val • (Hom.ofIsogeny ψ').pointMap hdr.X_B,
        sk.δ₅.val.val • (Hom.ofIsogeny ψ').pointMap hdr.Y_B⟩ := by
  classical
  unfold pokeRecoverSecret
  split_ifs with h1
  · dsimp only
    split_ifs with h2
    · have hch : Classical.choose h2.exists = ψ' := huniq _ (Classical.choose_spec h2.exists)
      rw [hch]
    · exact absurd ⟨ψ', ⟨hψ'_deg, hψ'_P, hψ'_Q⟩, huniq⟩ h2
  · exact absurd ⟨inferInstance, inferInstance⟩ h1

/-- **Shared-secret recovery and 2D-representation correctness** (`main.tex:276-281, Fig. 1`):
on any honestly encrypted POKÉ header `(hdr, sec) = pokeEncapCore S pk r`, Alice's decryption
`pokeRecoverSecret sk hdr` recovers the exact shared secret `some sec` (`X_AB, Y_AB`). -/
theorem poke_recoverSecret_eq_some (S : PokeSetup F p a b c n) (w : PokeIsogenyWitness S)
    (α₂ β₂ : (ZMod (2 ^ a))ˣ) (γ₃ : (ZMod (3 ^ b))ˣ) (δ₅ : (ZMod (5 ^ c))ˣ)
    (r : PokeCoins a b c) :
    let pk := pokePublicKeyOfIsogeny S w α₂ β₂ γ₃ δ₅
    let sk : PokeSecretKey a c := ⟨w.q, α₂, β₂, δ₅⟩
    pokeRecoverSecret sk (pokeEncapCore S pk r).1 = some (pokeEncapCore S pk r).2 := by
  classical
  intro pk sk
  let : S.E₀.IsElliptic := S.isElliptic
  let : w.E_A.IsElliptic := w.isElliptic
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  have : NeZero (3 ^ b) := ⟨by positivity⟩
  have : NeZero (5 ^ c) := ⟨by positivity⟩
  let : Finite (S.E₀.toAffine⁄F).toAffine.Point := finite_point_of_finite _
  let : Finite (w.E_A.toAffine⁄F).toAffine.Point := finite_point_of_finite _
  let H_B : AddSubgroup (S.E₀.toAffine⁄F).toAffine.Point :=
    (AddSubgroup.zmultiples (S.R₀ + r.δ • S.S₀).1).map
      (Point.equivBaseChangeSelf S.E₀.toAffine).toAddMonoidHom
  let H_B' : AddSubgroup (w.E_A.toAffine⁄F).toAffine.Point :=
    (AddSubgroup.zmultiples (pk.R_A + r.δ.val • pk.S_A)).map
      (Point.equivBaseChangeSelf w.E_A.toAffine).toAddMonoidHom
  let E_B := veluCurve S.E₀.toAffine H_B
  let E_AB := veluCurve w.E_A.toAffine H_B'
  let φ_B := veluIsogeny S.E₀.toAffine H_B
  let φ_B' := veluIsogeny w.E_A.toAffine H_B'
  let : E_B.IsElliptic := isElliptic_veluCurve S.E₀.toAffine H_B
  let : E_AB.IsElliptic := isElliptic_veluCurve w.E_A.toAffine H_B'
  obtain ⟨ψ', ⟨hcomm, hdeg_ψ'⟩, -⟩ :=
    poke_existsUnique_pushforward_isogeny S w α₂ β₂ γ₃ δ₅ r.δ
  -- Unfold `pokeEncapCore` using `w.isElliptic`.
  have hcore : pokeEncapCore S pk r =
      (⟨E_B,
        r.ω₂.val.val • (Hom.ofIsogeny φ_B).pointMap S.P₀.1,
        (r.ω₂⁻¹).val.val • (Hom.ofIsogeny φ_B).pointMap S.Q₀.1,
        (r.D₅.1 0 0).val • (Hom.ofIsogeny φ_B).pointMap S.X₀.1 +
          (r.D₅.1 0 1).val • (Hom.ofIsogeny φ_B).pointMap S.Y₀.1,
        (r.D₅.1 1 0).val • (Hom.ofIsogeny φ_B).pointMap S.X₀.1 +
          (r.D₅.1 1 1).val • (Hom.ofIsogeny φ_B).pointMap S.Y₀.1,
        E_AB,
        r.ω₂.val.val • (Hom.ofIsogeny φ_B').pointMap pk.P_A,
        (r.ω₂⁻¹).val.val • (Hom.ofIsogeny φ_B').pointMap pk.Q_A⟩,
       ⟨E_AB,
        (r.D₅.1 0 0).val • (Hom.ofIsogeny φ_B').pointMap pk.X_A +
          (r.D₅.1 0 1).val • (Hom.ofIsogeny φ_B').pointMap pk.Y_A,
        (r.D₅.1 1 0).val • (Hom.ofIsogeny φ_B').pointMap pk.X_A +
          (r.D₅.1 1 1).val • (Hom.ofIsogeny φ_B').pointMap pk.Y_A⟩) := by
    simp only [pokeEncapCore, show pk.E_A.IsElliptic from w.isElliptic, ↓reduceDIte]
    rfl
  -- Pointwise commutation `ψ'(φ_B(T)) = φ_B'(ψ(T))`.
  have hcomm_pt (T : S.E₀.toAffine.Point) :
      (Hom.ofIsogeny ψ').pointMap ((Hom.ofIsogeny φ_B).pointMap T) =
        (Hom.ofIsogeny φ_B').pointMap ((Hom.ofIsogeny w.ψ).pointMap T) := by
    rw [← Hom.comp_pointMap, ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny,
      Hom.ofIsogeny_comp_ofIsogeny, hcomm]
  -- Action of `ψ'` on `P_B` and `Q_B`.
  have hP_act :
      (Hom.ofIsogeny ψ').pointMap (r.ω₂.val.val • (Hom.ofIsogeny φ_B).pointMap S.P₀.1) =
        (α₂⁻¹).val.val • (r.ω₂.val.val • (Hom.ofIsogeny φ_B').pointMap pk.P_A) := by
    have hT : ((Hom.ofIsogeny φ_B').torsionLinearMap (2 ^ a)
        ((Hom.ofIsogeny w.ψ).torsionLinearMap (2 ^ a) S.P₀)) =
        (α₂⁻¹ : (ZMod (2 ^ a))ˣ).val • ((Hom.ofIsogeny φ_B').torsionLinearMap (2 ^ a)
          ((α₂ : ZMod (2 ^ a)) • (Hom.ofIsogeny w.ψ).torsionLinearMap (2 ^ a) S.P₀)) := by
      rw [map_smul, smul_smul, Units.inv_mul, one_smul]
    have hP_val : (Hom.ofIsogeny φ_B').pointMap ((Hom.ofIsogeny w.ψ).pointMap S.P₀.1) =
        (α₂⁻¹).val.val • (Hom.ofIsogeny φ_B').pointMap pk.P_A := by
      have hsub := congrArg Subtype.val hT
      simp only [Hom.torsionLinearMap_apply] at hsub
      rw [hsub, ← zmod_val_nsmul_eq_smul, Hom.torsionLinearMap_apply]
      congr 2
      simp only [pk, pokePublicKeyOfIsogeny]
      rw [← zmod_val_nsmul_eq_smul, Hom.torsionLinearMap_apply]
    rw [Hom.pointMap_nsmul, hcomm_pt, hP_val, smul_comm]
  have hQ_act :
      (Hom.ofIsogeny ψ').pointMap ((r.ω₂⁻¹).val.val • (Hom.ofIsogeny φ_B).pointMap S.Q₀.1) =
        (β₂⁻¹).val.val • ((r.ω₂⁻¹).val.val • (Hom.ofIsogeny φ_B').pointMap pk.Q_A) := by
    have hT : ((Hom.ofIsogeny φ_B').torsionLinearMap (2 ^ a)
        ((Hom.ofIsogeny w.ψ).torsionLinearMap (2 ^ a) S.Q₀)) =
        (β₂⁻¹ : (ZMod (2 ^ a))ˣ).val • ((Hom.ofIsogeny φ_B').torsionLinearMap (2 ^ a)
          ((β₂ : ZMod (2 ^ a)) • (Hom.ofIsogeny w.ψ).torsionLinearMap (2 ^ a) S.Q₀)) := by
      rw [map_smul, smul_smul, Units.inv_mul, one_smul]
    have hQ_val : (Hom.ofIsogeny φ_B').pointMap ((Hom.ofIsogeny w.ψ).pointMap S.Q₀.1) =
        (β₂⁻¹).val.val • (Hom.ofIsogeny φ_B').pointMap pk.Q_A := by
      have hsub := congrArg Subtype.val hT
      simp only [Hom.torsionLinearMap_apply] at hsub
      rw [hsub, ← zmod_val_nsmul_eq_smul, Hom.torsionLinearMap_apply]
      congr 2
      simp only [pk, pokePublicKeyOfIsogeny]
      rw [← zmod_val_nsmul_eq_smul, Hom.torsionLinearMap_apply]
    rw [Hom.pointMap_nsmul, hcomm_pt, hQ_val, smul_comm]
  -- Uniqueness of `ψ'` from its degree and action on `(P_B, Q_B)`.
  have hdeg_φB : φ_B.degree = 3 ^ b := by
    rw [degree_veluIsogeny]
    exact (Nat.card_congr (AddSubgroup.equivMapOfInjective _ _
      (Point.equivBaseChangeSelf S.E₀.toAffine).injective).symm.toEquiv).trans
      (S.card_zmultiples_R₀_add_smul_S₀ r.δ)
  have hcop23 : Nat.Coprime φ_B.degree (2 ^ a) := by
    rw [hdeg_φB]
    exact (by decide : Nat.Coprime 3 2).pow b a
  let e2 := torsionEquivOfCoprime φ_B (2 ^ a) hcop23
  have htors_EB :
      Nat.card (AddSubgroup.torsionBy E_B.toAffine.Point ((2 ^ a : ℕ) : ℤ)) = (2 ^ a) ^ 2 :=
    (Nat.card_congr e2.toEquiv.symm).trans S.card_torsion2
  let b2 : Module.Basis (Fin 2) (ZMod (2 ^ a))
      (AddSubgroup.torsionBy E_B.toAffine.Point ((2 ^ a : ℕ) : ℤ)) :=
    S.basis2.map e2
  have huniq :
      ∀ χ : Isogeny E_B.toAffine E_AB.toAffine,
        χ.degree = sk.q * (2 ^ a - sk.q) ∧
        (Hom.ofIsogeny χ).pointMap (r.ω₂.val.val • (Hom.ofIsogeny φ_B).pointMap S.P₀.1) =
          (sk.α₂⁻¹).val.val • (r.ω₂.val.val • (Hom.ofIsogeny φ_B').pointMap pk.P_A) ∧
        (Hom.ofIsogeny χ).pointMap ((r.ω₂⁻¹).val.val • (Hom.ofIsogeny φ_B).pointMap S.Q₀.1) =
          (sk.β₂⁻¹).val.val • ((r.ω₂⁻¹).val.val • (Hom.ofIsogeny φ_B').pointMap pk.Q_A) →
        χ = ψ' := by
    rintro χ ⟨hχ_deg, hχ_P, hχ_Q⟩
    refine isogeny_eq_of_degree_mul_four_lt_sq (N := 2 ^ a) (by positivity) htors_EB
      (hχ_deg.trans hdeg_ψ'.symm) (hχ_deg ▸ four_mul_degree_lt_sq S.ha w.hq_lt w.hcop) ?_
    -- Show `χ` and `ψ'` agree on the basis `b2 0 = φ_B(P₀)` and `b2 1 = φ_B(Q₀)`, hence on all
    -- `E_B[2^a]`.
    have hlin : (Hom.ofIsogeny χ).torsionLinearMap (2 ^ a) =
        (Hom.ofIsogeny ψ').torsionLinearMap (2 ^ a) := by
      refine b2.ext fun i => ?_
      fin_cases i
      · have hP_smul : (r.ω₂ : ZMod (2 ^ a)) • ((Hom.ofIsogeny χ).torsionLinearMap (2 ^ a) (b2 0)) =
            (r.ω₂ : ZMod (2 ^ a)) • ((Hom.ofIsogeny ψ').torsionLinearMap (2 ^ a) (b2 0)) := by
          apply Subtype.ext
          rw [← LinearMap.map_smul, ← LinearMap.map_smul, Hom.torsionLinearMap_apply,
            Hom.torsionLinearMap_apply, ← zmod_val_nsmul_eq_smul]
          simp only [b2, Module.Basis.map_apply, e2, torsionEquivOfCoprime,
            LinearEquiv.coe_ofLinearMap, Hom.torsionLinearMap_apply]
          exact hχ_P.trans hP_act.symm
        have hcancel := congrArg (fun x => (r.ω₂⁻¹ : (ZMod (2 ^ a))ˣ).val • x) hP_smul
        rw [smul_smul, smul_smul, Units.inv_mul, one_smul, one_smul] at hcancel
        exact hcancel
      · have hQ_smul : (r.ω₂⁻¹ : (ZMod (2 ^ a))ˣ).val •
              ((Hom.ofIsogeny χ).torsionLinearMap (2 ^ a) (b2 1)) =
            (r.ω₂⁻¹ : (ZMod (2 ^ a))ˣ).val •
              ((Hom.ofIsogeny ψ').torsionLinearMap (2 ^ a) (b2 1)) := by
          apply Subtype.ext
          rw [← LinearMap.map_smul, ← LinearMap.map_smul, Hom.torsionLinearMap_apply,
            Hom.torsionLinearMap_apply, ← zmod_val_nsmul_eq_smul]
          simp only [b2, Module.Basis.map_apply, e2, torsionEquivOfCoprime,
            LinearEquiv.coe_ofLinearMap, Hom.torsionLinearMap_apply]
          exact hχ_Q.trans hQ_act.symm
        have hcancel := congrArg (fun x => (r.ω₂ : ZMod (2 ^ a)) • x) hQ_smul
        rw [smul_smul, smul_smul, Units.mul_inv, one_smul, one_smul] at hcancel
        exact hcancel
    intro T
    have hT := congrArg (fun L => (L T).1) hlin
    simpa only [Hom.torsionLinearMap_apply] using hT
  -- Shared-secret recovery `([δ₅] ψ'(X_B), [δ₅] ψ'(Y_B)) = (X_AB, Y_AB)`.
  have hX_rec :
      δ₅.val.val • (Hom.ofIsogeny ψ').pointMap
          ((r.D₅.1 0 0).val • (Hom.ofIsogeny φ_B).pointMap S.X₀.1 +
            (r.D₅.1 0 1).val • (Hom.ofIsogeny φ_B).pointMap S.Y₀.1) =
        (r.D₅.1 0 0).val • (Hom.ofIsogeny φ_B').pointMap pk.X_A +
          (r.D₅.1 0 1).val • (Hom.ofIsogeny φ_B').pointMap pk.Y_A := by
    rw [Hom.pointMap_add, Hom.pointMap_nsmul, Hom.pointMap_nsmul, hcomm_pt, hcomm_pt, smul_add,
      smul_comm δ₅.val.val, smul_comm δ₅.val.val]
    simp only [pk, pokePublicKeyOfIsogeny, Hom.pointMap_nsmul]
    rfl
  have hY_rec :
      δ₅.val.val • (Hom.ofIsogeny ψ').pointMap
          ((r.D₅.1 1 0).val • (Hom.ofIsogeny φ_B).pointMap S.X₀.1 +
            (r.D₅.1 1 1).val • (Hom.ofIsogeny φ_B).pointMap S.Y₀.1) =
        (r.D₅.1 1 0).val • (Hom.ofIsogeny φ_B').pointMap pk.X_A +
          (r.D₅.1 1 1).val • (Hom.ofIsogeny φ_B').pointMap pk.Y_A := by
    rw [Hom.pointMap_add, Hom.pointMap_nsmul, Hom.pointMap_nsmul, hcomm_pt, hcomm_pt, smul_add,
      smul_comm δ₅.val.val, smul_comm δ₅.val.val]
    simp only [pk, pokePublicKeyOfIsogeny, Hom.pointMap_nsmul]
    rfl
  rw [hcore]
  rw [pokeRecoverSecret_of_unique sk _ ψ' hdeg_ψ' hP_act hQ_act huniq, hX_rec, hY_rec]

/-- **Perfect correctness of POKÉ PKE** (`main.tex:535`): for every valid keypair `(pk, sk)`
generated from a secret isogeny witness `w`, every message `m : BitString n`, every coin tuple
`r : PokeCoins a b c`, and every `kdf`, decrypting `pokeEncryptDet S kdf pk m r` returns
`some m`. -/
theorem poke_decrypt_encryptDet (S : PokeSetup F p a b c n) (w : PokeIsogenyWitness S)
    (α₂ β₂ : (ZMod (2 ^ a))ˣ) (γ₃ : (ZMod (3 ^ b))ˣ) (δ₅ : (ZMod (5 ^ c))ˣ)
    (kdf : PokeSharedSecret F → BitString n) (m : BitString n) (r : PokeCoins a b c) :
    let pk := pokePublicKeyOfIsogeny S w α₂ β₂ γ₃ δ₅
    let sk : PokeSecretKey a c := ⟨w.q, α₂, β₂, δ₅⟩
    pokeDecrypt kdf sk (pokeEncryptDet S kdf pk m r) = some m := by
  simp only [pokeDecrypt, pokeEncryptDet, poke_recoverSecret_eq_some, Option.map_some,
    Option.some.injEq]
  exact BitString.add_cancel_right m _

/-- Every supported keypair of `pokeExplicitCoinPKE` decrypts every message and coin with zero
error, so `pokeExplicitCoinPKE` is `0`-correct (`DeltaCorrect 0`). -/
theorem poke_perfect_on_support (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n)
    (pk : PokePublicKey F) (sk : PokeSecretKey a c)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (pokeExplicitCoinPKE S sampleIsog kdf).keyGen).support)
    (m : BitString n) (r : PokeCoins a b c) :
    (pokeExplicitCoinPKE S sampleIsog kdf).dec sk
      ((pokeExplicitCoinPKE S sampleIsog kdf).encDet pk m r) = some m := by
  simp only [pokeExplicitCoinPKE, pokeKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨w, -, α₂, -, β₂, -, γ₃, -, δ₅, -, hpair⟩ := hkeys
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  exact poke_decrypt_encryptDet S w α₂ β₂ γ₃ δ₅ kdf m r

/-- **`0`-correctness (`DeltaCorrect 0`) of POKÉ PKE** (`main.tex:535`). -/
theorem poke_deltaCorrect_zero (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n) :
    (pokeExplicitCoinPKE S sampleIsog kdf).DeltaCorrect 0 :=
  ExplicitCoinPKE.deltaCorrect_zero_of_perfect _ fun pk sk hkeys m r _ =>
    poke_perfect_on_support S sampleIsog kdf pk sk hkeys m r

/-- **Counterexample for the swapped `(S₀, R₀)` order in Algorithm 1 line 394 / Figure 2 line 456**:
when `R_A = [γ₃] ψ(S₀)` and `S_A = [γ₃] ψ(R₀)` (swapped relative to Section 3.1 line 254 and
Problem 1 line 487), the kernel `⟨R_A + [0] S_A⟩ = ⟨ψ(S₀)⟩` fails to equal the pushforward kernel
`ψ(⟨R₀ + [0] S₀⟩) = ⟨ψ(R₀)⟩`. -/
theorem poke_alg1_swapped_kernel_counterexample (S : PokeSetup F p a b c n)
    (w : PokeIsogenyWitness S) (γ₃ : (ZMod (3 ^ b))ˣ) :
    let _ : S.E₀.IsElliptic := S.isElliptic
    let _ : w.E_A.IsElliptic := w.isElliptic
    let f := (Hom.ofIsogeny w.ψ).pointMap
    let R_A_swap := γ₃.val.val • f S.S₀.1
    let S_A_swap := γ₃.val.val • f S.R₀.1
    AddSubgroup.zmultiples (R_A_swap + (0 : ZMod (3 ^ b)).val • S_A_swap) ≠
      (AddSubgroup.zmultiples (S.R₀ + (0 : ZMod (3 ^ b)) • S.S₀).1).map
        (Hom.ofIsogeny w.ψ).pointMapHom := by
  let : S.E₀.IsElliptic := S.isElliptic
  let : w.E_A.IsElliptic := w.isElliptic
  have : NeZero (3 ^ b) := ⟨by positivity⟩
  intro _ _ f R_A_swap S_A_swap heq
  have hmem : R_A_swap ∈ (AddSubgroup.zmultiples S.R₀.1).map (Hom.ofIsogeny w.ψ).pointMapHom := by
    have h0 : R_A_swap + (0 : ZMod (3 ^ b)).val • S_A_swap = R_A_swap := by simp
    have hs0 : (S.R₀ + (0 : ZMod (3 ^ b)) • S.S₀).1 = S.R₀.1 := by rw [zero_smul, add_zero]
    rw [← hs0, ← heq, h0]
    exact AddSubgroup.mem_zmultiples R_A_swap
  rcases hmem with ⟨P, ⟨k, hk⟩, hP⟩
  have hcop3 : Nat.Coprime w.ψ.degree (3 ^ b) := by
    rw [w.hdeg]
    exact (w.hcop.coprime_dvd_right (by norm_num : 3 ∣ 30)).pow_right b
  let e3 := torsionEquivOfCoprime w.ψ (3 ^ b) hcop3
  have h1 : e3 ((k : ZMod (3 ^ b)) • S.R₀) = e3 ((γ₃ : ZMod (3 ^ b)) • S.S₀) := by
    apply Subtype.ext
    have hL : (e3 ((k : ZMod (3 ^ b)) • S.R₀)).1 = f P := by
      rw [← hk]
      simp only [e3, torsionEquivOfCoprime, LinearEquiv.coe_ofLinearMap, Hom.torsionLinearMap_apply,
        f]
      congr 1
      have hz : ((k : ZMod (3 ^ b)) • S.R₀).1 = k • S.R₀.1 := by
        rw [Int.cast_smul_eq_zsmul]
        rfl
      exact hz
    have hR : (e3 ((γ₃ : ZMod (3 ^ b)) • S.S₀)).1 = R_A_swap := by
      simp only [e3, torsionEquivOfCoprime, LinearEquiv.coe_ofLinearMap, map_smul, R_A_swap, f]
      rw [← zmod_val_nsmul_eq_smul, Hom.torsionLinearMap_apply]
    rw [hL, hR]
    simpa [Hom.pointMapHom_apply, f] using hP
  have h2 : (k : ZMod (3 ^ b)) • S.R₀ = (γ₃ : ZMod (3 ^ b)) • S.S₀ := e3.injective h1
  have hcoord := congrArg (fun x => S.basis3.repr x 1) h2
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, PokeSetup.R₀, PokeSetup.S₀,
    Module.Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    smul_eq_mul, mul_zero, mul_one] at hcoord
  have h3b_gt : 1 < 3 ^ b := by
    calc 1 < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) S.hb
  have : Nontrivial (ZMod (3 ^ b)) := ZMod.nontrivial_iff.mpr (by omega)
  exact Units.ne_zero γ₃ hcoord.symm

end Correctness

end Papers.arxiv_2608_06826
