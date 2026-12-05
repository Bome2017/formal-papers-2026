module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Domunco, Andis Draguns, Philip Torr,
   Isaac Robinson, Christian Schroeder de Witt, "Exploring the Cryptographic Limits of
   Transformer Networks", arXiv:2606.29389, https://arxiv.org/abs/2606.29389. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.Hash.Keccak
public import CslibFrontier.Crypto.Primitives.Hash.Keccak.Circuit
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_29389.Defs
import Batteries.Data.Vector.Lemmas
import Mathlib.Tactic.Ring

/-!
# Keccak Permutation and Sponge Construction

This module formalizes Section 2.6 (`bg:keccak`) and Appendix A (`app:keccak_def`) of Domunco,
Draguns, Torr, Robinson, and Schroeder de Witt, *Exploring the Cryptographic Limits of
Transformer Networks* (`arXiv:2606.29389`), bridging the parameterized Keccak-`f[25 · 2^l]`
family and its absorb/squeeze sponge algorithms directly to `Cslib.Crypto.Keccak` and
`Cslib.Crypto.Sponge`.

## Main definitions

* `Papers.arxiv_2606_29389.keccakFlatIdx`, `keccakFlatX`, `keccakFlatY`, `keccakFlatZ`:
  bijection between 3D coordinates `(x, y, z) ∈ Fin 5 × Fin 5 × Fin (2^l)` and 1D state indices
  `s[w(5y + x) + z] = a[x][y][z]` (Appendix A, line 637).
* `Papers.arxiv_2606_29389.keccakTheta`, `keccakRho`, `keccakPi`, `keccakChi`, `keccakIota`,
  `keccakRound`, `keccakF`: parameterized Keccak-`f[25 · 2^l]` step mappings and round iteration
  (Appendix A, lines 640–678).
* `Papers.arxiv_2606_29389.keccakRcBit`, `keccakRCBit`, `keccakIsZeroRC`, `zeroRCCount`:
  `GF(2)[X]` round constants `rc[t]` and `RC[i_r]`.
* `Papers.arxiv_2606_29389.keccakAbsorb`, `keccakSqueeze`, `keccakSponge`:
  Algorithms 2 and 3 (Absorb and Squeeze phases, Section 2.6 and Appendix A).

## Main results

* `Papers.arxiv_2606_29389.keccakRcBit_eq_poly_coeff_zero`:
  verifies the LFSR bit `keccakRcBit t` equals the constant term of
  `X^t mod (X^8 + X^6 + X^5 + X^4 + 1)` in `GF(2)[X]`.
* `Papers.arxiv_2606_29389.keccakF_six_24_eq_cslib`:
  at `l = 6` (`w = 64`) and `nRounds = 24`, `keccakF` coincides identically with FIPS 202
  `Cslib.Crypto.Keccak.keccakP1600Rounds24`.
* `Papers.arxiv_2606_29389.keccakPad10star1_spec`:
  `pad10*1` adds between `2` and `r + 1` bits and aligns the message length to a multiple of `r`.
* `Papers.arxiv_2606_29389.splitKeccakState_keccakAbsorb`,
  `ofFn_keccakSponge_eq_cslib`:
  semantic equivalence of `keccakAbsorb` and `keccakSponge` with `Cslib.Crypto.Sponge`.
-/

public section

namespace Papers.arxiv_2606_29389

open Cslib

/-! ### 1. State Indexing and Parameterized Keccak-f[25 · 2^l] (Appendix A) -/

/-- State width `b = 25 * 2^l` of Keccak-`f` with word size `w = 2^l` (Appendix A, line 626). -/
abbrev keccakStateBits (l : ℕ) : ℕ := 25 * 2 ^ l

/-- Positivity of the Keccak word size `w = 2^l`. -/
private theorem keccakWord_pos (l : ℕ) : 0 < 2 ^ l :=
  Nat.pow_pos (by decide)

/-- Positivity of the Keccak state width `25 * 2^l`. -/
theorem keccakStateBits_pos (l : ℕ) : 0 < keccakStateBits l := by
  have := keccakWord_pos l
  unfold keccakStateBits
  omega

/-- Flatten 3D Keccak coordinates `(x, y, z)` to 1D index `w * (5 * y + x) + z`
(Appendix A, line 637). -/
@[expose]
def keccakFlatIdx (l : ℕ) (x y : Fin 5) (z : Fin (2 ^ l)) : Fin (keccakStateBits l) :=
  ⟨2 ^ l * (5 * y.val + x.val) + z.val, by
    have hxy : 5 * y.val + x.val + 1 ≤ 25 := by omega
    calc 2 ^ l * (5 * y.val + x.val) + z.val
        < 2 ^ l * (5 * y.val + x.val) + 2 ^ l := Nat.add_lt_add_left z.isLt _
      _ = 2 ^ l * (5 * y.val + x.val + 1) := by ring
      _ ≤ 2 ^ l * 25 := Nat.mul_le_mul_left (2 ^ l) hxy
      _ = 25 * 2 ^ l := Nat.mul_comm _ _⟩

/-- Recover `x ∈ Fin 5` from a flat Keccak state index. -/
@[expose]
def keccakFlatX (l : ℕ) (i : Fin (keccakStateBits l)) : Fin 5 :=
  ⟨(i.val / 2 ^ l) % 5, Nat.mod_lt _ (by decide)⟩

/-- Recover `y ∈ Fin 5` from a flat Keccak state index. -/
@[expose]
def keccakFlatY (l : ℕ) (i : Fin (keccakStateBits l)) : Fin 5 :=
  ⟨(i.val / 2 ^ l) / 5, by
    have hlane : i.val / 2 ^ l < 25 :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm 25 (2 ^ l)))
    omega⟩

/-- Recover `z ∈ Fin (2^l)` from a flat Keccak state index. -/
@[expose]
def keccakFlatZ (l : ℕ) (i : Fin (keccakStateBits l)) : Fin (2 ^ l) :=
  ⟨i.val % 2 ^ l, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Recovering `x` from `keccakFlatIdx l x y z` returns `x`. -/
@[simp]
theorem keccakFlatX_flatIdx (l : ℕ) (x y : Fin 5) (z : Fin (2 ^ l)) :
    keccakFlatX l (keccakFlatIdx l x y z) = x := by
  apply Fin.ext
  unfold keccakFlatX keccakFlatIdx
  have hw : 0 < 2 ^ l := keccakWord_pos l
  have hdiv : (2 ^ l * (5 * y.val + x.val) + z.val) / 2 ^ l = 5 * y.val + x.val := by
    rw [Nat.mul_comm (2 ^ l), Nat.add_comm, Nat.add_mul_div_right _ _ hw,
      Nat.div_eq_of_lt z.isLt, Nat.zero_add]
  dsimp only
  rw [hdiv]
  omega

/-- Recovering `y` from `keccakFlatIdx l x y z` returns `y`. -/
@[simp]
theorem keccakFlatY_flatIdx (l : ℕ) (x y : Fin 5) (z : Fin (2 ^ l)) :
    keccakFlatY l (keccakFlatIdx l x y z) = y := by
  apply Fin.ext
  unfold keccakFlatY keccakFlatIdx
  have hw : 0 < 2 ^ l := keccakWord_pos l
  have hdiv : (2 ^ l * (5 * y.val + x.val) + z.val) / 2 ^ l = 5 * y.val + x.val := by
    rw [Nat.mul_comm (2 ^ l), Nat.add_comm, Nat.add_mul_div_right _ _ hw,
      Nat.div_eq_of_lt z.isLt, Nat.zero_add]
  dsimp only
  rw [hdiv]
  omega

/-- Recovering `z` from `keccakFlatIdx l x y z` returns `z`. -/
@[simp]
theorem keccakFlatZ_flatIdx (l : ℕ) (x y : Fin 5) (z : Fin (2 ^ l)) :
    keccakFlatZ l (keccakFlatIdx l x y z) = z := by
  apply Fin.ext
  unfold keccakFlatZ keccakFlatIdx
  dsimp only
  rw [Nat.mul_comm (2 ^ l), Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.isLt]

/-- Re-flattening the recovered `(x, y, z)` coordinates gives back `i`. -/
@[simp]
theorem keccakFlatIdx_flat (l : ℕ) (i : Fin (keccakStateBits l)) :
    keccakFlatIdx l (keccakFlatX l i) (keccakFlatY l i) (keccakFlatZ l i) = i := by
  apply Fin.ext
  unfold keccakFlatIdx keccakFlatX keccakFlatY keccakFlatZ
  dsimp only
  have h5 : 5 * (i.val / 2 ^ l / 5) + i.val / 2 ^ l % 5 = i.val / 2 ^ l :=
    Nat.div_add_mod (i.val / 2 ^ l) 5
  rw [h5]
  exact Nat.div_add_mod i.val (2 ^ l)

/-- `keccakFlatIdx l` is injective in `(x, y, z)`. -/
theorem keccakFlatIdx_injective (l : ℕ) {x₁ y₁ x₂ y₂ : Fin 5} {z₁ z₂ : Fin (2 ^ l)}
    (h : keccakFlatIdx l x₁ y₁ z₁ = keccakFlatIdx l x₂ y₂ z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg (keccakFlatX l) h
  · simpa using congrArg (keccakFlatY l) h
  · simpa using congrArg (keccakFlatZ l) h

/-- The 11 state indices XORed together by `θ` for output position `(x, y, z)`
(Appendix A, Eq. line 645):
- `0`: `(x, y, z)`,
- `1..5`: `(x - 1 mod 5, y', z)` for `y' = 0..4`,
- `6..10`: `(x + 1 mod 5, y', z - 1 mod 2^l)` for `y' = 0..4`. -/
@[expose]
def thetaInputs (l : ℕ) (x y : Fin 5) (z : Fin (2 ^ l)) (k : Fin 11) :
    Fin (keccakStateBits l) :=
  if h0 : k.val = 0 then
    keccakFlatIdx l x y z
  else if h1 : k.val ≤ 5 then
    keccakFlatIdx l ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
      ⟨k.val - 1, by omega⟩ z
  else
    keccakFlatIdx l ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      ⟨k.val - 6, by omega⟩
      ⟨(z.val + 2 ^ l - 1) % 2 ^ l, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- The 11 input wires to each `θ` parity gate are pairwise distinct. -/
theorem thetaInputs_injective (l : ℕ) (x y : Fin 5) (z : Fin (2 ^ l)) :
    Function.Injective (thetaInputs l x y z) := by
  intro k₁ k₂ hk
  unfold thetaInputs at hk
  split_ifs at hk with h1 h2 h3 h4 h5 h6
  · apply Fin.ext; omega
  · have hx := (keccakFlatIdx_injective l hk).1
    have hxv := congrArg Fin.val hx; dsimp at hxv; omega
  · have hx := (keccakFlatIdx_injective l hk).1
    have hxv := congrArg Fin.val hx; dsimp at hxv; omega
  · have hx := (keccakFlatIdx_injective l hk).1
    have hxv := congrArg Fin.val hx; dsimp at hxv; omega
  · have hy := (keccakFlatIdx_injective l hk).2.1
    have hyv := congrArg Fin.val hy; dsimp at hyv
    apply Fin.ext; omega
  · have hx := (keccakFlatIdx_injective l hk).1
    have hxv := congrArg Fin.val hx; dsimp at hxv; omega
  · have hx := (keccakFlatIdx_injective l hk).1
    have hxv := congrArg Fin.val hx; dsimp at hxv; omega
  · have hx := (keccakFlatIdx_injective l hk).1
    have hxv := congrArg Fin.val hx; dsimp at hxv; omega
  · have hy := (keccakFlatIdx_injective l hk).2.1
    have hyv := congrArg Fin.val hy; dsimp at hyv
    apply Fin.ext; omega

/-- Keccak step mapping `θ` on `BitString (25 * 2^l)` (Appendix A, Eq. line 645). -/
@[expose]
def keccakTheta (l : ℕ) (s : BitString (keccakStateBits l)) : BitString (keccakStateBits l) :=
  fun i ↦ Cslib.parity 11 (fun k ↦ s (thetaInputs l (keccakFlatX l i) (keccakFlatY l i)
    (keccakFlatZ l i) k))

/-- Matrix step `(x, y) ↦ (y, (2 * x + 3 * y) % 5)` in `GF(5)^2` defining `ρ` and `π`
(Appendix A, lines 653 and 660). -/
@[expose]
def keccakMatrixStep (p : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (p.2, ⟨(2 * p.1.val + 3 * p.2.val) % 5, Nat.mod_lt _ (by decide)⟩)

/-- Triangular rotation offset `(t + 1) * (t + 2) / 2` for lane `(x, y)` determined by the
orbit `M^t (1, 0) = (x, y)` for `0 ≤ t < 24`, and `0` for `(0, 0)` (Appendix A, lines 649–655). -/
@[expose]
def keccakRhoOffset (x y : Fin 5) : ℕ :=
  match ((List.range 24).find? fun t ↦ keccakMatrixStep^[t] (1, 0) == (x, y)) with
  | some t => (t + 1) * (t + 2) / 2
  | none => 0

/-- For every lane `(x, y) ∈ Fin 5 × Fin 5`, the triangular offset `keccakRhoOffset x y` reduced
modulo 64 equals FIPS 202's `Cslib.Crypto.Keccak.rotationOffset x y`. -/
theorem keccakRhoOffset_mod_64_eq_cslib (x y : Fin 5) :
    keccakRhoOffset x y % 64 = Cslib.Crypto.Keccak.rotationOffset x y := by
  revert x y
  decide

/-- Wire source index for Keccak step `ρ`: `z ↦ z - offset mod 2^l` (Appendix A, Eq. line 650). -/
@[expose]
def keccakRhoSource (l : ℕ) (i : Fin (keccakStateBits l)) : Fin (keccakStateBits l) :=
  let x := keccakFlatX l i
  let y := keccakFlatY l i
  let z := keccakFlatZ l i
  let off := keccakRhoOffset x y % 2 ^ l
  keccakFlatIdx l x y ⟨(z.val + 2 ^ l - off) % 2 ^ l, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Keccak step mapping `ρ` (pure lane-wise cyclic rotation; Appendix A, Eq. line 650). -/
@[expose]
def keccakRho (l : ℕ) (s : BitString (keccakStateBits l)) : BitString (keccakStateBits l) :=
  s ∘ keccakRhoSource l

/-- Wire source index for Keccak step `π`: `(x, y) ↦ (x + 3y mod 5, x)` (Appendix A, Eq. 659). -/
@[expose]
def keccakPiSource (l : ℕ) (i : Fin (keccakStateBits l)) : Fin (keccakStateBits l) :=
  let x := keccakFlatX l i
  let y := keccakFlatY l i
  let z := keccakFlatZ l i
  keccakFlatIdx l ⟨(x.val + 3 * y.val) % 5, Nat.mod_lt _ (by decide)⟩ x z

/-- Matrix-inverse identity verifying that `keccakPiSource` matches Appendix A Eq. (659):
`keccakMatrixStep (x', y') = (x, y)` iff `(x', y') = ((x + 3y) mod 5, x)`. -/
theorem keccakMatrixStep_iff_piSource (x y x' y' : Fin 5) :
    keccakMatrixStep (x', y') = (x, y) ↔
      x' = ⟨(x.val + 3 * y.val) % 5, Nat.mod_lt _ (by decide)⟩ ∧ y' = x := by
  revert x y x' y'
  decide

/-- Keccak step mapping `π` (pure lane permutation; Appendix A, Eq. line 659). -/
@[expose]
def keccakPi (l : ℕ) (s : BitString (keccakStateBits l)) : BitString (keccakStateBits l) :=
  s ∘ keccakPiSource l

/-- Combined zero-layer wire permutation `ρ ∘ π` (`keccakPi l (keccakRho l s) = s ∘ ...`). -/
@[expose]
def keccakRhoPiSource (l : ℕ) (i : Fin (keccakStateBits l)) : Fin (keccakStateBits l) :=
  keccakRhoSource l (keccakPiSource l i)

/-- Composing `π` after `ρ` is a single wire permutation `keccakRhoPiSource l`. -/
theorem keccakPi_keccakRho (l : ℕ) (s : BitString (keccakStateBits l)) :
    keccakPi l (keccakRho l s) = s ∘ keccakRhoPiSource l := rfl

/-- Keccak nonlinear step mapping `χ`: `a[x] ← a[x] ⊕ (¬a[x+1] ∧ a[x+2])`
(Appendix A, Eq. line 667). -/
@[expose]
def keccakChi (l : ℕ) (s : BitString (keccakStateBits l)) : BitString (keccakStateBits l) :=
  fun i ↦
    let x := keccakFlatX l i
    let y := keccakFlatY l i
    let z := keccakFlatZ l i
    let i1 := keccakFlatIdx l ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ y z
    let i2 := keccakFlatIdx l ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ y z
    s i ^^ (!(s i1) && s i2)

/-- 8-bit LFSR state representing `X^t mod (X^8 + X^6 + X^5 + X^4 + 1)` in `GF(2)[X]`
(Appendix A, line 675). -/
@[expose]
def keccakRcLfsr : ℕ → BitVec 8
  | 0 => 1#8
  | t + 1 =>
    let r := keccakRcLfsr t
    if r.getLsbD 7 then (r <<< 1) ^^^ 0x71#8 else r <<< 1

/-- Round-constant bit `rc[t] = (X^t mod (X^8 + X^6 + X^5 + X^4 + 1)) mod X` in `GF(2)[X]`
(Appendix A, line 675). -/
@[expose]
def keccakRcBit (t : ℕ) : Bool :=
  (keccakRcLfsr t).getLsbD 0

/-- Polynomial representation of an 8-bit vector over `GF(2) = ZMod 2`. -/
noncomputable def bitVec8ToPoly (v : BitVec 8) : Polynomial (ZMod 2) :=
  ∑ k : Fin 8, if v.getLsbD k.val then Polynomial.X ^ k.val else 0

/-- The Keccak modulus polynomial `m(X) = X^8 + X^6 + X^5 + X^4 + 1 ∈ GF(2)[X]`
(Appendix A, line 675). -/
noncomputable def keccakRcModPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 8 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + 1

private theorem coeff_bitVec8ToPoly (v : BitVec 8) (n : ℕ) :
    (bitVec8ToPoly v).coeff n = if n < 8 then if v.getLsbD n then 1 else 0 else 0 := by
  unfold bitVec8ToPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < 8
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · split_ifs <;> simp [Polynomial.coeff_X_pow]
    · intro b _ hb
      have hne : n ≠ b.val := fun heq ↦ hb (Fin.ext heq.symm)
      split_ifs <;> simp [Polynomial.coeff_X_pow, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro b _
    have hne : n ≠ b.val := fun heq ↦ hn (heq ▸ b.isLt)
    split_ifs <;> simp [Polynomial.coeff_X_pow, hne]

private theorem coeff_keccakRcModPoly (n : ℕ) :
    keccakRcModPoly.coeff n =
      if n = 8 ∨ n = 6 ∨ n = 5 ∨ n = 4 ∨ n = 0 then 1 else 0 := by
  unfold keccakRcModPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases h8 : n = 8
  · subst h8; decide
  · by_cases h6 : n = 6
    · subst h6; decide
    · by_cases h5 : n = 5
      · subst h5; decide
      · by_cases h4 : n = 4
        · subst h4; decide
        · by_cases h0 : n = 0
          · subst h0; decide
          · simp [h8, h6, h5, h4, h0]

private theorem natDegree_keccakRcModPoly : keccakRcModPoly.natDegree = 8 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_keccakRcModPoly]
    have : ¬ (n = 8 ∨ n = 6 ∨ n = 5 ∨ n = 4 ∨ n = 0) := by omega
    simp [this]
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [coeff_keccakRcModPoly]; decide)

private theorem monic_keccakRcModPoly : keccakRcModPoly.Monic := by
  unfold Polynomial.Monic Polynomial.leadingCoeff
  rw [natDegree_keccakRcModPoly, coeff_keccakRcModPoly]
  decide

private theorem degree_bitVec8ToPoly_lt (v : BitVec 8) :
    (bitVec8ToPoly v).degree < keccakRcModPoly.degree := by
  rw [Polynomial.degree_eq_natDegree monic_keccakRcModPoly.ne_zero, natDegree_keccakRcModPoly]
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  rw [coeff_bitVec8ToPoly]
  have hge : ¬ n < 8 := by omega
  simp [hge]

private theorem bitVec8ToPoly_step (v : BitVec 8) :
    bitVec8ToPoly (if v.getLsbD 7 then (v <<< 1) ^^^ 0x71#8 else v <<< 1) =
      Polynomial.modByMonic (Polynomial.X * bitVec8ToPoly v) keccakRcModPoly := by
  have hmul : Polynomial.X * bitVec8ToPoly v =
      bitVec8ToPoly (if v.getLsbD 7 then (v <<< 1) ^^^ 0x71#8 else v <<< 1) +
        (if v.getLsbD 7 then keccakRcModPoly else 0) := by
    ext n
    rw [Polynomial.coeff_add]
    cases n with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, coeff_bitVec8ToPoly]
      simp only [Nat.zero_lt_succ, ↓reduceIte]
      cases h7 : v.getLsbD 7
      · simp
      · simp [coeff_keccakRcModPoly, show (1 : ZMod 2) + 1 = 0 by decide]
    | succ m =>
      rw [Polynomial.coeff_X_mul, coeff_bitVec8ToPoly, coeff_bitVec8ToPoly]
      by_cases hm7 : m < 7
      · have hm8 : m < 8 := by omega
        have hms8 : m + 1 < 8 := by omega
        simp only [hm8, hms8, ↓reduceIte]
        have hshift : (v <<< 1).getLsbD (m + 1) = v.getLsbD m := by
          rw [BitVec.getLsbD_shiftLeft]
          simp only [show m + 1 < 8 by omega, show ¬ m + 1 < 1 by omega, decide_true,
            decide_false, Bool.not_false, Bool.and_self, Bool.true_and, Nat.add_sub_cancel]
        cases h7 : v.getLsbD 7
        · simp only [Bool.false_eq_true, ↓reduceIte, hshift, Polynomial.coeff_zero, add_zero]
        · simp only [↓reduceIte, BitVec.getLsbD_xor, hshift, coeff_keccakRcModPoly]
          cases hvm : v.getLsbD m <;> interval_cases m <;> decide
      · by_cases hm : m = 7
        · subst hm
          have h78 : (7 : ℕ) < 8 := by decide
          have h88 : ¬ (8 : ℕ) < 8 := by decide
          simp only [h78, h88, ↓reduceIte]
          cases h7 : v.getLsbD 7 <;> simp [coeff_keccakRcModPoly]
        · have hm8 : ¬ m < 8 := by omega
          have hms8 : ¬ m + 1 < 8 := by omega
          simp only [hm8, hms8, ↓reduceIte]
          cases h7 : v.getLsbD 7
          · simp
          · have hne : ¬ (m + 1 = 8 ∨ m + 1 = 6 ∨ m + 1 = 5 ∨ m + 1 = 4 ∨ m + 1 = 0) := by omega
            simp only [↓reduceIte, coeff_keccakRcModPoly, hne, zero_add]
  rw [hmul, Polynomial.add_modByMonic]
  have hself := (Polynomial.modByMonic_eq_self_iff monic_keccakRcModPoly).2
    (degree_bitVec8ToPoly_lt (if v.getLsbD 7 then (v <<< 1) ^^^ 0x71#8 else v <<< 1))
  rw [hself]
  cases v.getLsbD 7 <;> simp [Polynomial.modByMonic_self monic_keccakRcModPoly]

/-- Polynomial-remainder verification of `keccakRcLfsr`: for every `t : ℕ`,
`bitVec8ToPoly (keccakRcLfsr t) = Polynomial.modByMonic (X^t) keccakRcModPoly` in `GF(2)[X]`. -/
theorem bitVec8ToPoly_keccakRcLfsr (t : ℕ) :
    bitVec8ToPoly (keccakRcLfsr t) =
      Polynomial.modByMonic (Polynomial.X ^ t : Polynomial (ZMod 2)) keccakRcModPoly := by
  induction t with
  | zero =>
    have h1 : bitVec8ToPoly 1#8 = 1 := by
      ext n
      rw [coeff_bitVec8ToPoly, Polynomial.coeff_one]
      by_cases hn : n < 8
      · simp only [hn, ↓reduceIte]
        interval_cases n <;> decide
      · have hne : n ≠ 0 := by omega
        simp [hn, hne]
    change bitVec8ToPoly 1#8 = _
    rw [h1, pow_zero]
    symm
    rw [Polynomial.modByMonic_eq_self_iff monic_keccakRcModPoly, Polynomial.degree_one,
      Polynomial.degree_eq_natDegree monic_keccakRcModPoly.ne_zero, natDegree_keccakRcModPoly]
    decide
  | succ t ih =>
    change bitVec8ToPoly
      (if (keccakRcLfsr t).getLsbD 7 then (keccakRcLfsr t <<< 1) ^^^ 0x71#8
        else keccakRcLfsr t <<< 1) = _
    rw [bitVec8ToPoly_step, ih, pow_succ']
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ t : Polynomial (ZMod 2))
      keccakRcModPoly
    have hmul_eq : Polynomial.X * (Polynomial.X ^ t : Polynomial (ZMod 2)) =
        Polynomial.X * Polynomial.modByMonic (Polynomial.X ^ t) keccakRcModPoly +
          keccakRcModPoly *
            (Polynomial.X * Polynomial.divByMonic (Polynomial.X ^ t) keccakRcModPoly) := by
      calc Polynomial.X * (Polynomial.X ^ t : Polynomial (ZMod 2))
          = Polynomial.X * (Polynomial.modByMonic (Polynomial.X ^ t) keccakRcModPoly +
              keccakRcModPoly * Polynomial.divByMonic (Polynomial.X ^ t) keccakRcModPoly) := by
            rw [hdiv]
        _ = Polynomial.X * Polynomial.modByMonic (Polynomial.X ^ t) keccakRcModPoly +
            keccakRcModPoly *
              (Polynomial.X * Polynomial.divByMonic (Polynomial.X ^ t) keccakRcModPoly) := by
            ring
    have hzero :
        Polynomial.modByMonic
          (keccakRcModPoly *
            (Polynomial.X * Polynomial.divByMonic (Polynomial.X ^ t) keccakRcModPoly))
          keccakRcModPoly = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd monic_keccakRcModPoly).2 (dvd_mul_right _ _)
    rw [hmul_eq, Polynomial.add_modByMonic, hzero, add_zero]

/-- `keccakRcBit t` matches the constant term `(X^t mod (X^8 + X^6 + X^5 + X^4 + 1)) mod X`
in `GF(2)[X]` (Appendix A, line 675). -/
theorem keccakRcBit_eq_poly_coeff_zero (t : ℕ) :
    (Polynomial.modByMonic (Polynomial.X ^ t : Polynomial (ZMod 2)) keccakRcModPoly).coeff 0 =
      if keccakRcBit t then 1 else 0 := by
  rw [← bitVec8ToPoly_keccakRcLfsr t, coeff_bitVec8ToPoly]
  rfl

/-- Round-constant bit `RC[i_r][x][y][z]` for Keccak-`f[25 · 2^l]` (Appendix A, lines 672–676):
nonzero only on lane `(0, 0)` at positions `z = 2^j - 1` (`0 ≤ j ≤ l`), where it equals
`keccakRcBit (j + 7 * ir)`. -/
@[expose]
def keccakRCBit (l ir : ℕ) (i : Fin (keccakStateBits l)) : Bool :=
  if keccakFlatX l i = 0 ∧ keccakFlatY l i = 0 then
    (List.range (l + 1)).any fun j ↦
      decide ((keccakFlatZ l i).val = 2 ^ j - 1) && keccakRcBit (j + 7 * ir)
  else false

/-- Predicate asserting that round `ir` has an all-zero round constant `RC[ir] = 0` for
word-size parameter `l`. -/
@[expose]
def keccakIsZeroRC (l ir : ℕ) : Bool :=
  (List.range (l + 1)).all fun j ↦ !keccakRcBit (j + 7 * ir)

/-- `keccakIsZeroRC l ir = true` iff `keccakRCBit l ir i = false` for every state bit `i`. -/
theorem keccakIsZeroRC_eq_true_iff (l ir : ℕ) :
    keccakIsZeroRC l ir = true ↔ ∀ i : Fin (keccakStateBits l), keccakRCBit l ir i = false := by
  constructor
  · intro h i
    unfold keccakRCBit
    split_ifs with hxy
    · rw [List.any_eq_false]
      intro j hj
      have hall := List.all_eq_true.1 h j hj
      simp only [Bool.not_eq_true'] at hall
      simp [hall]
    · rfl
  · intro h
    rw [keccakIsZeroRC, List.all_eq_true]
    intro j hj
    have hjle : j ≤ l := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
    have hpow : 2 ^ j - 1 < 2 ^ l := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ j ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hjle
      omega
    let idx := keccakFlatIdx l 0 0 ⟨2 ^ j - 1, hpow⟩
    have hidx := h idx
    unfold keccakRCBit at hidx
    simp only [idx, keccakFlatX_flatIdx, keccakFlatY_flatIdx, keccakFlatZ_flatIdx,
      and_self, ↓reduceIte, List.any_eq_false] at hidx
    have hjf := hidx j hj
    simp only [decide_true, Bool.true_and] at hjf
    simp [Bool.eq_false_iff.2 hjf]

/-- Number of rounds `0 ≤ ir < nRounds` with `RC[ir] = 0`. -/
@[expose]
def zeroRCCount (l nRounds : ℕ) : ℕ :=
  ((List.range nRounds).filter (keccakIsZeroRC l)).length

/-- Step recurrence for `zeroRCCount`. -/
theorem zeroRCCount_succ (l n : ℕ) :
    zeroRCCount l (n + 1) = zeroRCCount l n + (if keccakIsZeroRC l n then 1 else 0) := by
  unfold zeroRCCount
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : keccakIsZeroRC l n <;> simp [h]

/-- At most `n` rounds among `0 .. n - 1` have a zero round constant. -/
theorem zeroRCCount_le (l n : ℕ) : zeroRCCount l n ≤ n := by
  unfold zeroRCCount
  exact (List.length_filter_le _ _).trans (by simp)

/-- Keccak round-constant step `ι` (Appendix A, line 672). -/
@[expose]
def keccakIota (l ir : ℕ) (s : BitString (keccakStateBits l)) : BitString (keccakStateBits l) :=
  fun i ↦ s i ^^ keccakRCBit l ir i

/-- Bit-level formula for `keccakIota`. -/
theorem keccakIota_bit (l ir : ℕ) (s : BitString (keccakStateBits l))
    (i : Fin (keccakStateBits l)) :
    keccakIota l ir s i = (s i ^^ keccakRCBit l ir i) := rfl

/-- One complete Keccak round `ι ∘ χ ∘ π ∘ ρ ∘ θ` (Appendix A, line 640). -/
@[expose]
def keccakRound (l ir : ℕ) (s : BitString (keccakStateBits l)) : BitString (keccakStateBits l) :=
  keccakIota l ir (keccakChi l (keccakPi l (keccakRho l (keccakTheta l s))))

/-- Step composition formula for `keccakRound`. -/
theorem keccakRound_eq_comp (l ir : ℕ) (s : BitString (keccakStateBits l)) :
    keccakRound l ir s =
      keccakIota l ir (keccakChi l (keccakPi l (keccakRho l (keccakTheta l s)))) := rfl

/-- `nRounds` rounds of Keccak-`f[25 · 2^l]` starting at round `0`. -/
@[expose]
def keccakF (l : ℕ) : ℕ → BitString (keccakStateBits l) → BitString (keccakStateBits l)
  | 0, s => s
  | n + 1, s => keccakRound l n (keccakF l n s)

/-- Zero rounds of `keccakF` act as the identity. -/
@[simp]
theorem keccakF_zero (l : ℕ) (s : BitString (keccakStateBits l)) :
    keccakF l 0 s = s := rfl

/-- Successor recurrence for `keccakF`. -/
@[simp]
theorem keccakF_succ (l n : ℕ) (s : BitString (keccakStateBits l)) :
    keccakF l (n + 1) s = keccakRound l n (keccakF l n s) := rfl

/-- Standard number of Keccak rounds `n_rounds = 12 + 2l` (Appendix A, line 678). -/
@[expose]
def standardKeccakRounds (l : ℕ) : ℕ := 12 + 2 * l

/-! ### 2. Exact Equivalence with FIPS 202 `Cslib.Crypto.Keccak.keccakP1600Rounds24` -/

/-- The 24 round constants generated by `keccakRCBit 6 ir` agree bit-for-bit with
`Cslib.Crypto.Keccak.roundConstants`. -/
theorem keccakRCBit_six_eq_cslib (ir : Fin 24) (z : Fin 64) :
    keccakRCBit 6 ir.val (keccakFlatIdx 6 0 0 z) =
      ((Cslib.Crypto.Keccak.roundConstants.getD ir.val 0).getLsbD z.val) := by
  revert ir z
  decide

private theorem stateBits_flatIdx (A : Cslib.Crypto.Keccak.State)
    (x y : Fin 5) (z : Fin 64) :
    Cslib.Crypto.Keccak.stateBits A (keccakFlatIdx 6 x y z) =
      (Cslib.Crypto.Keccak.getLane A x y).getLsbD z.val := by
  unfold Cslib.Crypto.Keccak.stateBits Cslib.Crypto.Keccak.getLane
    Cslib.Crypto.Keccak.laneIndex keccakFlatIdx
  have h1 : (Cslib.BitString.blocksEquiv (α := Bool) (m := 25) (k := 64)).symm
      (fun lane z ↦ (A.get lane).getLsbD z.val)
      ⟨64 * (5 * y.val + x.val) + z.val, by omega⟩ =
      (A.get (⟨5 * y.val + x.val, by omega⟩ : Fin 25)).getLsbD z.val := by
    have hfin : (⟨64 * (5 * y.val + x.val) + z.val, by omega⟩ : Fin 1600) =
        finProdFinEquiv ((⟨5 * y.val + x.val, by omega⟩ : Fin 25), z) := by
      apply Fin.ext
      simp [finProdFinEquiv]
      ring
    rw [hfin]
    have hblk := Cslib.BitString.block_blocksEquiv_symm
      (fun lane (z : Fin 64) ↦ (A.get lane).getLsbD z.val)
    have happ := congrFun (congrFun hblk (⟨5 * y.val + x.val, by omega⟩ : Fin 25)) z
    simpa [Cslib.BitString.block_apply] using happ
  exact h1

private theorem parity_eleven_eq (f : Fin 11 → Bool) :
    Cslib.parity 11 f =
      (f 0 ^^ (f 1 ^^ f 2 ^^ f 3 ^^ f 4 ^^ f 5 ^^
        (f 6 ^^ f 7 ^^ f 8 ^^ f 9 ^^ f 10))) := by
  rw [Cslib.parity, Cslib.parityOn_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (f 0 ^^ (f 1 ^^ (f 2 ^^ (f 3 ^^ (f 4 ^^ (f 5 ^^
    (f 6 ^^ (f 7 ^^ (f 8 ^^ (f 9 ^^ f 10)))))))))) = _
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;>
    cases f 5 <;> cases f 6 <;> cases f 7 <;> cases f 8 <;> cases f 9 <;> cases f 10 <;> rfl

private theorem keccak_six_eq_cslib_of_flat (f : BitString 1600) (B : Cslib.Crypto.Keccak.State)
    (h : ∀ (x y : Fin 5) (z : Fin 64),
      f (keccakFlatIdx 6 x y z) = (Cslib.Crypto.Keccak.getLane B x y).getLsbD z.val) :
    f = Cslib.Crypto.Keccak.stateBits B := by
  funext i
  rw [← keccakFlatIdx_flat 6 i, stateBits_flatIdx]
  exact h (keccakFlatX 6 i) (keccakFlatY 6 i) (keccakFlatZ 6 i)

private theorem keccakTheta_six_eq_cslib (A : Cslib.Crypto.Keccak.State) :
    keccakTheta 6 (Cslib.Crypto.Keccak.stateBits A) =
      Cslib.Crypto.Keccak.stateBits (Cslib.Crypto.Keccak.theta A) := by
  refine keccak_six_eq_cslib_of_flat _ _ fun x y z ↦ ?_
  unfold keccakTheta
  simp only [keccakFlatX_flatIdx, keccakFlatY_flatIdx, keccakFlatZ_flatIdx]
  rw [parity_eleven_eq]
  have hti0 : thetaInputs 6 x y z 0 = keccakFlatIdx 6 x y z := rfl
  have hti1 : thetaInputs 6 x y z 1 =
      keccakFlatIdx 6 ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩ 0 z := rfl
  have hti2 : thetaInputs 6 x y z 2 =
      keccakFlatIdx 6 ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩ 1 z := rfl
  have hti3 : thetaInputs 6 x y z 3 =
      keccakFlatIdx 6 ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩ 2 z := rfl
  have hti4 : thetaInputs 6 x y z 4 =
      keccakFlatIdx 6 ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩ 3 z := rfl
  have hti5 : thetaInputs 6 x y z 5 =
      keccakFlatIdx 6 ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩ 4 z := rfl
  have hti6 : thetaInputs 6 x y z 6 =
      keccakFlatIdx 6 ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ 0
        ⟨(z.val + 64 - 1) % 64, Nat.mod_lt _ (by decide)⟩ := rfl
  have hti7 : thetaInputs 6 x y z 7 =
      keccakFlatIdx 6 ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ 1
        ⟨(z.val + 64 - 1) % 64, Nat.mod_lt _ (by decide)⟩ := rfl
  have hti8 : thetaInputs 6 x y z 8 =
      keccakFlatIdx 6 ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ 2
        ⟨(z.val + 64 - 1) % 64, Nat.mod_lt _ (by decide)⟩ := rfl
  have hti9 : thetaInputs 6 x y z 9 =
      keccakFlatIdx 6 ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ 3
        ⟨(z.val + 64 - 1) % 64, Nat.mod_lt _ (by decide)⟩ := rfl
  have hti10 : thetaInputs 6 x y z 10 =
      keccakFlatIdx 6 ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ 4
        ⟨(z.val + 64 - 1) % 64, Nat.mod_lt _ (by decide)⟩ := rfl
  rw [hti0, hti1, hti2, hti3, hti4, hti5, hti6, hti7, hti8, hti9, hti10]
  simp only [stateBits_flatIdx]
  have hz64 : z.val < 64 := z.isLt
  have hrot : ∀ (v : BitVec 64),
      (v.rotateLeft 1).getLsbD z.val = v.getLsbD ((z.val + 64 - 1) % 64) := by
    intro v
    rw [BitVec.getLsbD_rotateLeft]
    simp only [hz64, decide_true, Bool.true_and]
    split_ifs <;> congr 1 <;> omega
  have hcoord : Cslib.Crypto.Keccak.coordinate (5 * y.val + x.val) = x := by
    apply Fin.ext
    unfold Cslib.Crypto.Keccak.coordinate
    dsimp
    omega
  unfold Cslib.Crypto.Keccak.theta Cslib.Crypto.Keccak.getLane Cslib.Crypto.Keccak.laneIndex
  simp only [Vector.get_ofFn, hcoord, BitVec.getLsbD_xor, hrot]
  rfl

private theorem keccakRho_six_eq_cslib (A : Cslib.Crypto.Keccak.State) :
    keccakRho 6 (Cslib.Crypto.Keccak.stateBits A) =
      Cslib.Crypto.Keccak.stateBits (Cslib.Crypto.Keccak.rho A) := by
  refine keccak_six_eq_cslib_of_flat _ _ fun x y z ↦ ?_
  have hz64 : z.val < 64 := z.isLt
  unfold keccakRho Function.comp keccakRhoSource
  simp only [keccakFlatX_flatIdx, keccakFlatY_flatIdx, keccakFlatZ_flatIdx, stateBits_flatIdx]
  have hcoord : Cslib.Crypto.Keccak.coordinate (5 * y.val + x.val) = x := by
    apply Fin.ext; unfold Cslib.Crypto.Keccak.coordinate; dsimp; omega
  have hdiv : (5 * y.val + x.val) / 5 = y.val := by omega
  unfold Cslib.Crypto.Keccak.rho Cslib.Crypto.Keccak.getLane Cslib.Crypto.Keccak.laneIndex
  simp only [Vector.get_ofFn, hcoord, BitVec.getLsbD_rotateLeft, hz64, decide_true, Bool.true_and]
  have hy' : (⟨(5 * y.val + x.val) / 5, by omega⟩ : Fin 5) = y := Fin.ext hdiv
  rw [hy', ← keccakRhoOffset_mod_64_eq_cslib x y]
  have hlt : keccakRhoOffset x y % 64 < 64 := Nat.mod_lt _ (by decide)
  split_ifs <;> congr 1 <;> omega

private theorem keccakPi_six_eq_cslib (A : Cslib.Crypto.Keccak.State) :
    keccakPi 6 (Cslib.Crypto.Keccak.stateBits A) =
      Cslib.Crypto.Keccak.stateBits (Cslib.Crypto.Keccak.pi A) := by
  refine keccak_six_eq_cslib_of_flat _ _ fun x y z ↦ ?_
  unfold keccakPi Function.comp keccakPiSource
  simp only [keccakFlatX_flatIdx, keccakFlatY_flatIdx, keccakFlatZ_flatIdx, stateBits_flatIdx]
  have hcoord : Cslib.Crypto.Keccak.coordinate (5 * y.val + x.val) = x := by
    apply Fin.ext; unfold Cslib.Crypto.Keccak.coordinate; dsimp; omega
  have hdiv : (5 * y.val + x.val) / 5 = y.val := by omega
  unfold Cslib.Crypto.Keccak.pi Cslib.Crypto.Keccak.getLane Cslib.Crypto.Keccak.laneIndex
  simp only [Vector.get_ofFn, hcoord, hdiv]
  rfl

private theorem keccakChi_six_eq_cslib (A : Cslib.Crypto.Keccak.State) :
    keccakChi 6 (Cslib.Crypto.Keccak.stateBits A) =
      Cslib.Crypto.Keccak.stateBits (Cslib.Crypto.Keccak.chi A) := by
  refine keccak_six_eq_cslib_of_flat _ _ fun x y z ↦ ?_
  have hz64 : z.val < 64 := z.isLt
  unfold keccakChi
  simp only [keccakFlatX_flatIdx, keccakFlatY_flatIdx, keccakFlatZ_flatIdx, stateBits_flatIdx]
  have hcoord : Cslib.Crypto.Keccak.coordinate (5 * y.val + x.val) = x := by
    apply Fin.ext; unfold Cslib.Crypto.Keccak.coordinate; dsimp; omega
  have hdiv : (5 * y.val + x.val) / 5 = y.val := by omega
  unfold Cslib.Crypto.Keccak.chi Cslib.Crypto.Keccak.getLane Cslib.Crypto.Keccak.laneIndex
  simp only [Vector.get_ofFn, hcoord, hdiv, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_not, hz64, decide_true, Bool.true_and]
  rfl

private theorem keccakIota_six_eq_cslib (ir : Fin 24) (A : Cslib.Crypto.Keccak.State) :
    keccakIota 6 ir.val (Cslib.Crypto.Keccak.stateBits A) =
      Cslib.Crypto.Keccak.stateBits
        (Cslib.Crypto.Keccak.iota (Cslib.Crypto.Keccak.roundConstants.getD ir.val 0) A) := by
  refine keccak_six_eq_cslib_of_flat _ _ fun x y z ↦ ?_
  unfold keccakIota
  rw [stateBits_flatIdx]
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨hx0, hy0⟩
    rw [hx0, hy0, keccakRCBit_six_eq_cslib ir z]
    unfold Cslib.Crypto.Keccak.iota Cslib.Crypto.Keccak.getLane Cslib.Crypto.Keccak.laneIndex
    simp [Vector.get_ofFn]
  · have hrc : keccakRCBit 6 ir.val (keccakFlatIdx 6 x y z) = false := by
      unfold keccakRCBit
      simp [keccakFlatX_flatIdx, keccakFlatY_flatIdx, hxy]
    have hxy' : ¬ (y = 0 ∧ x = 0) := fun h ↦ hxy ⟨h.2, h.1⟩
    rw [hrc, Bool.xor_false]
    unfold Cslib.Crypto.Keccak.iota Cslib.Crypto.Keccak.getLane Cslib.Crypto.Keccak.laneIndex
    simp [Vector.get_ofFn, hxy']

/-- At `l = 6` (`w = 64`) and `nRounds = 24`, the parameterized Keccak-`f` permutation agrees
identically with FIPS 202 `Cslib.Crypto.Keccak.keccakP1600Rounds24`. -/
theorem keccakF_six_24_eq_cslib (A : Cslib.Crypto.Keccak.State) :
    keccakF 6 24 (Cslib.Crypto.Keccak.stateBits A) =
      Cslib.Crypto.Keccak.stateBits (Cslib.Crypto.Keccak.keccakP1600Rounds24 A) := by
  have hround : ∀ (ir : Fin 24) (S : Cslib.Crypto.Keccak.State),
      keccakRound 6 ir.val (Cslib.Crypto.Keccak.stateBits S) =
        Cslib.Crypto.Keccak.stateBits
          (Cslib.Crypto.Keccak.round (Cslib.Crypto.Keccak.roundConstants.getD ir.val 0) S) := by
    intro ir S
    unfold keccakRound Cslib.Crypto.Keccak.round
    rw [keccakTheta_six_eq_cslib, keccakRho_six_eq_cslib, keccakPi_six_eq_cslib,
      keccakChi_six_eq_cslib, keccakIota_six_eq_cslib ir]
  have hstep : ∀ (k : ℕ) (hk : k ≤ 24),
      keccakF 6 k (Cslib.Crypto.Keccak.stateBits A) =
        Cslib.Crypto.Keccak.stateBits
          ((Cslib.Crypto.Keccak.roundConstants.take k).foldl
            (fun st c ↦ Cslib.Crypto.Keccak.round c st) A) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlen : Cslib.Crypto.Keccak.roundConstants.length = 24 := rfl
      have hlt : k < Cslib.Crypto.Keccak.roundConstants.length := by omega
      have hget : Cslib.Crypto.Keccak.roundConstants.getD k 0 =
          Cslib.Crypto.Keccak.roundConstants[k]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rfl
      have htake : Cslib.Crypto.Keccak.roundConstants.take (k + 1) =
          Cslib.Crypto.Keccak.roundConstants.take k ++
            [Cslib.Crypto.Keccak.roundConstants.getD k 0] := by
        rw [hget, List.take_succ_eq_append_getElem hlt]
      rw [keccakF, ih (by omega), hround ⟨k, by omega⟩, htake, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
  have h24 := hstep 24 le_rfl
  have htake24 : Cslib.Crypto.Keccak.roundConstants.take 24 = Cslib.Crypto.Keccak.roundConstants :=
    List.take_of_length_le (by decide)
  rw [htake24] at h24
  exact h24

/-! ### 3. Keccak Sponge Construction, Padding, and `Cslib.Crypto.Sponge` Bridge -/

/-- `pad10*1` padding recalled from `Cslib.Crypto.Keccak.pad10star1` (Appendix A, line 633). -/
abbrev keccakPad10star1 : ℕ → ℕ → List Bool := Cslib.Crypto.Keccak.pad10star1

/-- `pad10*1` adds between `2` and `r + 1` bits and pads the message length to a multiple of `r`
(Appendix A, lines 633–634). -/
theorem keccakPad10star1_spec {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    2 ≤ (keccakPad10star1 r m).length ∧
      (keccakPad10star1 r m).length ≤ r + 1 ∧
      r ∣ (m + (keccakPad10star1 r m).length) := by
  unfold keccakPad10star1 Cslib.Crypto.Keccak.pad10star1
  simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
  have hlt : (r - (m + 2) % r) % r < r := Nat.mod_lt _ (by omega)
  have hm_lt : (m + 2) % r < r := Nat.mod_lt _ (by omega)
  refine ⟨by omega, by omega, ?_⟩
  have hmod : (m + ((r - (m + 2) % r) % r + 1 + (0 + 1))) % r = 0 := by
    have h1 : m + ((r - (m + 2) % r) % r + 1 + (0 + 1)) =
        (m + 2) + (r - (m + 2) % r) % r := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod]
    by_cases hz : (m + 2) % r = 0
    · simp [hz]
    · have hsub : r - (m + 2) % r < r := by omega
      rw [Nat.mod_eq_of_lt hsub]
      have : (m + 2) % r + (r - (m + 2) % r) = r := by omega
      rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero hmod

/-- Split a `25 * 2^l`-bit Keccak state into its `r`-bit rate and `(25 * 2^l - r)`-bit
capacity (Section 2.6). -/
@[expose]
def splitKeccakState {l r : ℕ} (hr : r ≤ keccakStateBits l)
    (s : BitString (keccakStateBits l)) :
    BitString r × BitString (keccakStateBits l - r) :=
  (fun i ↦ s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩,
   fun j ↦ s ⟨r + j.val, by omega⟩)

/-- Reassemble a `25 * 2^l`-bit Keccak state from its `r`-bit rate and capacity parts. -/
@[expose]
def joinKeccakState {l r : ℕ} (hr : r ≤ keccakStateBits l)
    (rc : BitString r × BitString (keccakStateBits l - r)) :
    BitString (keccakStateBits l) :=
  fun i ↦
    if h : i.val < r then rc.1 ⟨i.val, h⟩
    else rc.2 ⟨i.val - r, by omega⟩

@[simp]
theorem splitKeccakState_join {l r : ℕ} (hr : r ≤ keccakStateBits l)
    (rc : BitString r × BitString (keccakStateBits l - r)) :
    splitKeccakState hr (joinKeccakState hr rc) = rc := by
  ext i
  · simp [splitKeccakState, joinKeccakState]
  · simp [splitKeccakState, joinKeccakState]

@[simp]
theorem joinKeccakState_split {l r : ℕ} (hr : r ≤ keccakStateBits l)
    (s : BitString (keccakStateBits l)) :
    joinKeccakState hr (splitKeccakState hr s) = s := by
  funext i
  unfold joinKeccakState splitKeccakState
  split_ifs with h
  · rfl
  · dsimp only
    congr 1
    apply Fin.ext
    dsimp
    omega

/-- XOR a single `r`-bit message block into the rate portion of a Keccak state. -/
@[expose]
def xorRateBlock {l r : ℕ} (s : BitString (keccakStateBits l)) (blk : BitString r) :
    BitString (keccakStateBits l) :=
  fun i ↦ if h : i.val < r then s i ^^ blk ⟨i.val, h⟩ else s i

/-- On rate positions `i < r`, `xorRateBlock` XORs `s i` with `blk i`. -/
theorem xorRateBlock_of_lt {l r : ℕ} (s : BitString (keccakStateBits l)) (blk : BitString r)
    {i : Fin (keccakStateBits l)} (hi : i.val < r) :
    xorRateBlock s blk i = (s i ^^ blk ⟨i.val, hi⟩) := by
  simp [xorRateBlock, hi]

/-- On capacity positions `r ≤ i`, `xorRateBlock` leaves `s i` unchanged. -/
theorem xorRateBlock_of_ge {l r : ℕ} (s : BitString (keccakStateBits l)) (blk : BitString r)
    {i : Fin (keccakStateBits l)} (hi : ¬ i.val < r) :
    xorRateBlock s blk i = s i := by
  simp [xorRateBlock, hi]

/-- Absorb phase (Algorithm 2, Appendix A lines 682–692): starting from the all-zero state,
iteratively XOR each `r`-bit block into the rate portion and apply `keccakF l nRounds`. -/
@[expose]
def keccakAbsorb (l r nRounds : ℕ) (blocks : List (BitString r)) :
    BitString (keccakStateBits l) :=
  blocks.foldl (fun st blk ↦ keccakF l nRounds (xorRateBlock st blk)) (fun _ ↦ false)

/-- Fold characterization of `keccakAbsorb`. -/
theorem keccakAbsorb_eq_foldl (l r nRounds : ℕ) (blocks : List (BitString r)) :
    keccakAbsorb l r nRounds blocks =
      blocks.foldl (fun st blk ↦ keccakF l nRounds (xorRateBlock st blk)) (fun _ ↦ false) := rfl

/-- Bridge to `Cslib.Crypto.Sponge.absorb`: `keccakAbsorb` coincides identically with
`Cslib.Crypto.Sponge.absorb` conjugated by `splitKeccakState` / `joinKeccakState`. -/
theorem splitKeccakState_keccakAbsorb {l r nRounds : ℕ} (hr : r ≤ keccakStateBits l)
    (blocks : List (BitString r)) :
    splitKeccakState hr (keccakAbsorb l r nRounds blocks) =
      Cslib.Crypto.Sponge.absorb
        (fun rc ↦ splitKeccakState hr (keccakF l nRounds (joinKeccakState hr rc)))
        blocks := by
  have hgen : ∀ (st : BitString (keccakStateBits l)) (bs : List (BitString r)),
      splitKeccakState hr
        (bs.foldl (fun a b ↦ keccakF l nRounds (xorRateBlock a b)) st) =
      bs.foldl
        (Cslib.Crypto.Sponge.absorbStep
          (fun rc ↦ splitKeccakState hr (keccakF l nRounds (joinKeccakState hr rc))))
        (splitKeccakState hr st) := by
    intro st bs
    induction bs generalizing st with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      unfold Cslib.Crypto.Sponge.absorbStep
      congr 2
      funext i
      unfold joinKeccakState splitKeccakState xorRateBlock
      split_ifs with h
      · rfl
      · dsimp only; congr 1; apply Fin.ext; dsimp; omega
  exact hgen (fun _ ↦ false) blocks

/-- Number of additional permutation applications `⌈(o - r) / r⌉` during the squeeze phase
(Section 4.1.4, Eqs. 7–8): `0` when `outSize ≤ r`, and `(outSize - r + r - 1) / r` when
`outSize > r` and `r > 0`. -/
@[expose]
def squeezeSteps (r outSize : ℕ) : ℕ :=
  if outSize ≤ r then 0 else (outSize - r + (r - 1)) / r

/-- Whenever `0 < r`, `outSize ≤ r * (squeezeSteps r outSize + 1)`. -/
theorem le_mul_squeezeSteps_succ {r : ℕ} (hr : 0 < r) (outSize : ℕ) :
    outSize ≤ r * (squeezeSteps r outSize + 1) := by
  unfold squeezeSteps
  split_ifs with h
  · simpa using h
  · have hq : outSize - r ≤ r * ((outSize - r + (r - 1)) / r) := by
      have hdiv := Nat.div_add_mod (outSize - r + (r - 1)) r
      have hmod : (outSize - r + (r - 1)) % r ≤ r - 1 := by
        have := Nat.mod_lt (outSize - r + (r - 1)) hr
        omega
      omega
    have hmul : r * ((outSize - r + (r - 1)) / r + 1) =
        r * ((outSize - r + (r - 1)) / r) + r := by ring
    omega

/-- Whenever `0 < r` and `r < outSize`, `1 ≤ squeezeSteps r outSize`. -/
theorem one_le_squeezeSteps {r outSize : ℕ} (hr : 0 < r) (ho : r < outSize) :
    1 ≤ squeezeSteps r outSize := by
  unfold squeezeSteps
  have hnot : ¬ (outSize ≤ r) := by omega
  simp only [hnot, ↓reduceIte]
  have hge : r ≤ outSize - r + (r - 1) := by omega
  exact Nat.div_pos hge hr

/-- When `outSize ≤ r`, no extra squeeze permutation is needed (`squeezeSteps = 0`). -/
theorem squeezeSteps_eq_zero_of_le {r outSize : ℕ} (h : outSize ≤ r) :
    squeezeSteps r outSize = 0 := by
  simp [squeezeSteps, h]

/-- When `0 < r` and `r < outSize`, `squeezeSteps r outSize = (outSize - 1) / r`. -/
theorem squeezeSteps_of_gt {r outSize : ℕ} (hr : 0 < r) (h : r < outSize) :
    squeezeSteps r outSize = (outSize - 1) / r := by
  unfold squeezeSteps
  have hnot : ¬ outSize ≤ r := by omega
  simp only [hnot, ↓reduceIte]
  congr 1
  omega

/-- Squeeze phase (Algorithm 3, Appendix A lines 694–710) producing `outSize` bits from
`state`, applying `keccakF l nRounds` `squeezeSteps r outSize` times. -/
@[expose]
def keccakSqueeze (l r nRounds outSize : ℕ) (hr : 0 < r) (hrw : r ≤ keccakStateBits l)
    (state : BitString (keccakStateBits l)) : BitString outSize :=
  fun idx ↦
    let chunk := idx.val / r
    let offset := idx.val % r
    ((keccakF l nRounds)^[chunk] state)
      ⟨offset, Nat.lt_of_lt_of_le (Nat.mod_lt _ hr) hrw⟩

/-- Full Keccak sponge function (Algorithms 2 & 3) mapping `nBlocks` `r`-bit blocks to
`outSize` output bits. -/
@[expose]
def keccakSponge (l r nBlocks nRounds outSize : ℕ) (hr : 0 < r) (hrw : r ≤ keccakStateBits l)
    (blocks : Fin nBlocks → BitString r) : BitString outSize :=
  keccakSqueeze l r nRounds outSize hr hrw
    (keccakAbsorb l r nRounds (List.ofFn blocks))

/-- Bit-level formula for `keccakSponge` in terms of `keccakF` iterates on `keccakAbsorb`. -/
theorem keccakSponge_bit (l r nBlocks nRounds outSize : ℕ)
    (hr : 0 < r) (hrw : r ≤ keccakStateBits l) (blocks : Fin nBlocks → BitString r)
    (idx : Fin outSize) :
    keccakSponge l r nBlocks nRounds outSize hr hrw blocks idx =
      ((keccakF l nRounds)^[idx.val / r]
        ((List.ofFn blocks).foldl (fun st blk ↦ keccakF l nRounds (xorRateBlock st blk))
          (fun _ ↦ false)))
        ⟨idx.val % r, Nat.lt_of_lt_of_le (Nat.mod_lt _ hr) hrw⟩ := rfl

/-- Bridge to `Cslib.Crypto.Sponge.hashBlocks`: `List.ofFn (keccakSponge ...)` equals the
`outSize`-bit prefix of the concatenated output blocks from `Cslib.Crypto.Sponge.hashBlocks`. -/
theorem ofFn_keccakSponge_eq_cslib {l r nBlocks nRounds outSize : ℕ}
    (hr : 0 < r) (hrw : r ≤ keccakStateBits l) (blocks : Fin nBlocks → BitString r) :
    List.ofFn (keccakSponge l r nBlocks nRounds outSize hr hrw blocks) =
      ((Cslib.Crypto.Sponge.hashBlocks
          (fun rc ↦ splitKeccakState hrw (keccakF l nRounds (joinKeccakState hrw rc)))
          Prod.fst
          (squeezeSteps r outSize + 1)
          (List.ofFn blocks)).flatMap List.ofFn).take outSize := by
  let P : BitString r × BitString (keccakStateBits l - r) →
      BitString r × BitString (keccakStateBits l - r) :=
    fun rc ↦ splitKeccakState hrw (keccakF l nRounds (joinKeccakState hrw rc))
  have hflat_len : ∀ (k : ℕ) (rc : BitString r × BitString (keccakStateBits l - r)),
      ((Cslib.Crypto.Sponge.squeeze P Prod.fst k rc).flatMap List.ofFn).length = k * r := by
    intro k rc
    induction k generalizing rc with
    | zero => simp [Cslib.Crypto.Sponge.squeeze]
    | succ k ih =>
      simp only [Cslib.Crypto.Sponge.squeeze, List.flatMap_cons, List.length_append,
        List.length_ofFn, ih]
      ring
  have hflat_get : ∀ (k : ℕ) (st : BitString (keccakStateBits l)) (pos : ℕ) (hpos : pos < k * r),
      ((Cslib.Crypto.Sponge.squeeze P Prod.fst k (splitKeccakState hrw st)).flatMap
          List.ofFn)[pos]'(by rw [hflat_len]; exact hpos) =
      ((keccakF l nRounds)^[pos / r] st)
        ⟨pos % r, Nat.lt_of_lt_of_le (Nat.mod_lt _ hr) hrw⟩ := by
    intro k
    induction k with
    | zero => intro _ _ hpos; omega
    | succ k ih =>
      intro st pos hpos
      simp only [Cslib.Crypto.Sponge.squeeze, List.flatMap_cons]
      by_cases hlt : pos < r
      · rw [List.getElem_append_left (by simp [hlt])]
        simp only [List.getElem_ofFn, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt,
          Function.iterate_zero, id_eq]
        rfl
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn]
        have hpos' : pos - r < k * r := by
          have : (k + 1) * r = k * r + r := by ring
          omega
        have hP : P (splitKeccakState hrw st) = splitKeccakState hrw (keccakF l nRounds st) := by
          simp [P]
        have hsub_eq :
            ((Cslib.Crypto.Sponge.squeeze P Prod.fst k (P (splitKeccakState hrw st))).flatMap
              List.ofFn)[pos - r]'(by rw [hflat_len]; exact hpos') =
            ((Cslib.Crypto.Sponge.squeeze P Prod.fst k
              (splitKeccakState hrw (keccakF l nRounds st))).flatMap
              List.ofFn)[pos - r]'(by rw [hflat_len]; exact hpos') := by
          simp only [hP]
        rw [hsub_eq, ih (keccakF l nRounds st) (pos - r) hpos']
        have hdiv : pos / r = (pos - r) / r + 1 := by
          conv_lhs => rw [show pos = (pos - r) + r by omega]
          rw [Nat.add_div_right _ hr]
        have hmod : (pos - r) % r = pos % r := by
          conv_rhs => rw [show pos = (pos - r) + r by omega]
          rw [Nat.add_mod_right]
        rw [hdiv, Function.iterate_succ_apply]
        exact congrArg ((keccakF l nRounds)^[(pos - r) / r + 1] st) (Fin.ext hmod)
  change _ = ((Cslib.Crypto.Sponge.squeeze P Prod.fst (squeezeSteps r outSize + 1)
    (Cslib.Crypto.Sponge.absorb P (List.ofFn blocks))).flatMap List.ofFn).take outSize
  rw [← splitKeccakState_keccakAbsorb hrw (List.ofFn blocks)]
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_take, hflat_len]
    have hbound := le_mul_squeezeSteps_succ hr outSize
    rw [Nat.mul_comm] at hbound
    exact (Nat.min_eq_left hbound).symm
  · intro pos h1 h2
    rw [List.length_ofFn] at h1
    rw [List.getElem_ofFn, List.getElem_take]
    have hpos_lt : pos < (squeezeSteps r outSize + 1) * r := by
      have hbound := le_mul_squeezeSteps_succ hr outSize
      rw [Nat.mul_comm] at hbound
      omega
    exact (hflat_get (squeezeSteps r outSize + 1)
      (keccakAbsorb l r nRounds (List.ofFn blocks)) pos hpos_lt).symm

end Papers.arxiv_2606_29389
