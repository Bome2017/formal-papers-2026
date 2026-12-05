module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhadip Rana, Sanku Paul, Mrinal Kanti
   Mandal, "An Ideal Random Number Generator Based on Quantum Fluctuations and Rotating Wheel
   for Secure Image Encryption", arXiv:2603.13472v1, https://arxiv.org/abs/2603.13472v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Probability.PMF
public import Papers.arxiv_2603_13472.Defs
import Mathlib.Tactic.NormNum

/-!
# Image Encryption Correctness and Perfect-Secrecy Analysis

Formalization of the permutation-XOR image encryption and decryption algorithms (§4,
`main.tex:135–169` of `arXiv:2603.13472`) using the canonical `Cslib` encryption-scheme
abstraction `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.

## Main definitions

- `Papers.arxiv_2603_13472.encryptImageEquiv`: encryption as a bijection on `Image M N`.
- `Papers.arxiv_2603_13472.idealKeystreamEncScheme`: single-use encryption with a fresh uniform
  keystream over `Image M N`, packaged as a `Cslib` `EncScheme`.
- `Papers.arxiv_2603_13472.tapKeyedEncScheme` and `key32EncScheme`: the paper's scheme keyed
  by `TapTuple` or `PrintableAsciiKey` factoring through `keyTaps`.

## Main results

- `Papers.arxiv_2603_13472.decryptImage_encryptImage` and `encryptImage_decryptImage`:
  exact lossless decryption (§4, `main.tex:167–168`).
- `Papers.arxiv_2603_13472.idealKeystreamEncScheme_perfectlySecret`: single-use encryption with
  an independent uniform keystream achieves `Cslib`'s `PerfectlySecret`.
- `Papers.arxiv_2603_13472.tapKeyedEncScheme_not_perfectlySecret` and
  `key32EncScheme_not_perfectlySecret`: because the 32-byte key enters the wheel generator solely
  through `TapTuple` of size $2^{32}$, the scheme cannot be `PerfectlySecret` whenever $M N > 4$
  (even for a 5-pixel image where $95^{32} \gg 256^5$), via `EncScheme.perfectlySecret_keySpace_ge`.
-/

public section

namespace Papers.arxiv_2603_13472

open Cslib.Crypto.Protocols.PerfectSecrecy

/-- Decryption is a left inverse to encryption: exact lossless image recovery
(§4, `main.tex:167–168`). -/
theorem decryptImage_encryptImage {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N))
    (R P : Image M N) :
    decryptImage π R (encryptImage π R P) = P := by
  funext p
  rw [decryptImage_apply, encryptImage_apply]
  simp [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Encryption is a left inverse to decryption. -/
theorem encryptImage_decryptImage {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N))
    (R C : Image M N) :
    encryptImage π R (decryptImage π R C) = C := by
  funext p
  rw [encryptImage_apply, decryptImage_apply]
  simp [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- For fixed permutation $\pi$ and keystream $R$, encryption is a bijection on `Image M N`. -/
def encryptImageEquiv {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (R : Image M N) :
    Image M N ≃ Image M N where
  toFun := encryptImage π R
  invFun := decryptImage π R
  left_inv := decryptImage_encryptImage π R
  right_inv := encryptImage_decryptImage π R

/-- Image encryption is injective for fixed permutation and keystream. -/
theorem encryptImage_injective {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (R : Image M N) :
    Function.Injective (encryptImage π R) :=
  (encryptImageEquiv π R).injective

/-- Image encryption is bijective for fixed permutation and keystream. -/
theorem encryptImage_bijective {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (R : Image M N) :
    Function.Bijective (encryptImage π R) :=
  (encryptImageEquiv π R).bijective

/-- For fixed plaintext $P$ and permutation $\pi$, $R \mapsto \mathrm{encryptImage}\ \pi\ R\ P$
is a bijection on `Image M N`. -/
def encryptByKeystreamEquiv {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (P : Image M N) :
    Image M N ≃ Image M N where
  toFun R := encryptImage π R P
  invFun C := permuteImage π⁻¹ (xorImage (permuteImage π P) C)
  left_inv R := by
    funext p
    simp [encryptImage_apply, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_comm (P p)]
  right_inv C := by
    funext p
    simp [encryptImage_apply, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_comm (P (π p))]

/-- Single-use permutation-XOR encryption with a fresh uniform keystream over `Image M N`,
packaged as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`. -/
noncomputable def idealKeystreamEncScheme (M N : ℕ) (π : Equiv.Perm (Fin M × Fin N)) :
    EncScheme (Image M N) (Image M N) (Image M N) :=
  EncScheme.ofPure (Cslib.Probability.PMF.uniformOfFintype (Image M N))
    (encryptImage π) (decryptImage π) (decryptImage_encryptImage π)

/-- Under a fresh uniform keystream, every plaintext produces the exact uniform ciphertext
distribution on `Image M N`. -/
theorem idealKeystreamEncScheme_ciphertextDist (M N : ℕ) (π : Equiv.Perm (Fin M × Fin N))
    (P : Image M N) :
    (idealKeystreamEncScheme M N π).ciphertextDist P =
      Cslib.Probability.PMF.uniformOfFintype (Image M N) := by
  change (Cslib.Probability.PMF.uniformOfFintype (Image M N)).bind
      (PMF.pure ∘ ⇑(encryptByKeystreamEquiv π P)) = _
  rw [PMF.bind_pure_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv]

/-- Single-use permutation-XOR encryption with a fresh uniform keystream is perfectly secret
(`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.PerfectlySecret`). -/
theorem idealKeystreamEncScheme_perfectlySecret (M N : ℕ) (π : Equiv.Perm (Fin M × Fin N)) :
    (idealKeystreamEncScheme M N π).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun P₀ P₁ ↦
    (idealKeystreamEncScheme_ciphertextDist M N π P₀).trans
      (idealKeystreamEncScheme_ciphertextDist M N π P₁).symm

/-- The paper's encryption scheme parameterized by a 4-tap tuple `TapTuple` (for fixed
permutation $\pi$ and wheel keystream map `keystreamOfTap`). -/
noncomputable def tapKeyedEncScheme (M N : ℕ) (π : Equiv.Perm (Fin M × Fin N))
    (keystreamOfTap : TapTuple → Image M N) (tapDist : PMF TapTuple) :
    EncScheme (Image M N) TapTuple (Image M N) :=
  EncScheme.ofPure tapDist
    (fun t P ↦ encryptImage π (keystreamOfTap t) P)
    (fun t C ↦ decryptImage π (keystreamOfTap t) C)
    (fun t ↦ decryptImage_encryptImage π (keystreamOfTap t))

/-- The paper's encryption scheme keyed by a 32-character printable ASCII key, factoring through
`keyTaps : Key32 → TapTuple` (§3.2–§4, `main.tex:100–165`). -/
noncomputable def key32EncScheme (M N : ℕ) (π : Equiv.Perm (Fin M × Fin N))
    (keystreamOfTap : TapTuple → Image M N) (keyDist : PMF PrintableAsciiKey) :
    EncScheme (Image M N) PrintableAsciiKey (Image M N) :=
  EncScheme.ofPure keyDist
    (fun k P ↦ encryptImage π (keystreamOfTap (keyTaps k.1)) P)
    (fun k C ↦ decryptImage π (keystreamOfTap (keyTaps k.1)) C)
    (fun k ↦ decryptImage_encryptImage π (keystreamOfTap (keyTaps k.1)))

/-- Factoring the ciphertext distribution of `key32EncScheme` through the pushed-forward tap
distribution `keyDist.map (fun k ↦ keyTaps k.1)`. -/
theorem key32EncScheme_ciphertextDist_eq (M N : ℕ) (π : Equiv.Perm (Fin M × Fin N))
    (keystreamOfTap : TapTuple → Image M N) (keyDist : PMF PrintableAsciiKey) (P : Image M N) :
    (key32EncScheme M N π keystreamOfTap keyDist).ciphertextDist P =
      (tapKeyedEncScheme M N π keystreamOfTap
        (keyDist.map (fun k ↦ keyTaps k.1))).ciphertextDist P := by
  change keyDist.bind (fun k ↦ PMF.pure (encryptImage π (keystreamOfTap (keyTaps k.1)) P)) =
    (keyDist.map (fun k ↦ keyTaps k.1)).bind
      (fun t ↦ PMF.pure (encryptImage π (keystreamOfTap t) P))
  rw [PMF.bind_map]
  rfl

/-- Exact cardinality of the $M \times N$ 8-bit grayscale image space: $256^{MN} = 2^{8MN}$. -/
theorem card_image (M N : ℕ) : Fintype.card (Image M N) = 2 ^ (8 * (M * N)) := by
  change Fintype.card (Fin M × Fin N → BitVec 8) = _
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, card_bitVec8]
  rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]

/-- Any tap-keyed instance of the paper's scheme fails Shannon's perfect secrecy bound whenever
the image has more than 4 pixels ($M N > 4$), because $|\mathrm{TapTuple}| = 2^{32} < 256^{MN}$. -/
theorem tapKeyedEncScheme_not_perfectlySecret {M N : ℕ} (hMN : 4 < M * N)
    (π : Equiv.Perm (Fin M × Fin N)) (keystreamOfTap : TapTuple → Image M N)
    (tapDist : PMF TapTuple) :
    ¬ (tapKeyedEncScheme M N π keystreamOfTap tapDist).PerfectlySecret := by
  intro hsec
  have hle := EncScheme.perfectlySecret_keySpace_ge _ hsec
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_image, card_tapTuple] at hle
  have hlt : 2 ^ 32 < 2 ^ (8 * (M * N)) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  omega

/-- Because the 32-character printable ASCII key enters the rotating wheel solely through
`keyTaps : Key32 → TapTuple`, the full 32-character key scheme fails `PerfectlySecret` for every
image with $M N > 4$ (even for a 5-pixel image where $95^{32} \gg 256^5$). -/
theorem key32EncScheme_not_perfectlySecret {M N : ℕ} (hMN : 4 < M * N)
    (π : Equiv.Perm (Fin M × Fin N)) (keystreamOfTap : TapTuple → Image M N)
    (keyDist : PMF PrintableAsciiKey) :
    ¬ (key32EncScheme M N π keystreamOfTap keyDist).PerfectlySecret := by
  intro hsec
  have hind : (tapKeyedEncScheme M N π keystreamOfTap
      (keyDist.map (fun k ↦ keyTaps k.1))).CiphertextIndist := by
    intro P₀ P₁
    rw [← key32EncScheme_ciphertextDist_eq, ← key32EncScheme_ciphertextDist_eq]
    exact (EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hsec P₀ P₁
  exact tapKeyedEncScheme_not_perfectlySecret hMN π keystreamOfTap _
    ((EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr hind)

end Papers.arxiv_2603_13472
