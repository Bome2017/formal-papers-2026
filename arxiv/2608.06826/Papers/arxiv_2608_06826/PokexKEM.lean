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

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Security
public import Papers.arxiv_2608_06826.PokePKE
public import Papers.arxiv_2608_06826.TightFO
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot

/-!
# POKEx Key Encapsulation Mechanism and Theorem 2 (IND-CCA Security)

Formalizes the POKEx implicit-rejection Fujisaki–Okamoto KEM construction (Section 3.2,
Algorithms 1–3, Figure 2, `main.tex:379-474`) and Theorem 2 (`main.tex:526-536`) of
*POKEx: Performance analysis of POKE-key exchange and SIDH-variants* (`arXiv:2608.06826`).

POKEx applies the implicit-rejection Fujisaki–Okamoto transform `FO-notbot = U-notbot ∘ T`
(`Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme`) to the perfectly correct POKÉ explicit-coin PKE
(`pokeExplicitCoinPKE`) over message and key space `BitString n` (`{0,1}^{256}` in Algorithms 1–3).

## Main definitions

* `Papers.arxiv_2608_06826.pokexScheme`: the `FujisakiOkamoto.Scheme` packaging POKEx over
  `BitString n` (`main.tex:432-441`).
* `Papers.arxiv_2608_06826.pokexKeyGen`, `Papers.arxiv_2608_06826.pokexEncap`,
  `Papers.arxiv_2608_06826.pokexDecap`: Algorithms 1, 2, and 3 (`main.tex:382-429`, Figure 2)
  instantiating `Scheme.keyGenNotBot`, `Scheme.encapsNotBot`, and `Scheme.decapsNotBot`.
* `Papers.arxiv_2608_06826.pokexScheme256`: the concrete `n = 256` (`{0,1}^{256}`) parameter
  specialization from Algorithms 1–3 (`main.tex:396, 408`).

## Main results

* `Papers.arxiv_2608_06826.pokex_decaps_encap_eq`: perfect KEM correctness on every honest
  keypair and message (`main.tex:402-429, 535`).
* `Papers.arxiv_2608_06826.pokex_decaps_reencrypt_fail_eq`: implicit pseudorandom rejection
  returning `H (dk.fallback, ct)` when the re-encryption check fails (Algorithm 3, line 424).
* `Papers.arxiv_2608_06826.theorem_2_pokex_indCca_explicit_le` and
  `Papers.arxiv_2608_06826.theorem_2_pokex_indCca_le`: **Theorem 2** (`main.tex:526-536`),
  establishing
  `Adv^{IND-CCA}_{POKEx}(B) ≤ (2 * qG + qH + 1) / 2^n + 3 * Adv^{IND-CPA}_{POKE-PKE}(A)`
  from the perfect correctness of POKÉ PKE (`poke_perfect_on_support`).
* `Papers.arxiv_2608_06826.theorem_2_pokex_indCca_tight_le` and
  `Papers.arxiv_2608_06826.theorem_2_pokex_indCca_twoWorld_le`: tighter concrete hidden-bit and
  two-world ROM IND-CCA bounds for POKEx.
-/

public section

namespace Papers.arxiv_2608_06826

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability

/-! ### POKEx Scheme and Algorithms 1–3 (`main.tex:382-474`) -/

/-- The **POKEx KEM** (`main.tex:379-474`), obtained by applying the implicit-rejection
Fujisaki–Okamoto transform `FO-notbot` (`Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme`) to
`pokeExplicitCoinPKE S sampleIsog kdf` with uniform `n`-bit messages and uniform `n`-bit keys
(`main.tex:433`). -/
noncomputable def pokexScheme {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n) :
    FujisakiOkamoto.Scheme (PokePublicKey F) (PokeSecretKey a c) (BitString n) (PokeCoins a b c)
      (PokeCiphertext F n) (BitString n) where
  pke := pokeExplicitCoinPKE S sampleIsog kdf
  sampleMsg := ProbComp.uniform (BitString n)
  sampleKey := ProbComp.uniform (BitString n)

/-- Concrete `{0,1}^{256}` specialization of `pokexScheme` matching Algorithms 1–3 and Figure 2
(`main.tex:396, 408, 458, 463`). -/
noncomputable abbrev pokexScheme256 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c : ℕ} (S : PokeSetup F p a b c 256)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString 256) :=
  pokexScheme S sampleIsog kdf

/-- **Algorithm 1 (`POKEx Key Generation`, `main.tex:382-400`)**: generates a POKÉ PKE keypair
`(pk, sk)` and a uniformly random fallback seed `s ← {0,1}^n`, returning `(pk, ⟨sk, pk, s⟩)`. -/
noncomputable def pokexKeyGen {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n) :
    ProbComp (PokePublicKey F × ImplicitSK (PokePublicKey F) (PokeSecretKey a c) (BitString n)) :=
  (pokexScheme S sampleIsog kdf).keyGenNotBot

/-- **Algorithm 2 (`POKEx Key Encapsulation`, `main.tex:402-413`)**: samples `m ← {0,1}^n`,
computes `ct := POKE.ENC(pk, m; G(m))`, and returns `(ct, H(m, ct))`. -/
noncomputable def pokexEncap {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n)
    (G : BitString n → PokeCoins a b c)
    (H : BitString n × PokeCiphertext F n → BitString n)
    (pk : PokePublicKey F) : ProbComp (PokeCiphertext F n × BitString n) :=
  (pokexScheme S sampleIsog kdf).encapsNotBot G H pk

/-- **Algorithm 3 (`POKEx Key Decapsulation`, `main.tex:415-429`)**: decrypts
`m' ← POKE.DEC(sk, ct)`, re-encrypts `ct' := POKE.ENC(pk, m'; G(m'))`, and returns `H(m', ct)` if
`ct' = ct`, or the implicit rejection key `H(s, ct)` otherwise. -/
noncomputable def pokexDecap {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n)
    (G : BitString n → PokeCoins a b c)
    (H : BitString n × PokeCiphertext F n → BitString n)
    (dk : ImplicitSK (PokePublicKey F) (PokeSecretKey a c) (BitString n))
    (ct : PokeCiphertext F n) : BitString n :=
  (pokexScheme S sampleIsog kdf).decapsNotBot G H dk ct

/-! ### Correctness and Implicit Rejection of POKEx -/

/-- **Perfect KEM correctness of POKEx** (Algorithms 1–3, `main.tex:382-429, 535`): for every
honest keypair `(pk, dk)` generated by `pokexKeyGen`, every message `m : BitString n`, and any
hash functions `G, H`, decapsulating `ct = encT (pokeExplicitCoinPKE ...) G pk m` recovers the
exact shared key `H (m, ct)`. -/
theorem pokex_decaps_encap_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n)
    (G : BitString n → PokeCoins a b c)
    (H : BitString n × PokeCiphertext F n → BitString n)
    {pk : PokePublicKey F}
    {dk : ImplicitSK (PokePublicKey F) (PokeSecretKey a c) (BitString n)}
    (hkey : (pk, dk) ∈ (ProbComp.eval (pokexKeyGen S sampleIsog kdf)).support)
    (m : BitString n) :
    let ct := encT (pokeExplicitCoinPKE S sampleIsog kdf) G pk m
    pokexDecap S sampleIsog kdf G H dk ct = H (m, ct) := by
  simp only [pokexKeyGen, FujisakiOkamoto.Scheme.keyGenNotBot, pokexScheme,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hkey
  obtain ⟨⟨pk', sk'⟩, hks, s, _, heq⟩ := hkey
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  have hdec : (pokeExplicitCoinPKE S sampleIsog kdf).dec sk'
      (encT (pokeExplicitCoinPKE S sampleIsog kdf) G pk m) = some m :=
    poke_perfect_on_support S sampleIsog kdf pk sk' hks m (G m)
  exact (pokexScheme S sampleIsog kdf).decapsNotBot_encT_eq G H ⟨sk', pk, s⟩ m hdec

/-- **Implicit pseudorandom rejection of POKEx** (Algorithm 3, line 424): any ciphertext failing
the re-encryption check decapsulates to the fallback key `H (dk.fallback, ct)`. -/
theorem pokex_decaps_reencrypt_fail_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n)
    (G : BitString n → PokeCoins a b c)
    (H : BitString n × PokeCiphertext F n → BitString n)
    (dk : ImplicitSK (PokePublicKey F) (PokeSecretKey a c) (BitString n))
    (ct : PokeCiphertext F n)
    (hbad : ∀ m', pokeDecrypt kdf dk.sk ct = some m' →
      pokeEncryptDet S kdf dk.pk m' (G m') ≠ ct) :
    pokexDecap S sampleIsog kdf G H dk ct = H (dk.fallback, ct) := by
  refine (pokexScheme S sampleIsog kdf).decapsNotBot_of_reencrypt_ne G H dk ct ?_
  simpa only [pokexScheme, encT, pokeExplicitCoinPKE_dec, pokeExplicitCoinPKE_encDet] using hbad

/-! ### Theorem 2: IND-CCA Security of POKEx (`main.tex:526-536`) -/

/-- **Tight two-world ROM IND-CCA security of POKEx**:
`Adv_{2w}^{IND-CCA}(POKEx, B) ≤
  Adv_{2w}^{IND-CPA}(POKE-PKE, romCpaReduction B) + (qG + 2 * qH) / 2^n`. -/
theorem theorem_2_pokex_indCca_twoWorld_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n)
    (B : RandomizedROAdversary (PokePublicKey F) (BitString n) (PokeCoins a b c)
      (PokeCiphertext F n) (BitString n))
    {qG qH : ℕ} (hq : B.QueryBounds qG qH) :
    ((pokexScheme S sampleIsog kdf).indCcaRomAdvantage B : ℝ) ≤
      ((pokeExplicitCoinPKE S sampleIsog kdf).cpaAdvantage
        ((pokexScheme S sampleIsog kdf).romCpaReduction B) : ℝ) +
        ((qG : ℝ) + 2 * qH) / (2 : ℝ) ^ n := by
  have h := fo_notBot_perfect_indCca_twoWorld_le (pokexScheme S sampleIsog kdf) B hq
    (ProbComp.eval_uniform (BitString n))
    (fun pk sk hks m r _ => poke_perfect_on_support S sampleIsog kdf pk sk hks m r)
  have hpke : (pokexScheme S sampleIsog kdf).pke = pokeExplicitCoinPKE S sampleIsog kdf := rfl
  rw [hpke] at h
  simpa [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using h

/-- **Tight hidden-bit ROM IND-CCA security of POKEx**:
`Adv_{hb}^{IND-CCA}(POKEx, B) ≤
  Adv_{hb}^{IND-CPA}(POKE-PKE, romCpaReduction B) + (qG / 2 + qH) / 2^n`. -/
theorem theorem_2_pokex_indCca_tight_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n)
    (B : RandomizedROAdversary (PokePublicKey F) (BitString n) (PokeCoins a b c)
      (PokeCiphertext F n) (BitString n))
    {qG qH : ℕ} (hq : B.QueryBounds qG qH) :
    foHiddenBitIndCcaAdvantage (pokexScheme S sampleIsog kdf) B ≤
      pkeHiddenBitIndCpaAdvantage (pokeExplicitCoinPKE S sampleIsog kdf)
        ((pokexScheme S sampleIsog kdf).romCpaReduction B) +
        ((qG : ℝ) / 2 + qH) / (2 : ℝ) ^ n := by
  have h := fo_notBot_perfect_indCca_hiddenBit_le (pokexScheme S sampleIsog kdf) B hq
    (ProbComp.eval_uniform (BitString n))
    (fun pk sk hks m r _ => poke_perfect_on_support S sampleIsog kdf pk sk hks m r)
  have hpke : (pokexScheme S sampleIsog kdf).pke = pokeExplicitCoinPKE S sampleIsog kdf := rfl
  rw [hpke] at h
  simpa [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using h

/-- **Theorem 2 (`main.tex:526-536`, explicit reduction form)**: for any randomized IND-CCA
adversary `B` against `POKEx` issuing at most `qG` queries to `G` and `qH` queries to `H`,
with explicit IND-CPA reduction `A = (pokexScheme S sampleIsog kdf).romCpaReduction B`,
`Adv_{hb}^{IND-CCA}(POKEx, B) ≤ (2 * qG + qH + 1) / 2^n + 3 * Adv_{hb}^{IND-CPA}(POKE-PKE, A)`. -/
theorem theorem_2_pokex_indCca_explicit_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n)
    (B : RandomizedROAdversary (PokePublicKey F) (BitString n) (PokeCoins a b c)
      (PokeCiphertext F n) (BitString n))
    {qG qH : ℕ} (hq : B.QueryBounds qG qH) :
    foHiddenBitIndCcaAdvantage (pokexScheme S sampleIsog kdf) B ≤
      (2 * (qG : ℝ) + qH + 1) / (2 : ℝ) ^ n +
        3 * pkeHiddenBitIndCpaAdvantage (pokeExplicitCoinPKE S sampleIsog kdf)
          ((pokexScheme S sampleIsog kdf).romCpaReduction B) := by
  have h := fo_notBot_perfect_indCca_hhk_le (BitString.card (n := n))
    (pokexScheme S sampleIsog kdf) B hq (ProbComp.eval_uniform (BitString n))
    (fun pk sk hks m r _ => poke_perfect_on_support S sampleIsog kdf pk sk hks m r)
  have hpke : (pokexScheme S sampleIsog kdf).pke = pokeExplicitCoinPKE S sampleIsog kdf := rfl
  rw [hpke] at h
  exact h

/-- **Theorem 2 (`main.tex:526-536`, existential form)**: for any IND-CCA adversary `B` against
`POKEx` issuing at most `qG` queries to `G` and `qH` queries to `H`, there exists an IND-CPA
adversary `A` against POKÉ PKE such that
`Adv^{IND-CCA}_{POKEx}(B) ≤ (2 * qG + qH + 1) / 2^n + 3 * Adv^{IND-CPA}_{POKE-PKE}(A)`. -/
theorem theorem_2_pokex_indCca_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (kdf : PokeSharedSecret F → BitString n)
    (B : RandomizedROAdversary (PokePublicKey F) (BitString n) (PokeCoins a b c)
      (PokeCiphertext F n) (BitString n))
    {qG qH : ℕ} (hq : B.QueryBounds qG qH) :
    ∃ A : TwoStage (PokePublicKey F) (MessagePair (BitString n)) (PokeCiphertext F n) Bool
        (PokePublicKey F × BitString n),
      foHiddenBitIndCcaAdvantage (pokexScheme S sampleIsog kdf) B ≤
        (2 * (qG : ℝ) + qH + 1) / (2 : ℝ) ^ n +
          3 * pkeHiddenBitIndCpaAdvantage (pokeExplicitCoinPKE S sampleIsog kdf) A :=
  ⟨(pokexScheme S sampleIsog kdf).romCpaReduction B,
    theorem_2_pokex_indCca_explicit_le S sampleIsog kdf B hq⟩

end Papers.arxiv_2608_06826
