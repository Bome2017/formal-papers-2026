module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
   "Kernel-Checked Frontier Certificates for Erdős Problem 414", arXiv:2609.22298 (v1),
   https://arxiv.org/abs/2609.22298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCertEngine

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Primorial Certificate Engine up to $10037^2 = 100{,}741{,}369$

This module extends `ExplicitPrimeAbundancy.primorial863` to `primorial10009`, the product of all
primes $p \le 10009$ (covering all primes $< 10037$), and proves under standard Lean axioms that
every integer $q \in (10009, 10037^2)$ coprime to `primorial10009` is prime. Together with
`ExplicitPrimeAbundancy.isPrimeSmall` ($p < 877$) and
`ExplicitPrimeAbundancy.prime_of_coprime_primorial863` ($863 < p < 877^2$), this certifies
primality across the full range $[2, 100{,}180{,}126]$ required for the frontier certificates of
Theorem 4.1 (`arXiv:2609.22298v1`, Section 4).
-/

public section

namespace Papers.arxiv_2609_22298

/-- Reconstructs a natural number from seven base-$2^{256}$ limbs (most-significant first). -/
@[expose]
def bigHex7 (a6 a5 a4 a3 a2 a1 a0 : ℕ) : ℕ :=
  ((((((a6 * 2 ^ 256 + a5) * 2 ^ 256 + a4) * 2 ^ 256 + a3) * 2 ^ 256 + a2) *
    2 ^ 256 + a1) * 2 ^ 256) + a0

/-- Product of primes in `[877, 2021]` (chunk 0). -/
@[expose]
def midChunk0 : ℕ :=
  bigHex7
    0x30b119f484078fce9c1a0430
    0x6755018ff5b4a3e8039cd7429e392791dc0c4afe4eba7b35a649bef2da12fd5b
    0xd28e0835de367df590f8fa9ca9943d1f35e321642ebdaf5724f7b1a313ed331c
    0xd95b56a686f9abbae30880bb11a75e728ea33f352b1c7cc37445f4e2546ef1d3
    0x72585867d2d04e1affe2cbf2891b70545cb6d53fe6026c7da529b1349c0b8e0a
    0x1132cbb93f2db4440690c7119cdda25a91096a7421be490fc867572d45977520
    0x62267552efc25f44e1d5c2764ddb547f85b3dc35b362f8a4f57fb2f6499571c1

/-- Product of primes in `[2023, 3167]` (chunk 1). -/
@[expose]
def midChunk1 : ℕ :=
  bigHex7
    0xbb15bc1e96b616cdc9
    0xa9854008d43a3ee17ebc2c1744a840bb76a7b56673cbcff04d2c6154d7fcee1
    0x7f5a39bafd8f50f92e9239fe62341a54e243df27075a7edd1336ccea107c1c28
    0x1c71513a170115536a5ee1a07decfbadcfecdb8b2ed7ca0ae362754e03623545
    0x12b8a7b22fed72a55e1c481e2f82e0e5a26e1f6c253ac969a88c4f43895100ff
    0x9711700d696705561f477df301772843260869caeb8019b28f435de53dd74966
    0x7eb093e0fe06be9612a4f3b92083570c246b34097a6d084d4ea26bf2b367b74d

/-- Product of primes in `[3169, 4313]` (chunk 2). -/
@[expose]
def midChunk2 : ℕ :=
  bigHex7
    0x1302ac7629704a8522e4417c40d05add02fa90
    0xc6a5aded11c5ccef0e0413f8d057550b5c482418c70af831baacb93babf1307e
    0xdf5e0381815bd9602e08cff2f13835ae05c9d2008a278374698a699f46f925e7
    0x1c4a69db8ba7ec1b56490056dcb6234e5a5755acb0f71bb8c3482b797723996d
    0xe027e69659746acc5d4139f66cfb3c208138e5326d1e1c0657477aa419b63d6b
    0x39cdbef60e2bc369878a1a6abb6fcf8a55fb16432bebb35566d008ef1461362
    0xc0debc9f21b8dbb6faaed2f836ec1068975ff074b1a87b32c19308ec6f4eccc9

/-- Product of primes in `[4315, 5459]` (chunk 3). -/
@[expose]
def midChunk3 : ℕ :=
  bigHex7
    0x22b0daa695aa0f0732
    0x86f68fdc9b1b991419df47f46c5e11bbb8effdfa7bd226010ca32783cd4d13e3
    0xe31ddc38ae575e8b737d0e63341d4d14fbfdb8fe4e2e9424a308247e9127e2b4
    0x781d55ecc9a98968f65b529908f747cdd8ec7d874b1afac1a1a1a33ffa219c43
    0xaed237a0ac338ea68a3e9a23ca04e1a80a0710b84c11974c77580becf153db51
    0x675f49d9068045e3855385222af0bb410cb4daa9685f665fc98eba135b1107bb
    0xf743f0c401e20a230df416373d7353dd903f2baf7a462720f115235debbd493f

/-- Product of primes in `[5461, 6605]` (chunk 4). -/
@[expose]
def midChunk4 : ℕ :=
  bigHex7
    0x235f069aceafe893df45c9181f988b5
    0x9a4829c389d959d98bdb6380075bb27545d7ba50b9c408f9fe302b1131e7f8bb
    0xc88787c4bbdb5555dc716ed944ee0736c906d02c7a617e59eadfa43f1523e47c
    0xcd5865be098f804d61209e3a281aac5ea9f646ba478b70ba4aae6665dfd69a2f
    0xd1063fa5f33951ee771241f9c01a16bec66efaf1ff11d5f3728f382c35c480f5
    0xbc939ccb70616b75099c3ca31118d5a1fe0e366b9ba2656d6713d50fdcc9ba50
    0x280f0d3192982bcaa936297dd5a47175608c042a6b7babe245e6c00e7cea1939

/-- Product of primes in `[6607, 7751]` (chunk 5). -/
@[expose]
def midChunk5 : ℕ :=
  bigHex7
    0x13d7a68c1e26af5b1e3faf66ea8931
    0xbdf347fc89c2ac98500b5aaf7989d19aa3dfd581105b97d14bd020ca5651d0a4
    0x8f28c735e0638491518cb547bdd1a8169081fefce32ce8d0720a3f65535f2d44
    0xd66ea8a101c0f94814f6fabf18865213db8500544a28ebfe5f9b3b67a74502f5
    0x8f26295e779a4256654948c5f5ce7a6dc5598472867d24669a03f84093a4c478
    0x9898228a45ddb52e73543bc41e611e9437b430e6cc06cd6e24e971d8bddec3d1
    0x89b00f522734a96bdd1b2b81869f17ba14da04efae6b7b2554176abde4850f0f

/-- Product of primes in `[7753, 8897]` (chunk 6). -/
@[expose]
def midChunk6 : ℕ :=
  bigHex7
    0x24f9f37fd3fdfae589aacf4288c
    0x5f207dc87219920bdbaabd79896ae6523a1ecce97c543cffee84b1b1fd875255
    0xedf2c703b71de39e693f3c877ff5588fbe02b8a973fe6a64261450ec74ebd683
    0x4f920a79170bc93a5b1f2e6539678b6d64235ea9f76e91b056b069212f05d96a
    0x7484c8dcbe04da191089a3269f86937831d72c662a231bcb43571c8aee949581
    0xc0714f20445a70a4aeecf564e1be10e8dff997ca4e04759a7f820e303e78e030
    0x58d4494310d71eaf73b8d13a58bb44a602d8de83c46c4170f2af262238842f3d

/-- Product of primes in `[8899, 10035]` (chunk 7). -/
@[expose]
def midChunk7 : ℕ :=
  bigHex7
    0x14ddb4d816e3e827061586c
    0x8a110d683bcd4ebdf506cf69825f267de90f85e43bf5fb44eb8773f1d23d6028
    0xdc61ba78939935ef9c9b6e25b7d6a818051815a43d0e2d8f4db3b42f6a6fbb49
    0xd024ebe6700d1e77b01e8d3314aa40973c77bece9229de686d747ee34c31531f
    0x3d3f4a311802bba512aa268e98b79e62bba884fdaf8b2137067ae74a5a41561a
    0x1f26be04878f2e5b261ec1c52fbbdf53121651d083d29cb53a6e812a53c4ce28
    0x7c8e73c0d7f73ea726ba28d102d429accc79b2c845bf810b361b4c008f727ee3

/-- Product of all primes in `(863, 10009]`. -/
@[expose]
def midPrimesProd : ℕ :=
  ((midChunk0 * midChunk1) * (midChunk2 * midChunk3)) *
    ((midChunk4 * midChunk5) * (midChunk6 * midChunk7))

/-- The primorial $\prod_{p \le 10009} p$, covering all primes $< 10037$. -/
@[expose]
def primorial10009 : ℕ :=
  ExplicitPrimeAbundancy.primorial863 * midPrimesProd

/-- Tests whether `n` is divisible by any of the 24 odd primes in `[3, 97]`. -/
@[expose]
def hasSmallOddDiv (n : ℕ) : Bool :=
  (n % 3 == 0) || (n % 5 == 0) || (n % 7 == 0) || (n % 11 == 0) ||
  (n % 13 == 0) || (n % 17 == 0) || (n % 19 == 0) || (n % 23 == 0) ||
  (n % 29 == 0) || (n % 31 == 0) || (n % 37 == 0) || (n % 41 == 0) ||
  (n % 43 == 0) || (n % 47 == 0) || (n % 53 == 0) || (n % 59 == 0) ||
  (n % 61 == 0) || (n % 67 == 0) || (n % 71 == 0) || (n % 73 == 0) ||
  (n % 79 == 0) || (n % 83 == 0) || (n % 89 == 0) || (n % 97 == 0)

/-- No prime $p \ge 877$ satisfies `hasSmallOddDiv p = true`. -/
private theorem hasSmallOddDiv_eq_false_of_prime {p : ℕ} (hp : p.Prime) (h877 : 877 ≤ p) :
    hasSmallOddDiv p = false := by
  have hndvd : ∀ d : ℕ, 1 < d → d < 877 → (p % d == 0) = false := by
    intro d hd1 hd2
    rw [beq_eq_false_iff_ne]
    intro hmod
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  simp only [hasSmallOddDiv, Bool.or_eq_false_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
    hndvd 3 (by decide) (by decide),
    hndvd 5 (by decide) (by decide)⟩,
    hndvd 7 (by decide) (by decide)⟩,
    hndvd 11 (by decide) (by decide)⟩,
    hndvd 13 (by decide) (by decide)⟩,
    hndvd 17 (by decide) (by decide)⟩,
    hndvd 19 (by decide) (by decide)⟩,
    hndvd 23 (by decide) (by decide)⟩,
    hndvd 29 (by decide) (by decide)⟩,
    hndvd 31 (by decide) (by decide)⟩,
    hndvd 37 (by decide) (by decide)⟩,
    hndvd 41 (by decide) (by decide)⟩,
    hndvd 43 (by decide) (by decide)⟩,
    hndvd 47 (by decide) (by decide)⟩,
    hndvd 53 (by decide) (by decide)⟩,
    hndvd 59 (by decide) (by decide)⟩,
    hndvd 61 (by decide) (by decide)⟩,
    hndvd 67 (by decide) (by decide)⟩,
    hndvd 71 (by decide) (by decide)⟩,
    hndvd 73 (by decide) (by decide)⟩,
    hndvd 79 (by decide) (by decide)⟩,
    hndvd 83 (by decide) (by decide)⟩,
    hndvd 89 (by decide) (by decide)⟩,
    hndvd 97 (by decide) (by decide)⟩

/-- Direct `Nat.rec` binary-tree range checker (avoiding `Nat.brecOn` overhead in kernel WHNF). -/
@[expose]
def fastCheckRange (fuel : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun lo hi => decide (hi ≤ lo))
    (fun _ ih lo hi =>
      if hi ≤ lo then true
      else if lo + 1 == hi then f lo
      else
        let mid := (lo + hi) / 2
        ih lo mid && ih mid hi)
    fuel

private theorem fastCheckRange_sound (fuel : ℕ) (f : ℕ → Bool) :
    ∀ lo hi : ℕ, fastCheckRange fuel f lo hi = true →
      ∀ n, lo ≤ n → n < hi → f n = true := by
  induction fuel with
  | zero =>
    intro lo hi h n h1 h2
    change decide (hi ≤ lo) = true at h
    rw [decide_eq_true_eq] at h
    omega
  | succ k ih =>
    intro lo hi h n h1 h2
    change (if hi ≤ lo then true
      else if lo + 1 == hi then f lo
      else
        let mid := (lo + hi) / 2
        fastCheckRange k f lo mid && fastCheckRange k f mid hi) = true at h
    split_ifs at h with hle heq
    · omega
    · have hne : lo + 1 = hi := Nat.eq_of_beq_eq_true heq
      have : n = lo := by omega
      subst this
      exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : n < (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) h.1 n h1 hlt
      · exact ih ((lo + hi) / 2) hi h.2 n (by omega) h2

private def checkOddChunk (chunk : ℕ) (k : ℕ) : Bool :=
  let n := 2 * k + 1
  hasSmallOddDiv n || (chunk % n == 0)

private theorem chunk0_ok :
    fastCheckRange 11 (checkOddChunk midChunk0) 438 1011 = true := by
  decide +kernel

private theorem chunk1_ok :
    fastCheckRange 11 (checkOddChunk midChunk1) 1011 1584 = true := by
  decide +kernel

private theorem chunk2_ok :
    fastCheckRange 11 (checkOddChunk midChunk2) 1584 2157 = true := by
  decide +kernel

private theorem chunk3_ok :
    fastCheckRange 11 (checkOddChunk midChunk3) 2157 2730 = true := by
  decide +kernel

private theorem chunk4_ok :
    fastCheckRange 11 (checkOddChunk midChunk4) 2730 3303 = true := by
  decide +kernel

private theorem chunk5_ok :
    fastCheckRange 11 (checkOddChunk midChunk5) 3303 3876 = true := by
  decide +kernel

private theorem chunk6_ok :
    fastCheckRange 11 (checkOddChunk midChunk6) 3876 4449 = true := by
  decide +kernel

private theorem chunk7_ok :
    fastCheckRange 11 (checkOddChunk midChunk7) 4449 5018 = true := by
  decide +kernel

private theorem dvd_of_checkOddChunk {chunk k : ℕ} (hp : (2 * k + 1).Prime)
    (h877 : 877 ≤ 2 * k + 1) (hchk : checkOddChunk chunk k = true) :
    (2 * k + 1) ∣ chunk := by
  have hfalse : hasSmallOddDiv (2 * k + 1) = false :=
    hasSmallOddDiv_eq_false_of_prime hp h877
  simp only [checkOddChunk, hfalse, Bool.false_or, beq_iff_eq] at hchk
  exact Nat.dvd_of_mod_eq_zero hchk

/-- Every prime $p < 10037$ divides `primorial10009`. -/
theorem prime_dvd_primorial10009 {p : ℕ} (hp : p.Prime) (hp_lt : p < 10037) :
    p ∣ primorial10009 := by
  by_cases h877 : p < 877
  · exact dvd_mul_of_dvd_left (ExplicitPrimeAbundancy.prime_dvd_primorial863 hp h877) midPrimesProd
  · push Not at h877
    apply dvd_mul_of_dvd_right
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    set k := p / 2
    have hpk : 2 * k + 1 = p := by omega
    have hk_lo : 438 ≤ k := by omega
    have hk_hi : k < 5018 := by omega
    rw [← hpk] at hp h877 ⊢
    by_cases h1 : k < 1011
    · have hd := dvd_of_checkOddChunk hp h877
        (fastCheckRange_sound 11 _ 438 1011 chunk0_ok k hk_lo h1)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
    · by_cases h2 : k < 1584
      · have hd := dvd_of_checkOddChunk hp h877
          (fastCheckRange_sound 11 _ 1011 1584 chunk1_ok k (by omega) h2)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
      · by_cases h3 : k < 2157
        · have hd := dvd_of_checkOddChunk hp h877
            (fastCheckRange_sound 11 _ 1584 2157 chunk2_ok k (by omega) h3)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _) _
        · by_cases h4 : k < 2730
          · have hd := dvd_of_checkOddChunk hp h877
              (fastCheckRange_sound 11 _ 2157 2730 chunk3_ok k (by omega) h4)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _) _
          · by_cases h5 : k < 3303
            · have hd := dvd_of_checkOddChunk hp h877
                (fastCheckRange_sound 11 _ 2730 3303 chunk4_ok k (by omega) h5)
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
            · by_cases h6 : k < 3876
              · have hd := dvd_of_checkOddChunk hp h877
                  (fastCheckRange_sound 11 _ 3303 3876 chunk5_ok k (by omega) h6)
                exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
              · by_cases h7 : k < 4449
                · have hd := dvd_of_checkOddChunk hp h877
                    (fastCheckRange_sound 11 _ 3876 4449 chunk6_ok k (by omega) h7)
                  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _) _
                · have hd := dvd_of_checkOddChunk hp h877
                    (fastCheckRange_sound 11 _ 4449 5018 chunk7_ok k (by omega) hk_hi)
                  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _) _

/-- Any integer $q \in (10009, 10037^2)$ coprime to `primorial10009` is prime. -/
theorem prime_of_coprime_primorial10009 {q : ℕ} (hlo : 10009 < q) (hhi : q < 10037 * 10037)
    (hcop : Nat.Coprime q primorial10009) : q.Prime := by
  by_contra hnp
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd_q : p ∣ q := Nat.minFac_dvd q
  have hsq : p * p ≤ q := by
    have := Nat.minFac_sq_le_self (by omega : 0 < q) hnp
    simpa [sq] using this
  have hp_lt : p < 10037 := by nlinarith
  have hdvd_P : p ∣ primorial10009 := prime_dvd_primorial10009 hp hp_lt
  have hdvd_one : p ∣ 1 := by
    have := Nat.dvd_gcd hdvd_q hdvd_P
    rwa [hcop.gcd_eq_one] at this
  exact hp.not_dvd_one hdvd_one

/-- Modular-inverse coprimality certificate for `primorial10009`. -/
theorem coprime_of_mul_mod_primorial10009 {a u : ℕ} (h : (u * a) % primorial10009 = 1) :
    Nat.Coprime a primorial10009 := by
  rw [Nat.Coprime]
  set d := Nat.gcd a primorial10009
  have hda : d ∣ a := Nat.gcd_dvd_left a primorial10009
  have hdP : d ∣ primorial10009 := Nat.gcd_dvd_right a primorial10009
  have hd_ua : d ∣ u * a := dvd_mul_of_dvd_right hda u
  have hd_mul : d ∣ primorial10009 * (u * a / primorial10009) := dvd_mul_of_dvd_left hdP _
  have hdiv := Nat.div_add_mod (u * a) primorial10009
  rw [h] at hdiv
  have hd1 : d ∣ 1 := (Nat.dvd_add_right hd_mul).mp (hdiv.symm ▸ hd_ua)
  exact Nat.eq_one_of_dvd_one hd1

end Papers.arxiv_2609_22298
