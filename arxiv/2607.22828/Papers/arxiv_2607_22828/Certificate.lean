module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyula Károlyi, József Solymosi, "A
   Salem-Spencer-Type Construction for Large Subsets of Integer Grids with No Isosceles Right
   Triangles", arXiv:2607.22828, https://arxiv.org/abs/2607.22828v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22828.CertificateData
public import Papers.arxiv_2607_22828.CarryFreeDiamond
public import Papers.arxiv_2607_22828.Defs

/-!
# Canonical SHA-256 Digest and Finite Certificate Verification (`arXiv:2607.22828v1`)

This module formalizes a self-contained pure Lean 4 implementation of FIPS 180-4 SHA-256 over
`ByteArray`, the canonical ASCII serialization and digest of ordered Gaussian-integer lists, and
the complete finite certificate verification of Proposition 4.1 and
Appendix `\ref{app:verification}` in Gyula Károlyi and József Solymosi (`arXiv:2607.22828v1`) under
standard Lean axioms.

## Main declarations

* `sha256Hex`: pure Lean 4 FIPS 180-4 SHA-256 hexadecimal digest over `ByteArray`.
* `sha256Hex_empty`: self-test verifying the empty-message SHA-256 digest.
* `formatGaussianPoint`: canonical `"(x,y)"` formatting of a Gaussian integer.
* `canonicalPayload`: canonical ASCII serialization `"(x_1,y_1) ... (x_q,y_q)\n"` of an ordered
  list of Gaussian integers as a `ByteArray`.
* `canonicalDigest`: SHA-256 hexadecimal digest of `canonicalPayload`.
* `canonicalDigest_alphaEvolvePoints`: kernel verification that `alphaEvolvePoints` has canonical
  SHA-256 digest `"9ebeedde004c4d30a1da52f5f8fae4f148fee3d524f540c7e35369f192e83724"`.
* `isIRTCarryFree_alphaEvolvePoints`: `{z | z ∈ alphaEvolvePoints}` is IRT-carry-free in base
  `diagBase 25 = 51 + 51i`.
* `alphaEvolveCertificate_valid`: combined finite-certificate proposition certifying point count,
  distinctness, diamond membership, carry-freeness, IRT-peeling order, and canonical SHA-256
  digest for `alphaEvolvePoints`.

## Source correspondence

* `main.tex`:
  * Proposition `\label{prop:certificate}` (lines 620–641): `isIRTCarryFree_alphaEvolvePoints`,
    `canonicalDigest_alphaEvolvePoints`, `alphaEvolveCertificate_valid`.
  * Appendix `\label{app:verification}` (lines 798–934): `sha256Hex`, `sha256Hex_empty`,
    `formatGaussianPoint`, `canonicalPayload`, `canonicalDigest`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_22828

/-! ### Pure Lean 4 FIPS 180-4 SHA-256 over `ByteArray` -/

section SHA256

private def mod32 (x : Nat) : Nat := Nat.mod x 4294967296

private def nibbleXor (a b : Nat) : Nat :=
  Nat.add
    (Nat.add (Nat.mod (Nat.add (Nat.mod a 2) (Nat.mod b 2)) 2)
      (Nat.mul 2 (Nat.mod (Nat.add (Nat.mod (Nat.div a 2) 2) (Nat.mod (Nat.div b 2) 2)) 2)))
    (Nat.add
      (Nat.mul 4 (Nat.mod (Nat.add (Nat.mod (Nat.div a 4) 2) (Nat.mod (Nat.div b 4) 2)) 2))
      (Nat.mul 8 (Nat.mod (Nat.add (Nat.mod (Nat.div a 8) 2) (Nat.mod (Nat.div b 8) 2)) 2)))

private def byteXor (a b : Nat) : Nat :=
  Nat.add (nibbleXor (Nat.mod a 16) (Nat.mod b 16))
    (Nat.mul 16 (nibbleXor (Nat.div a 16) (Nat.div b 16)))

private def xor32 (a b : Nat) : Nat :=
  Nat.add
    (Nat.add (byteXor (Nat.mod a 256) (Nat.mod b 256))
      (Nat.mul 256 (byteXor (Nat.mod (Nat.div a 256) 256) (Nat.mod (Nat.div b 256) 256))))
    (Nat.add
      (Nat.mul 65536 (byteXor (Nat.mod (Nat.div a 65536) 256) (Nat.mod (Nat.div b 65536) 256)))
      (Nat.mul 16777216
        (byteXor (Nat.mod (Nat.div a 16777216) 256) (Nat.mod (Nat.div b 16777216) 256))))

private def nibbleAnd (a b : Nat) : Nat :=
  Nat.add
    (Nat.add (Nat.mul (Nat.mod a 2) (Nat.mod b 2))
      (Nat.mul 2 (Nat.mul (Nat.mod (Nat.div a 2) 2) (Nat.mod (Nat.div b 2) 2))))
    (Nat.add
      (Nat.mul 4 (Nat.mul (Nat.mod (Nat.div a 4) 2) (Nat.mod (Nat.div b 4) 2)))
      (Nat.mul 8 (Nat.mul (Nat.mod (Nat.div a 8) 2) (Nat.mod (Nat.div b 8) 2))))

private def byteAnd (a b : Nat) : Nat :=
  Nat.add (nibbleAnd (Nat.mod a 16) (Nat.mod b 16))
    (Nat.mul 16 (nibbleAnd (Nat.div a 16) (Nat.div b 16)))

private def and32 (a b : Nat) : Nat :=
  Nat.add
    (Nat.add (byteAnd (Nat.mod a 256) (Nat.mod b 256))
      (Nat.mul 256 (byteAnd (Nat.mod (Nat.div a 256) 256) (Nat.mod (Nat.div b 256) 256))))
    (Nat.add
      (Nat.mul 65536 (byteAnd (Nat.mod (Nat.div a 65536) 256) (Nat.mod (Nat.div b 65536) 256)))
      (Nat.mul 16777216
        (byteAnd (Nat.mod (Nat.div a 16777216) 256) (Nat.mod (Nat.div b 16777216) 256))))

private def rotrPow (x p2n p2comp : Nat) : Nat :=
  Nat.add (Nat.div x p2n) (Nat.mul (Nat.mod x p2n) p2comp)

private def shaCh (x y z : Nat) : Nat :=
  xor32 (and32 x y) (and32 (Nat.sub 4294967295 x) z)

private def shaMaj (x y z : Nat) : Nat :=
  xor32 (xor32 (and32 x y) (and32 x z)) (and32 y z)

private def bigSigma0 (x : Nat) : Nat :=
  xor32 (xor32 (rotrPow x 4 1073741824) (rotrPow x 8192 524288)) (rotrPow x 4194304 1024)

private def bigSigma1 (x : Nat) : Nat :=
  xor32 (xor32 (rotrPow x 64 67108864) (rotrPow x 2048 2097152)) (rotrPow x 33554432 128)

private def smallSigma0 (x : Nat) : Nat :=
  xor32 (xor32 (rotrPow x 128 33554432) (rotrPow x 262144 16384)) (Nat.div x 8)

private def smallSigma1 (x : Nat) : Nat :=
  xor32 (xor32 (rotrPow x 131072 32768) (rotrPow x 524288 8192)) (Nat.div x 1024)

private def smallPrimeFactors : List Nat :=
  [2, 3, 5, 7, 11, 13, 17]

private def isPrimeBelow324 (n : Nat) : Bool :=
  Nat.ble 2 n && smallPrimeFactors.all fun p ↦ Nat.beq n p || !(Nat.beq (Nat.mod n p) 0)

private def digits16 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private def digits20 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

private def first64Primes : List Nat :=
  digits16.flatMap fun hi ↦
    digits20.filterMap fun lo ↦
      let n := Nat.add (Nat.mul 20 hi) lo
      if Nat.ble 2 n && Nat.ble n 311 && isPrimeBelow324 n then some n else none

private def natSqrtSearch (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, lo => lo
  | k + 1, step, lo =>
    let cand := Nat.add lo step
    if Nat.ble (Nat.mul cand cand) n then
      natSqrtSearch n k (Nat.div step 2) cand
    else
      natSqrtSearch n k (Nat.div step 2) lo

private def natCbrtSearch (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, lo => lo
  | k + 1, step, lo =>
    let cand := Nat.add lo step
    if Nat.ble (Nat.mul (Nat.mul cand cand) cand) n then
      natCbrtSearch n k (Nat.div step 2) cand
    else
      natCbrtSearch n k (Nat.div step 2) lo

private structure ShaState where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat
  h6 : Nat
  h7 : Nat

private def two64Nat : Nat := Nat.mul 4294967296 4294967296
private def two96Nat : Nat := Nat.mul two64Nat 4294967296

private def mkInitialState : List Nat → ShaState
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 :: _ =>
    { h0 := mod32 (natSqrtSearch (Nat.mul p0 two64Nat) 37 68719476736 0)
      h1 := mod32 (natSqrtSearch (Nat.mul p1 two64Nat) 37 68719476736 0)
      h2 := mod32 (natSqrtSearch (Nat.mul p2 two64Nat) 37 68719476736 0)
      h3 := mod32 (natSqrtSearch (Nat.mul p3 two64Nat) 37 68719476736 0)
      h4 := mod32 (natSqrtSearch (Nat.mul p4 two64Nat) 37 68719476736 0)
      h5 := mod32 (natSqrtSearch (Nat.mul p5 two64Nat) 37 68719476736 0)
      h6 := mod32 (natSqrtSearch (Nat.mul p6 two64Nat) 37 68719476736 0)
      h7 := mod32 (natSqrtSearch (Nat.mul p7 two64Nat) 37 68719476736 0) }
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def mkRoundConstants (primes : List Nat) : List Nat :=
  primes.map fun p ↦ mod32 (natCbrtSearch (Nat.mul p two96Nat) 35 17179869184 0)

private structure ScheduleWindow where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  w8 : Nat
  w9 : Nat
  w10 : Nat
  w11 : Nat
  w12 : Nat
  w13 : Nat
  w14 : Nat
  w15 : Nat

private def runRounds (st : ShaState) (win : ScheduleWindow) : List Nat → ShaState
  | [] => st
  | k :: ks =>
    let t1 := mod32 (Nat.add (Nat.add (Nat.add st.h7 (bigSigma1 st.h4))
      (shaCh st.h4 st.h5 st.h6)) (Nat.add k win.w0))
    let t2 := mod32 (Nat.add (bigSigma0 st.h0) (shaMaj st.h0 st.h1 st.h2))
    let st' : ShaState := ⟨mod32 (Nat.add t1 t2), st.h0, st.h1, st.h2,
      mod32 (Nat.add st.h3 t1), st.h4, st.h5, st.h6⟩
    match ks with
    | [] => st'
    | _ :: _ =>
      let w16 := mod32 (Nat.add (Nat.add (smallSigma1 win.w14) win.w9)
        (Nat.add (smallSigma0 win.w1) win.w0))
      let win' : ScheduleWindow :=
        ⟨win.w1, win.w2, win.w3, win.w4, win.w5, win.w6, win.w7, win.w8,
         win.w9, win.w10, win.w11, win.w12, win.w13, win.w14, win.w15, w16⟩
      runRounds st' win' ks

private def bytesToWords : List UInt8 → List Nat
  | b0 :: b1 :: b2 :: b3 :: rest =>
    Nat.add
      (Nat.mul 256 (Nat.add (Nat.mul 256 (Nat.add (Nat.mul 256 b0.toNat) b1.toNat)) b2.toNat))
      b3.toNat :: bytesToWords rest
  | _ => []

private def compressBlock64 (ks : List Nat) (st : ShaState) (bs : List UInt8) : ShaState :=
  match bytesToWords bs with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] =>
    let win : ScheduleWindow :=
      ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩
    let out := runRounds st win ks
    ⟨mod32 (Nat.add st.h0 out.h0), mod32 (Nat.add st.h1 out.h1),
     mod32 (Nat.add st.h2 out.h2), mod32 (Nat.add st.h3 out.h3),
     mod32 (Nat.add st.h4 out.h4), mod32 (Nat.add st.h5 out.h5),
     mod32 (Nat.add st.h6 out.h6), mod32 (Nat.add st.h7 out.h7)⟩
  | _ => st

private def compressBlocks (ks : List Nat) : ShaState → List (List UInt8) → ShaState
  | st, [] => st
  | st, blk :: blks => compressBlocks ks (compressBlock64 ks st blk) blks

private structure BufferState where
  revBlocks : List (List UInt8)
  blockBytes : Nat
  revBuf : List UInt8
  cap : Nat

private def bufferBytes (revBlocks : List (List UInt8)) (blockBytes : Nat)
    (revBuf : List UInt8) : Nat → List UInt8 → BufferState
  | cap, [] => ⟨revBlocks, blockBytes, revBuf, cap⟩
  | 0, b :: bs =>
    bufferBytes ((b :: revBuf).reverse :: revBlocks) (Nat.add blockBytes 64) [] 63 bs
  | cap + 1, b :: bs =>
    bufferBytes revBlocks blockBytes (b :: revBuf) cap bs

private def finalizeBuffer (s : BufferState) : List (List UInt8) :=
  let remLen := Nat.sub 63 s.cap
  let totalBytes := Nat.add s.blockBytes remLen
  let bitLen : Nat := Nat.mul totalBytes 8
  let zeroCount := Nat.mod (Nat.sub 64 (Nat.mod (Nat.add remLen 9) 64)) 64
  let lenBytes : List UInt8 :=
    [ UInt8.ofNat (Nat.mod (Nat.div bitLen 72057594037927936) 256),
      UInt8.ofNat (Nat.mod (Nat.div bitLen 281474976710656) 256),
      UInt8.ofNat (Nat.mod (Nat.div bitLen 1099511627776) 256),
      UInt8.ofNat (Nat.mod (Nat.div bitLen 4294967296) 256),
      UInt8.ofNat (Nat.mod (Nat.div bitLen 16777216) 256),
      UInt8.ofNat (Nat.mod (Nat.div bitLen 65536) 256),
      UInt8.ofNat (Nat.mod (Nat.div bitLen 256) 256),
      UInt8.ofNat (Nat.mod bitLen 256) ]
  let trailer := (0x80 : UInt8) :: (List.replicate zeroCount 0 ++ lenBytes)
  (bufferBytes s.revBlocks s.blockBytes s.revBuf s.cap trailer).revBlocks.reverse

private def hexDigitChar (n : Nat) : Char :=
  let v := Nat.mod n 16
  if Nat.blt v 10 then Char.ofNat (Nat.add 48 v) else Char.ofNat (Nat.add 87 v)

private def word32HexChars (w : Nat) : List Char :=
  [ hexDigitChar (Nat.div w 268435456), hexDigitChar (Nat.div w 16777216),
    hexDigitChar (Nat.div w 1048576), hexDigitChar (Nat.div w 65536),
    hexDigitChar (Nat.div w 4096), hexDigitChar (Nat.div w 256),
    hexDigitChar (Nat.div w 16), hexDigitChar w ]

private def formatDigestState (final : ShaState) : String :=
  String.ofList
    (word32HexChars final.h0 ++ word32HexChars final.h1 ++
     word32HexChars final.h2 ++ word32HexChars final.h3 ++
     word32HexChars final.h4 ++ word32HexChars final.h5 ++
     word32HexChars final.h6 ++ word32HexChars final.h7)

/-- Pure Lean 4 FIPS 180-4 SHA-256 digest of a `ByteArray` as a 64-character lowercase hexadecimal
string. -/
def sha256Hex (msg : ByteArray) : String :=
  let primes := first64Primes
  let init := mkInitialState primes
  let ks := mkRoundConstants primes
  let blks := finalizeBuffer (bufferBytes [] 0 [] 63 msg.data.toList)
  formatDigestState (compressBlocks ks init blks)

/-- Self-test verifying the FIPS 180-4 SHA-256 hexadecimal digest of the empty byte array. -/
theorem sha256Hex_empty :
    sha256Hex ByteArray.empty =
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" :=
  Eq.refl _

end SHA256

/-! ### Canonical ASCII serialization and certificate digest -/

section CanonicalDigest

/-- Canonical `"(x,y)"` string representation of a Gaussian integer `z = x + i y` with no internal
spaces. -/
def formatGaussianPoint (z : GaussianInt) : String :=
  "(" ++ toString z.re ++ "," ++ toString z.im ++ ")"

/-- Definitional unfolding of `formatGaussianPoint`. -/
theorem formatGaussianPoint_def (z : GaussianInt) :
    formatGaussianPoint z = "(" ++ toString z.re ++ "," ++ toString z.im ++ ")" := by
  rfl

/-- Canonical space-separated ASCII serialization `"(x_1,y_1) ... (x_q,y_q)\n"` of an ordered list
of Gaussian integers as a `ByteArray`. -/
def canonicalPayload (pts : List GaussianInt) : ByteArray :=
  (" ".intercalate (pts.map formatGaussianPoint) ++ "\n").toUTF8

/-- Definitional unfolding of `canonicalPayload`. -/
theorem canonicalPayload_def (pts : List GaussianInt) :
    canonicalPayload pts =
      (" ".intercalate (pts.map formatGaussianPoint) ++ "\n").toUTF8 := by
  rfl

/-- Canonical SHA-256 hexadecimal digest of an ordered list of Gaussian integers. -/
def canonicalDigest (pts : List GaussianInt) : String :=
  sha256Hex (canonicalPayload pts)

/-- Definitional unfolding of `canonicalDigest`. -/
theorem canonicalDigest_def (pts : List GaussianInt) :
    canonicalDigest pts = sha256Hex (canonicalPayload pts) := by
  rfl

private def natDigitsAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let b := UInt8.ofNat (48 + n % 10)
    let q := n / 10
    if q == 0 then b :: acc else natDigitsAux fuel q (b :: acc)

private lemma natDigitsAux_append (fuel n : Nat) (acc₁ acc₂ : List UInt8) :
    natDigitsAux fuel n acc₁ ++ acc₂ = natDigitsAux fuel n (acc₁ ++ acc₂) := by
  induction fuel generalizing n acc₁ with
  | zero => rfl
  | succ fuel ih =>
    simp only [natDigitsAux]
    split
    · rfl
    · exact ih (n / 10) (UInt8.ofNat (48 + n % 10) :: acc₁)

private lemma natDigitsAux_eq_of_lt {fuel₁ fuel₂ n : Nat} (h₁ : n < fuel₁) (h₂ : n < fuel₂)
    (acc : List UInt8) :
    natDigitsAux fuel₁ n acc = natDigitsAux fuel₂ n acc := by
  induction fuel₁ generalizing fuel₂ n acc with
  | zero => omega
  | succ f₁ ih =>
    cases fuel₂ with
    | zero => omega
    | succ f₂ =>
      simp only [natDigitsAux]
      split
      · rfl
      · rename_i hq
        have hq0 : n / 10 ≠ 0 := by simpa using hq
        exact ih (by omega) (by omega) _

private lemma utf8EncodeChar_digitChar {d : Nat} (hd : d < 10) :
    String.utf8EncodeChar (Nat.digitChar d) = [UInt8.ofNat (48 + d)] := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Nat.digitChar_eq_zero.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_one.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_two.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_three.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_four.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_five.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_six.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_seven.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_eight.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_nine.mpr rfl]; rfl

private lemma ofList_toByteArray_toList (cs : List Char) :
    (String.ofList cs).toByteArray.data.toList = cs.flatMap String.utf8EncodeChar := by
  change (cs.flatMap String.utf8EncodeChar).toByteArray.data.toList = _
  exact List.toList_data_toByteArray

private lemma toString_nat_toList (n : Nat) :
    (toString n).toByteArray.data.toList = natDigitsAux (n + 1) n [] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toString_eq_ofList_toDigits, ofList_toByteArray_toList]
    by_cases h10 : n < 10
    · rw [Nat.toDigits_of_lt_base h10, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        utf8EncodeChar_digitChar h10]
      simp only [natDigitsAux]
      have hdiv : n / 10 = 0 := by omega
      have hmod : n % 10 = n := by omega
      rw [hdiv, hmod]
      rfl
    · have hge : 10 ≤ n := by omega
      rw [Nat.toDigits_of_base_le (by decide) hge, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        utf8EncodeChar_digitChar (Nat.mod_lt n (by decide))]
      have hdiv_lt : n / 10 < n := by omega
      have hrec := ih (n / 10) hdiv_lt
      rw [Nat.toString_eq_ofList_toDigits, ofList_toByteArray_toList] at hrec
      rw [hrec, natDigitsAux_append, List.nil_append]
      conv_rhs => rw [natDigitsAux]
      have hq : (n / 10 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [hq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact natDigitsAux_eq_of_lt (by omega) hdiv_lt _

private def intToAsciiBytes : ℤ → List UInt8
  | .ofNat n => natDigitsAux (n + 1) n []
  | .negSucc n => 45 :: natDigitsAux (n + 2) (n + 1) []

private lemma toByteArray_append_toList (s t : String) :
    (s ++ t).toByteArray.data.toList =
      s.toByteArray.data.toList ++ t.toByteArray.data.toList := by
  rw [String.toByteArray_append]
  rcases s.toByteArray with ⟨⟨ls⟩⟩
  rcases t.toByteArray with ⟨⟨lt⟩⟩
  rfl

private lemma toString_int_toList (x : ℤ) :
    (toString x).toByteArray.data.toList = intToAsciiBytes x := by
  cases x with
  | ofNat n =>
    have hstr : toString (Int.ofNat n) = toString n := by
      rw [Int.toString_eq_repr, Int.repr_eq_ite]
      simp [Nat.repr_eq_ofList_toDigits]
    rw [hstr]
    exact toString_nat_toList n
  | negSucc n =>
    have hstr : toString (Int.negSucc n) = "-" ++ toString (n + 1) := by
      rw [Int.toString_eq_repr, Int.repr_eq_ite]
      have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
      have hto : (-Int.negSucc n).toNat = n + 1 := rfl
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg, hto,
        Nat.toString_eq_ofList_toDigits, Nat.repr_eq_ofList_toDigits]
    rw [hstr, toByteArray_append_toList, toString_nat_toList]
    rfl

private def pointBytes (z : GaussianInt) : List UInt8 :=
  40 :: (intToAsciiBytes z.re ++ (44 :: (intToAsciiBytes z.im ++ [41])))

private lemma formatGaussianPoint_toList (z : GaussianInt) :
    (formatGaussianPoint z).toByteArray.data.toList = pointBytes z := by
  simp only [formatGaussianPoint_def, toByteArray_append_toList, toString_int_toList]
  have hlp : "(".toByteArray.data.toList = [40] := Eq.refl _
  have hcm : ",".toByteArray.data.toList = [44] := Eq.refl _
  have hrp : ")".toByteArray.data.toList = [41] := Eq.refl _
  rw [hlp, hcm, hrp]
  simp only [pointBytes, List.cons_append, List.nil_append, List.append_assoc]

private def blockSpaceBytes : List GaussianInt → List UInt8
  | [] => []
  | z :: zs => pointBytes z ++ (32 :: blockSpaceBytes zs)

private def blockEndBytes : List GaussianInt → List UInt8
  | [] => [10]
  | [z] => pointBytes z ++ [10]
  | z :: w :: zs => pointBytes z ++ (32 :: blockEndBytes (w :: zs))

private lemma payload_toList_append_nonempty (b : List GaussianInt) {rest : List GaussianInt}
    (hrest : rest ≠ []) :
    (" ".intercalate ((b ++ rest).map formatGaussianPoint) ++ "\n").toByteArray.data.toList =
      blockSpaceBytes b ++
        (" ".intercalate (rest.map formatGaussianPoint) ++ "\n").toByteArray.data.toList := by
  induction b with
  | nil => rfl
  | cons z zs ih =>
    have hne : ((zs ++ rest).map formatGaussianPoint) ≠ [] := by
      simp [hrest]
    rw [List.cons_append, List.map_cons, String.intercalate_cons_of_ne_nil hne,
      String.append_assoc, String.append_assoc, toByteArray_append_toList,
      toByteArray_append_toList, formatGaussianPoint_toList, ih]
    have hsp : " ".toByteArray.data.toList = [32] := Eq.refl _
    rw [hsp]
    simp only [blockSpaceBytes, List.append_assoc, List.cons_append, List.nil_append]

private lemma payload_toList_end (b : List GaussianInt) :
    (" ".intercalate (b.map formatGaussianPoint) ++ "\n").toByteArray.data.toList =
      blockEndBytes b := by
  induction b with
  | nil =>
    simp only [List.map_nil, String.intercalate_nil, String.empty_append]
    rfl
  | cons z zs ih =>
    cases zs with
    | nil =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton,
        toByteArray_append_toList, formatGaussianPoint_toList, blockEndBytes]
      rfl
    | cons w ws =>
      simp only [List.map_cons, String.intercalate_cons_cons, String.append_assoc,
        toByteArray_append_toList, formatGaussianPoint_toList, blockEndBytes]
      rw [← ih]
      rfl

private def alphaByteChunks : List (List UInt8) :=
  [ blockSpaceBytes alphaEvolveBlocks[0],
    blockSpaceBytes alphaEvolveBlocks[1],
    blockSpaceBytes alphaEvolveBlocks[2],
    blockSpaceBytes alphaEvolveBlocks[3],
    blockSpaceBytes alphaEvolveBlocks[4],
    blockSpaceBytes alphaEvolveBlocks[5],
    blockSpaceBytes alphaEvolveBlocks[6],
    blockEndBytes alphaEvolveBlocks[7] ]

private lemma canonicalPayload_alphaEvolvePoints_toList :
    (canonicalPayload alphaEvolvePoints).data.toList = alphaByteChunks.flatten := by
  rw [canonicalPayload_def, String.toUTF8_eq_toByteArray, alphaEvolvePoints_def]
  have h0 : alphaEvolveBlocks = alphaEvolveBlocks[0] :: alphaEvolveBlocks.drop 1 :=
    Eq.refl _
  have h1 : alphaEvolveBlocks.drop 1 = alphaEvolveBlocks[1] :: alphaEvolveBlocks.drop 2 :=
    Eq.refl _
  have h2 : alphaEvolveBlocks.drop 2 = alphaEvolveBlocks[2] :: alphaEvolveBlocks.drop 3 :=
    Eq.refl _
  have h3 : alphaEvolveBlocks.drop 3 = alphaEvolveBlocks[3] :: alphaEvolveBlocks.drop 4 :=
    Eq.refl _
  have h4 : alphaEvolveBlocks.drop 4 = alphaEvolveBlocks[4] :: alphaEvolveBlocks.drop 5 :=
    Eq.refl _
  have h5 : alphaEvolveBlocks.drop 5 = alphaEvolveBlocks[5] :: alphaEvolveBlocks.drop 6 :=
    Eq.refl _
  have h6 : alphaEvolveBlocks.drop 6 = alphaEvolveBlocks[6] :: alphaEvolveBlocks.drop 7 :=
    Eq.refl _
  have h7 : alphaEvolveBlocks.drop 7 = [alphaEvolveBlocks[7]] :=
    Eq.refl _
  rw [h0, List.flatten_cons, payload_toList_append_nonempty _ (by decide),
    h1, List.flatten_cons, payload_toList_append_nonempty _ (by decide),
    h2, List.flatten_cons, payload_toList_append_nonempty _ (by decide),
    h3, List.flatten_cons, payload_toList_append_nonempty _ (by decide),
    h4, List.flatten_cons, payload_toList_append_nonempty _ (by decide),
    h5, List.flatten_cons, payload_toList_append_nonempty _ (by decide),
    h6, List.flatten_cons, payload_toList_append_nonempty _ (by decide),
    h7, List.flatten_singleton, payload_toList_end]
  simp only [alphaByteChunks, List.flatten_cons, List.flatten_nil, List.append_nil]

private lemma bufferBytes_append (rb : List (List UInt8)) (bb : Nat)
    (rev : List UInt8) (cap : Nat) (xs ys : List UInt8) :
    bufferBytes rb bb rev cap (xs ++ ys) =
      let s := bufferBytes rb bb rev cap xs
      bufferBytes s.revBlocks s.blockBytes s.revBuf s.cap ys := by
  induction xs generalizing rb bb rev cap with
  | nil => rfl
  | cons b xs ih =>
    cases cap with
    | zero => exact ih _ _ _ _
    | succ cap' => exact ih _ _ _ _

private def bufferChunks : BufferState → List (List UInt8) → BufferState
  | s, [] => s
  | s, c :: cs => bufferChunks (bufferBytes s.revBlocks s.blockBytes s.revBuf s.cap c) cs

private lemma bufferBytes_flatten (s : BufferState) (cs : List (List UInt8)) :
    bufferBytes s.revBlocks s.blockBytes s.revBuf s.cap cs.flatten = bufferChunks s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatten_cons, bufferBytes_append]
    exact ih (bufferBytes s.revBlocks s.blockBytes s.revBuf s.cap c)

private def alphaPaddedBlocks : List (List UInt8) :=
  finalizeBuffer (bufferChunks ⟨[], 0, [], 63⟩ alphaByteChunks)

private lemma mkInitialState_first64Primes :
    mkInitialState first64Primes =
      ⟨1779033703, 3144134277, 1013904242, 2773480762,
       1359893119, 2600822924, 528734635, 1541459225⟩ :=
  Eq.refl _

private lemma compressBlocks_step {ks : List Nat} {st st' : ShaState}
    {blks tail : List (List UInt8)} {blk : List UInt8}
    (hsplit : blks = blk :: tail) (hcomp : compressBlock64 ks st blk = st') :
    compressBlocks ks st blks = compressBlocks ks st' tail := by
  rw [hsplit, compressBlocks, hcomp]

private lemma compressBlocks_alpha_part1 :
    compressBlocks (mkRoundConstants first64Primes)
      ⟨1779033703, 3144134277, 1013904242, 2773480762,
       1359893119, 2600822924, 528734635, 1541459225⟩
      alphaPaddedBlocks =
    compressBlocks (mkRoundConstants first64Primes)
      ⟨3846562129, 1864260331, 3530960839, 2856930876,
       774272756, 1802402773, 2330819987, 3648211410⟩
      (alphaPaddedBlocks.drop 7) :=
  (compressBlocks_step (st' := ⟨978736281, 4238751228, 1901367667, 465961418,
    1147742468, 385815277, 580875761, 945045924⟩)
    (tail := alphaPaddedBlocks.drop 1) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨2387444082, 3080993773, 2087747139, 269508307,
    1460059192, 662178856, 2308595922, 4019971903⟩)
    (tail := alphaPaddedBlocks.drop 2) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨1010463784, 429166966, 3639869695, 3606618739,
    3105926913, 917991948, 2531121199, 2644074844⟩)
    (tail := alphaPaddedBlocks.drop 3) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨3530720674, 279739064, 2124140877, 2051174742,
    1533637194, 1028165598, 2064780336, 1407915142⟩)
    (tail := alphaPaddedBlocks.drop 4) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨2368715557, 1150586199, 4066936811, 2786313360,
    389227141, 3379530422, 269448907, 1880736652⟩)
    (tail := alphaPaddedBlocks.drop 5) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨2510019169, 2029081199, 3989580233, 1050616934,
    2241549385, 1351503616, 1634159423, 1588191784⟩)
    (tail := alphaPaddedBlocks.drop 6) (Eq.refl _) (Eq.refl _)).trans <|
  compressBlocks_step (st' := ⟨3846562129, 1864260331, 3530960839, 2856930876,
    774272756, 1802402773, 2330819987, 3648211410⟩)
    (tail := alphaPaddedBlocks.drop 7) (Eq.refl _) (Eq.refl _)

private lemma compressBlocks_alpha_part2 :
    compressBlocks (mkRoundConstants first64Primes)
      ⟨3846562129, 1864260331, 3530960839, 2856930876,
       774272756, 1802402773, 2330819987, 3648211410⟩
      (alphaPaddedBlocks.drop 7) =
    compressBlocks (mkRoundConstants first64Primes)
      ⟨3413527578, 677635751, 2451154744, 3421711589,
       2921128590, 1468255154, 4107435483, 4083216730⟩
      (alphaPaddedBlocks.drop 14) :=
  (compressBlocks_step (st' := ⟨656092050, 3077986298, 2490749455, 3183455742,
    168329307, 2524718550, 4044458218, 458676586⟩)
    (tail := alphaPaddedBlocks.drop 8) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨3758691416, 613429441, 1840836930, 952452874,
    991084442, 2110298227, 210398956, 4168149684⟩)
    (tail := alphaPaddedBlocks.drop 9) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨1565275606, 1069571760, 726367531, 1794860416,
    3547655230, 3233552532, 2634280597, 2688192192⟩)
    (tail := alphaPaddedBlocks.drop 10) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨3940231810, 1009758266, 4076893777, 3186406885,
    3743648717, 2551608454, 1369815075, 3462201609⟩)
    (tail := alphaPaddedBlocks.drop 11) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨3494583090, 1359735509, 3375330072, 1652310396,
    4264302740, 1073019216, 3941102524, 2882595521⟩)
    (tail := alphaPaddedBlocks.drop 12) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨1889085598, 3553084337, 2677401997, 1793262667,
    1424797540, 2387453401, 1623728409, 1150920486⟩)
    (tail := alphaPaddedBlocks.drop 13) (Eq.refl _) (Eq.refl _)).trans <|
  compressBlocks_step (st' := ⟨3413527578, 677635751, 2451154744, 3421711589,
    2921128590, 1468255154, 4107435483, 4083216730⟩)
    (tail := alphaPaddedBlocks.drop 14) (Eq.refl _) (Eq.refl _)

private lemma compressBlocks_alpha_part3 :
    compressBlocks (mkRoundConstants first64Primes)
      ⟨3413527578, 677635751, 2451154744, 3421711589,
       2921128590, 1468255154, 4107435483, 4083216730⟩
      (alphaPaddedBlocks.drop 14) =
    compressBlocks (mkRoundConstants first64Primes)
      ⟨3893221476, 3794006398, 2225296333, 2030047583,
       3612281345, 3476675671, 1991392378, 3727590776⟩
      (alphaPaddedBlocks.drop 21) :=
  (compressBlocks_step (st' := ⟨3763401995, 4194009462, 166770635, 4069259189,
    3607672483, 3910472981, 3463932541, 596813898⟩)
    (tail := alphaPaddedBlocks.drop 15) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨3741675827, 2592257316, 3965576965, 2166932951,
    1751360461, 3961506702, 4125110151, 216391760⟩)
    (tail := alphaPaddedBlocks.drop 16) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨1091582370, 3176841666, 2740031686, 2011377982,
    1902185109, 1472969883, 2020236623, 2077766343⟩)
    (tail := alphaPaddedBlocks.drop 17) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨1439501852, 1707515675, 3353743168, 3100050048,
    1397150231, 754823560, 1654031618, 947401226⟩)
    (tail := alphaPaddedBlocks.drop 18) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨569772460, 1342306072, 2011622206, 43013675,
    1004143808, 1462753493, 3611645029, 435674603⟩)
    (tail := alphaPaddedBlocks.drop 19) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨4007994546, 3481308184, 2841267942, 2828940295,
    158543510, 1089844003, 2399326068, 1481936340⟩)
    (tail := alphaPaddedBlocks.drop 20) (Eq.refl _) (Eq.refl _)).trans <|
  compressBlocks_step (st' := ⟨3893221476, 3794006398, 2225296333, 2030047583,
    3612281345, 3476675671, 1991392378, 3727590776⟩)
    (tail := alphaPaddedBlocks.drop 21) (Eq.refl _) (Eq.refl _)

private lemma compressBlocks_alpha_part4 :
    compressBlocks (mkRoundConstants first64Primes)
      ⟨3893221476, 3794006398, 2225296333, 2030047583,
       3612281345, 3476675671, 1991392378, 3727590776⟩
      (alphaPaddedBlocks.drop 21) =
    compressBlocks (mkRoundConstants first64Primes)
      ⟨3814599856, 3929194101, 395202906, 1414216862,
       2710007137, 1432196797, 2458516956, 3542912671⟩
      (alphaPaddedBlocks.drop 28) :=
  (compressBlocks_step (st' := ⟨4214969499, 184987189, 1626359668, 1807744237,
    2293928399, 1516656628, 1554628681, 2987721821⟩)
    (tail := alphaPaddedBlocks.drop 22) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨3410999983, 2668964310, 3392133142, 1666199997,
    3734068839, 3694867212, 3553459096, 475381468⟩)
    (tail := alphaPaddedBlocks.drop 23) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨1214782279, 829745207, 4174049393, 32009091,
    3695652538, 2062882407, 2982939109, 2652694040⟩)
    (tail := alphaPaddedBlocks.drop 24) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨2141397490, 1417886976, 2738897943, 3949341302,
    1839734931, 3938312623, 3951135358, 1361223472⟩)
    (tail := alphaPaddedBlocks.drop 25) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨2722548622, 2543641914, 1124874105, 4033435370,
    4241805300, 3237653735, 1681973303, 611532639⟩)
    (tail := alphaPaddedBlocks.drop 26) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨1116403519, 2967719297, 494747519, 3969336450,
    1716046215, 4131263418, 159963455, 1600296218⟩)
    (tail := alphaPaddedBlocks.drop 27) (Eq.refl _) (Eq.refl _)).trans <|
  compressBlocks_step (st' := ⟨3814599856, 3929194101, 395202906, 1414216862,
    2710007137, 1432196797, 2458516956, 3542912671⟩)
    (tail := alphaPaddedBlocks.drop 28) (Eq.refl _) (Eq.refl _)

private lemma compressBlocks_alpha_part5 :
    compressBlocks (mkRoundConstants first64Primes)
      ⟨3814599856, 3929194101, 395202906, 1414216862,
       2710007137, 1432196797, 2458516956, 3542912671⟩
      (alphaPaddedBlocks.drop 28) =
      ⟨2663312862, 5000496, 2715439861, 4177192177,
       1224664021, 620052679, 3813894641, 2464692004⟩ :=
  (compressBlocks_step (st' := ⟨1871070001, 1444980567, 1235074816, 1441320892,
    4014667109, 2478947681, 2367117388, 211216489⟩)
    (tail := alphaPaddedBlocks.drop 29) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨10888872, 105119224, 3631296096, 2350236815,
    1292567188, 1753278553, 3864347184, 1943615515⟩)
    (tail := alphaPaddedBlocks.drop 30) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨2232659608, 4148844958, 991710183, 800922746,
    2279787428, 3960011705, 2343431107, 843079766⟩)
    (tail := alphaPaddedBlocks.drop 31) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨1498864760, 172863768, 2344970541, 2222347302,
    4031180819, 284168611, 377354559, 770841592⟩)
    (tail := alphaPaddedBlocks.drop 32) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨1954330187, 3555090213, 1595219078, 3545561080,
    3366609128, 3975893719, 1843474847, 244779743⟩)
    (tail := alphaPaddedBlocks.drop 33) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨4100036007, 85310732, 2353213467, 1618351948,
    870371738, 2886586484, 2470663640, 2899191543⟩)
    (tail := alphaPaddedBlocks.drop 34) (Eq.refl _) (Eq.refl _)).trans <|
  (compressBlocks_step (st' := ⟨2663312862, 5000496, 2715439861, 4177192177,
    1224664021, 620052679, 3813894641, 2464692004⟩)
    (tail := []) (Eq.refl _) (Eq.refl _)).trans <|
  Eq.refl _

private lemma compressBlocks_alphaPaddedBlocks :
    compressBlocks (mkRoundConstants first64Primes) (mkInitialState first64Primes)
      alphaPaddedBlocks =
      ⟨2663312862, 5000496, 2715439861, 4177192177,
       1224664021, 620052679, 3813894641, 2464692004⟩ := by
  rw [mkInitialState_first64Primes, compressBlocks_alpha_part1, compressBlocks_alpha_part2,
    compressBlocks_alpha_part3, compressBlocks_alpha_part4, compressBlocks_alpha_part5]

/-- The canonical SHA-256 digest of the ordered 281-point list `alphaEvolvePoints` equals
`"9ebeedde004c4d30a1da52f5f8fae4f148fee3d524f540c7e35369f192e83724"`. -/
theorem canonicalDigest_alphaEvolvePoints :
    canonicalDigest alphaEvolvePoints =
      "9ebeedde004c4d30a1da52f5f8fae4f148fee3d524f540c7e35369f192e83724" := by
  rw [canonicalDigest_def]
  change formatDigestState
    (compressBlocks (mkRoundConstants first64Primes) (mkInitialState first64Primes)
      (finalizeBuffer
        (bufferBytes [] 0 [] 63 (canonicalPayload alphaEvolvePoints).data.toList))) = _
  rw [canonicalPayload_alphaEvolvePoints_toList,
    bufferBytes_flatten ⟨[], 0, [], 63⟩ alphaByteChunks]
  change formatDigestState
    (compressBlocks (mkRoundConstants first64Primes) (mkInitialState first64Primes)
      alphaPaddedBlocks) = _
  rw [compressBlocks_alphaPaddedBlocks]
  exact Eq.refl _

end CanonicalDigest

/-! ### Complete finite certificate verification -/

section CertificateVerification

/-- The 281-point digit set `{z | z ∈ alphaEvolvePoints}` is IRT-carry-free in base
`diagBase 25 = 51 + 51i`. -/
theorem isIRTCarryFree_alphaEvolvePoints :
    IsIRTCarryFree (diagBase 25) {z | z ∈ alphaEvolvePoints} :=
  (isIRTCarryFree_carryFreeDiamond 25).mono fun _ hz ↦
    alphaEvolvePoints_mem_carryFreeDiamond hz

/-- Complete verification of the ordered 281-point Gaussian-digit certificate `alphaEvolvePoints`
in base `diagBase 25 = 51 + 51i`: exact point count `281`, pairwise distinctness, containment in
`carryFreeDiamond 25`, the IRT-carry-free property in base `diagBase 25`, the IRT-peeling order
property, and the canonical SHA-256 digest. -/
theorem alphaEvolveCertificate_valid :
    alphaEvolvePoints.length = 281 ∧
      alphaEvolvePoints.Nodup ∧
      (∀ z ∈ alphaEvolvePoints, z ∈ carryFreeDiamond 25) ∧
      IsIRTCarryFree (diagBase 25) {z | z ∈ alphaEvolvePoints} ∧
      IsIRTPeelingOrder alphaEvolvePoints ∧
      canonicalDigest alphaEvolvePoints =
        "9ebeedde004c4d30a1da52f5f8fae4f148fee3d524f540c7e35369f192e83724" :=
  ⟨alphaEvolvePoints_length,
   alphaEvolvePoints_nodup,
   fun _ hz ↦ alphaEvolvePoints_mem_carryFreeDiamond hz,
   isIRTCarryFree_alphaEvolvePoints,
   isIRTPeelingOrder_alphaEvolvePoints,
   canonicalDigest_alphaEvolvePoints⟩

end CertificateVerification

end Papers.arxiv_2607_22828
