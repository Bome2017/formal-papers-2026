module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "Formal Foundations and
   Proof-Carrying Certificates for q-ary Covering Codes in Lean 4", arXiv:2606.09600 (v1),
   https://arxiv.org/abs/2606.09600v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09600.ExactCertificates
public import Papers.arxiv_2606_09600.VanLaarhoven
public import Papers.arxiv_2606_09600.StructuralRelations

/-!
# Proof-Carrying Trace Language and Covering-Code Database

Formalizes Section 9 (`subsec:db-architecture`, `subsec:db-trust-boundary`,
`subsec:db-vlaarhoven-integration`, `subsec:db-selected-exact`, `subsec:db-closure`), Table 4
(`tab:db-certificate-map`), and Table 7 (`tab:closure-diagnostics`) of Andreas Florath, *Formal
Foundations and Proof-Carrying Certificates for q-ary Covering Codes in Lean 4*
(`arXiv:2606.09600v1`), proved under standard Lean axioms without `native_decide`.

## Main declarations
* Primitive bound leaves: `Papers.arxiv_2606_09600.UpperPrimitive`,
  `Papers.arxiv_2606_09600.LowerPrimitive`,
  `Papers.arxiv_2606_09600.UpperPrimitive.valid`,
  `Papers.arxiv_2606_09600.LowerPrimitive.valid`.
* Proof-carrying traces and replay theorems:
  `Papers.arxiv_2606_09600.UpperTrace`,
  `Papers.arxiv_2606_09600.LowerTrace`,
  `Papers.arxiv_2606_09600.UpperTrace.valid`,
  `Papers.arxiv_2606_09600.LowerTrace.valid`.
* Database entries, consistency, and query API:
  `Papers.arxiv_2606_09600.BestBounds`,
  `Papers.arxiv_2606_09600.BestBounds.ofTraces`,
  `Papers.arxiv_2606_09600.BestBounds.consistent`,
  `Papers.arxiv_2606_09600.BestBounds.exact`,
  `Papers.arxiv_2606_09600.bestBounds`,
  `Papers.arxiv_2606_09600.bestBounds_consistent`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 9,
  Table 4, Table 5,
  Appendix A (`\label{app:artifact-map}`, Table 6), Appendix B (`\label{app:closure-diagnostics}`,
  Table 7 `\label{tab:closure-diagnostics}`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

section PrimitiveSources

/-- Primitive upper-bound certificate sources registered in the database. -/
inductive UpperPrimitive : Type where
  /-- Full-space trivial cover `K_q(n, r) ≤ q ^ n`. -/
  | trivialSpace (q n r : ℕ)
  /-- Single-word cover `K_q(n, r) ≤ 1` when the space is nonempty and `n ≤ r`. -/
  | largeRadius (q n r : ℕ) (hne : 0 < q ∨ n = 0) (hr : n ≤ r)
  /-- Constant-symbol pigeonhole upper bound `K_q(n, r) ≤ q` when `q * (n - r - 1) < n`. -/
  | constCode (q n r : ℕ) (hpig : q * (n - r - 1) < n)
  /-- Uniform two-block cyclic construction `K_q(3, 1) ≤ (q / 2) ^ 2 + (q - q / 2) ^ 2`. -/
  | twoBlockCyclic331 (q : ℕ)
  /-- Explicit 7-word binary code witnessing `K_2(5, 1) ≤ 7`. -/
  | binary251
  /-- Explicit 4-word binary code witnessing `K_2(6, 2) ≤ 4`. -/
  | binary262
  /-- Binary `[7, 4, 3]_2` Hamming code witnessing `K_2(7, 1) ≤ 16`. -/
  | binaryHamming7
  /-- Ternary `[4, 2, 3]_3` projective Hamming code witnessing `K_3(4, 1) ≤ 9`. -/
  | ternaryHamming4
  /-- Quaternary `[5, 3, 3]_4` projective Hamming code witnessing `K_4(5, 1) ≤ 64`. -/
  | quaternaryHamming5
  /-- Explicit van Laarhoven ternary code witnessing `K_3(6, 1) ≤ 73`. -/
  | vanLaarhoven6
  /-- Explicit 1-coset lifted van Laarhoven ternary code witnessing `K_3(7, 1) ≤ 186`. -/
  | vanLaarhoven7
  /-- Explicit Blokhuis--Lam van Laarhoven ternary code witnessing `K_3(8, 1) ≤ 486`. -/
  | vanLaarhoven8
  /-- Empty ambient space (`q = 0`, `0 < n`) covered by `∅` with `K_0(n, r) ≤ 0`. -/
  | emptySpace (n r : ℕ) (hn : 0 < n)
  /-- Near-diameter constant-word code witnessing `K_q(n, n - 1) ≤ q` for `1 ≤ n`. -/
  | nearDiameter (q n : ℕ) (hn : 1 ≤ n)

/-- Alphabet size `q` associated with an `UpperPrimitive`. -/
@[expose] def UpperPrimitive.q : UpperPrimitive → ℕ
  | .trivialSpace q _ _ => q
  | .largeRadius q _ _ _ _ => q
  | .constCode q _ _ _ => q
  | .twoBlockCyclic331 q => q
  | .binary251 => 2
  | .binary262 => 2
  | .binaryHamming7 => 2
  | .ternaryHamming4 => 3
  | .quaternaryHamming5 => 4
  | .vanLaarhoven6 => 3
  | .vanLaarhoven7 => 3
  | .vanLaarhoven8 => 3
  | .emptySpace _ _ _ => 0
  | .nearDiameter q _ _ => q

/-- Word length `n` associated with an `UpperPrimitive`. -/
@[expose] def UpperPrimitive.n : UpperPrimitive → ℕ
  | .trivialSpace _ n _ => n
  | .largeRadius _ n _ _ _ => n
  | .constCode _ n _ _ => n
  | .twoBlockCyclic331 _ => 3
  | .binary251 => 5
  | .binary262 => 6
  | .binaryHamming7 => 7
  | .ternaryHamming4 => 4
  | .quaternaryHamming5 => 5
  | .vanLaarhoven6 => 6
  | .vanLaarhoven7 => 7
  | .vanLaarhoven8 => 8
  | .emptySpace n _ _ => n
  | .nearDiameter _ n _ => n

/-- Covering radius `r` associated with an `UpperPrimitive`. -/
@[expose] def UpperPrimitive.r : UpperPrimitive → ℕ
  | .trivialSpace _ _ r => r
  | .largeRadius _ _ r _ _ => r
  | .constCode _ _ r _ => r
  | .twoBlockCyclic331 _ => 1
  | .binary251 => 1
  | .binary262 => 2
  | .binaryHamming7 => 1
  | .ternaryHamming4 => 1
  | .quaternaryHamming5 => 1
  | .vanLaarhoven6 => 1
  | .vanLaarhoven7 => 1
  | .vanLaarhoven8 => 1
  | .emptySpace _ r _ => r
  | .nearDiameter _ n _ => n - 1

/-- Upper bound `U` certified by an `UpperPrimitive`. -/
@[expose] def UpperPrimitive.bound : UpperPrimitive → ℕ
  | .trivialSpace q n _ => q ^ n
  | .largeRadius _ _ _ _ _ => 1
  | .constCode q _ _ _ => q
  | .twoBlockCyclic331 q => (q / 2) ^ 2 + (q - q / 2) ^ 2
  | .binary251 => 7
  | .binary262 => 4
  | .binaryHamming7 => 16
  | .ternaryHamming4 => 9
  | .quaternaryHamming5 => 64
  | .vanLaarhoven6 => 73
  | .vanLaarhoven7 => 186
  | .vanLaarhoven8 => 486
  | .emptySpace _ _ _ => 0
  | .nearDiameter q _ _ => q

/-- Soundness of every `UpperPrimitive` as a `QaryKUpper` certificate. -/
theorem UpperPrimitive.valid (p : UpperPrimitive) : QaryKUpper p.q p.n p.r p.bound := by
  cases p with
  | trivialSpace q n r => exact trivialUpper_valid q n r
  | largeRadius q n r hne hr => exact largeRadiusUpper_valid hne hr
  | constCode q n r hpig => exact constCodeUpper_valid hpig
  | twoBlockCyclic331 q => exact twoBlockCyclic331Upper_valid q
  | binary251 => exact binary251Upper_valid
  | binary262 => exact binary262Upper_valid
  | binaryHamming7 => exact binaryHamming7Upper_valid
  | ternaryHamming4 => exact ternaryHamming4Upper_valid
  | quaternaryHamming5 => exact quaternaryHamming5Upper_valid
  | vanLaarhoven6 => exact vanLaarhoven6Upper_valid
  | vanLaarhoven7 => exact vanLaarhoven7Upper_valid
  | vanLaarhoven8 => exact vanLaarhoven8Upper_valid
  | emptySpace n r hn => exact (qaryKSpec_empty_space hn r).toUpper
  | nearDiameter q n hn => exact radiusNMinusOneUpper_valid hn

/-- Primitive lower-bound certificate sources registered in the database. -/
inductive LowerPrimitive : Type where
  /-- Universal fallback `K_q(n, r) ≥ 0`. -/
  | zeroFallback (q n r : ℕ)
  /-- Sphere-covering bound `K_q(n, r) ≥ ⌈q ^ n / V_q(n, r)⌉`. -/
  | sphereCovering (q n r : ℕ)
  /-- Nonempty-space lower bound `K_q(n, r) ≥ 1` whenever `0 < q ∨ n = 0`. -/
  | largeRadius (q n r : ℕ) (hne : 0 < q ∨ n = 0)
  /-- Zero-radius exact lower bound `K_q(n, 0) ≥ q ^ n`. -/
  | zeroRadius (q n : ℕ)
  /-- Missing-symbol near-diameter lower bound `K_q(n, n - 1) ≥ q` for `1 ≤ n`. -/
  | nearDiameter (q n : ℕ) (hn : 1 ≤ n)
  /-- Binary parity-hole proof witnessing `K_2(5, 1) ≥ 7`. -/
  | binary251ParityHole
  /-- Binary normalized-hole proof witnessing `K_2(6, 2) ≥ 4`. -/
  | binary262NormalizedHole
  /-- Ternary overlap-counting proof witnessing `K_3(3, 1) ≥ 5`. -/
  | ternary331Overlap
  /-- General sparse-slice lower bound for `K_q(3, 1) ≥ L`. -/
  | sparseSlice331 (q L : ℕ) (hq : 0 < q) (hL : ∀ s : ℕ, q * s < L → L ≤ (q - s) ^ 2 + s)

/-- Alphabet size `q` associated with a `LowerPrimitive`. -/
@[expose] def LowerPrimitive.q : LowerPrimitive → ℕ
  | .zeroFallback q _ _ => q
  | .sphereCovering q _ _ => q
  | .largeRadius q _ _ _ => q
  | .zeroRadius q _ => q
  | .nearDiameter q _ _ => q
  | .binary251ParityHole => 2
  | .binary262NormalizedHole => 2
  | .ternary331Overlap => 3
  | .sparseSlice331 q _ _ _ => q

/-- Word length `n` associated with a `LowerPrimitive`. -/
@[expose] def LowerPrimitive.n : LowerPrimitive → ℕ
  | .zeroFallback _ n _ => n
  | .sphereCovering _ n _ => n
  | .largeRadius _ n _ _ => n
  | .zeroRadius _ n => n
  | .nearDiameter _ n _ => n
  | .binary251ParityHole => 5
  | .binary262NormalizedHole => 6
  | .ternary331Overlap => 3
  | .sparseSlice331 _ _ _ _ => 3

/-- Covering radius `r` associated with a `LowerPrimitive`. -/
@[expose] def LowerPrimitive.r : LowerPrimitive → ℕ
  | .zeroFallback _ _ r => r
  | .sphereCovering _ _ r => r
  | .largeRadius _ _ r _ => r
  | .zeroRadius _ _ => 0
  | .nearDiameter _ n _ => n - 1
  | .binary251ParityHole => 1
  | .binary262NormalizedHole => 2
  | .ternary331Overlap => 1
  | .sparseSlice331 _ _ _ _ => 1

/-- Lower bound `L` certified by a `LowerPrimitive`. -/
@[expose] def LowerPrimitive.bound : LowerPrimitive → ℕ
  | .zeroFallback _ _ _ => 0
  | .sphereCovering q n r => sphereLower q n r
  | .largeRadius _ _ _ _ => 1
  | .zeroRadius q n => q ^ n
  | .nearDiameter q _ _ => q
  | .binary251ParityHole => 7
  | .binary262NormalizedHole => 4
  | .ternary331Overlap => 5
  | .sparseSlice331 _ L _ _ => L

/-- Soundness of every `LowerPrimitive` as a `QaryKLower` certificate. -/
theorem LowerPrimitive.valid (p : LowerPrimitive) : QaryKLower p.q p.n p.r p.bound := by
  cases p with
  | zeroFallback q n r => exact zeroLower_valid q n r
  | sphereCovering q n r => exact sphereLower_valid q n r
  | largeRadius q n r hne => exact largeRadiusLower_valid hne
  | zeroRadius q n => exact qaryKLower_zero_radius q n
  | nearDiameter q n hn => exact radiusNMinusOneLower_valid hn
  | binary251ParityHole => exact smallLowerBinary251Lower_valid
  | binary262NormalizedHole => exact smallLowerBinary262Lower_valid
  | ternary331Overlap => exact smallLowerTernary331Lower_valid
  | sparseSlice331 q L hq hL => exact sparseSlice331Lower_valid q L hq hL

end PrimitiveSources

section ProofCarryingTraces

/-- Proof-carrying upper-bound derivation traces indexed by target `(q, n, r, U)` parameters
(Table 4 and Table 7). -/
inductive UpperTrace : ℕ → ℕ → ℕ → ℕ → Type where
  /-- Leaf bound certified by a registered `UpperPrimitive`. -/
  | primitive (p : UpperPrimitive) : UpperTrace p.q p.n p.r p.bound
  /-- Weaken an upper bound `U ≤ k`. -/
  | monoCard {q n r U : ℕ} (k : ℕ) (hk : U ≤ k) (t : UpperTrace q n r U) :
      UpperTrace q n r k
  /-- Enlarge covering radius `r ≤ s`. -/
  | radiusMono {q n r U : ℕ} (s : ℕ) (hrs : r ≤ s) (t : UpperTrace q n r U) :
      UpperTrace q n s U
  /-- Puncture `t'` coordinates from length `n` (`0 < q ∨ n = 0 ∨ t' < n`). -/
  | puncture {q n r U : ℕ} (t' : ℕ) (hq : 0 < q ∨ n = 0 ∨ t' < n)
      (t : UpperTrace q n r U) : UpperTrace q (n - t') r U
  /-- Free lengthening by `t'` coordinates, multiplying upper bound by `q ^ t'`. -/
  | lengthenFreeN {q n r U : ℕ} (t' : ℕ) (t : UpperTrace q n r U) :
      UpperTrace q (n + t') r (q ^ t' * U)
  /-- Dummy lengthening by `t'` coordinates, shifting both length and radius by `t'`. -/
  | lengthenDummyN {q n r U : ℕ} (t' : ℕ) (t : UpperTrace q n r U) :
      UpperTrace q (n + t') (r + t') U
  /-- Alphabet projection from `q` down to `a ≤ q`. -/
  | alphabetProject {q n r U : ℕ} (a : ℕ) (haq : a ≤ q) (t : UpperTrace q n r U) :
      UpperTrace a n r U
  /-- Alphabet expansion from `q` up to `Q ≤ s * q`, scaling the bound by `s ^ n`. -/
  | alphabetExpand {q n r U : ℕ} (s Q : ℕ) (hQ : Q ≤ s * q) (t : UpperTrace q n r U) :
      UpperTrace Q n r (s ^ n * U)
  /-- Direct product of two upper-bound traces over the same alphabet size `q`. -/
  | directProduct {q n₁ n₂ r₁ r₂ U₁ U₂ : ℕ}
      (t₁ : UpperTrace q n₁ r₁ U₁) (t₂ : UpperTrace q n₂ r₂ U₂) :
      UpperTrace q (n₁ + n₂) (r₁ + r₂) (U₁ * U₂)
  /-- Repeated `m`-fold product scaling length and radius by `m` and bound to the `m`-th power. -/
  | repeatedProduct {q n r U : ℕ} (m : ℕ) (t : UpperTrace q n r U) :
      UpperTrace q (m * n) (m * r) (U ^ m)
  /-- Group `n = m * n'` `q`-ary coordinates into `n'` blocks over alphabet `q ^ m`. -/
  | blockGroup {q n r U : ℕ} (m n' : ℕ) (hn : n = m * n') (t : UpperTrace q n r U) :
      UpperTrace (q ^ m) n' r U
  /-- Ungroup `n` blocks over `Q = q₀ ^ m` into `m * n` coordinates of radius `m * r`. -/
  | blockUngroup {Q n r U : ℕ} (q₀ m : ℕ) (hQ : Q = q₀ ^ m) (t : UpperTrace Q n r U) :
      UpperTrace q₀ (m * n) (m * r) U
  /-- Transport a trace across definitional/arithmetic equalities on `(q, n, r, U)`. -/
  | castParams {q₁ n₁ r₁ U₁ q₂ n₂ r₂ U₂ : ℕ} (hq : q₁ = q₂) (hn : n₁ = n₂)
      (hr : r₁ = r₂) (hU : U₁ = U₂) (t : UpperTrace q₁ n₁ r₁ U₁) :
      UpperTrace q₂ n₂ r₂ U₂

/-- Replay theorem for `UpperTrace`: every typed trace yields a verified `QaryKUpper` proof
(Table 4). -/
theorem UpperTrace.valid : ∀ {q n r U : ℕ}, UpperTrace q n r U → QaryKUpper q n r U
  | _, _, _, _, .primitive p => p.valid
  | _, _, _, _, .monoCard _ hk t => t.valid.mono_card hk
  | _, _, _, _, .radiusMono _ hrs t => upper_radius_mono hrs t.valid
  | _, _, _, _, .puncture _ hq t => upper_puncture hq t.valid
  | _, _, _, _, .lengthenFreeN _ t => upper_lengthen_free t.valid
  | _, _, _, _, .lengthenDummyN _ t => upper_lengthen_dummy t.valid
  | _, _, _, _, .alphabetProject _ haq t => upper_alphabet_project haq t.valid
  | _, _, _, _, .alphabetExpand _ _ hQ t => upper_alphabet_expand hQ t.valid
  | _, _, _, _, .directProduct t₁ t₂ => upper_direct_product t₁.valid t₂.valid
  | _, _, _, _, .repeatedProduct m t => upper_repeated_product m t.valid
  | _, _, _, _, .blockGroup _ _ hn t => upper_block_group (hn ▸ t.valid)
  | _, _, _, _, .blockUngroup _ _ hQ t => upper_block_ungroup (hQ ▸ t.valid)
  | _, _, _, _, .castParams hq hn hr hU t => hq ▸ hn ▸ hr ▸ hU ▸ t.valid

/-- Proof-carrying lower-bound derivation traces indexed by target `(q, n, r, L)` parameters
(Table 4 and Table 7). -/
inductive LowerTrace : ℕ → ℕ → ℕ → ℕ → Type where
  /-- Leaf bound certified by a registered `LowerPrimitive`. -/
  | primitive (p : LowerPrimitive) : LowerTrace p.q p.n p.r p.bound
  /-- Weaken a lower bound `k ≤ L`. -/
  | antiCard {q n r L : ℕ} (k : ℕ) (hk : k ≤ L) (t : LowerTrace q n r L) :
      LowerTrace q n r k
  /-- Backward radius monotonicity from `s` down to `r₀ ≤ s`. -/
  | radiusBack {q n s L : ℕ} (r₀ : ℕ) (hrs : r₀ ≤ s) (t : LowerTrace q n s L) :
      LowerTrace q n r₀ L
  /-- Backward puncturing from `n - t'` back up to `n` (`0 < q ∨ n = 0 ∨ t' < n`). -/
  | lengthBack {q m r L : ℕ} (n t' : ℕ) (hm : m = n - t')
      (hq : 0 < q ∨ n = 0 ∨ t' < n) (t : LowerTrace q m r L) : LowerTrace q n r L
  /-- Backward free lengthening from `n₀ + t'` down to `n₀`, dividing by `q ^ t'`. -/
  | lengthenFreeBack {q n r L : ℕ} (n₀ t' : ℕ) (hn : n = n₀ + t')
      (t : LowerTrace q n r L) : LowerTrace q n₀ r (natCeilDiv L (q ^ t'))
  /-- Backward dummy lengthening from `(n₀ + t', r₀ + t')` back to `(n₀, r₀)`. -/
  | lengthenDummyBack {q n r L : ℕ} (n₀ r₀ t' : ℕ) (hn : n = n₀ + t')
      (hr : r = r₀ + t') (t : LowerTrace q n r L) : LowerTrace q n₀ r₀ L
  /-- Backward alphabet projection from `a` up to `Q ≥ a`. -/
  | alphabetProjectBack {a n r L : ℕ} (Q : ℕ) (haQ : a ≤ Q)
      (t : LowerTrace a n r L) : LowerTrace Q n r L
  /-- Backward alphabet expansion from `Q ≤ s * q₀` down to `q₀`, dividing by `s ^ n`. -/
  | alphabetExpandBack {Q n r L : ℕ} (q₀ s : ℕ) (hQ : Q ≤ s * q₀)
      (t : LowerTrace Q n r L) : LowerTrace q₀ n r (natCeilDiv L (s ^ n))
  /-- Backward block grouping from `(q₀ ^ m, n')` back to `(q₀, m * n')`. -/
  | lowerBlockGroup {Q n' r L : ℕ} (q₀ m : ℕ) (hQ : Q = q₀ ^ m)
      (t : LowerTrace Q n' r L) : LowerTrace q₀ (m * n') r L
  /-- Backward block ungrouping from `(q, m * n', m * r')` back to `(q ^ m, n', r')`. -/
  | lowerBlockUngroup {q n r L : ℕ} (m n' r' : ℕ) (hn : n = m * n')
      (hr : r = m * r') (t : LowerTrace q n r L) : LowerTrace (q ^ m) n' r' L
  /-- Transport a trace across definitional/arithmetic equalities on `(q, n, r, L)`. -/
  | castParams {q₁ n₁ r₁ L₁ q₂ n₂ r₂ L₂ : ℕ} (hq : q₁ = q₂) (hn : n₁ = n₂)
      (hr : r₁ = r₂) (hL : L₁ = L₂) (t : LowerTrace q₁ n₁ r₁ L₁) :
      LowerTrace q₂ n₂ r₂ L₂

/-- Replay theorem for `LowerTrace`: every typed trace yields a verified `QaryKLower` proof
(Table 4). -/
theorem LowerTrace.valid : ∀ {q n r L : ℕ}, LowerTrace q n r L → QaryKLower q n r L
  | _, _, _, _, .primitive p => p.valid
  | _, _, _, _, .antiCard _ hk t => t.valid.anti_card hk
  | _, _, _, _, .radiusBack _ hrs t => lower_radius_back hrs t.valid
  | _, _, _, _, .lengthBack _ _ hm hq t => lower_length_back hq (hm ▸ t.valid)
  | _, _, _, _, .lengthenFreeBack _ _ hn t => lower_lengthen_free (hn ▸ t.valid)
  | _, _, _, _, .lengthenDummyBack _ _ _ hn hr t => lower_lengthen_dummy (hn ▸ hr ▸ t.valid)
  | _, _, _, _, .alphabetProjectBack _ haQ t => lower_alphabet_project haQ t.valid
  | _, _, _, _, .alphabetExpandBack _ _ hQ t => lower_alphabet_expand hQ t.valid
  | _, _, _, _, .lowerBlockGroup _ _ hQ t => lower_block_group (hQ ▸ t.valid)
  | _, _, _, _, .lowerBlockUngroup _ _ _ hn hr t => lower_block_ungroup (hn ▸ hr ▸ t.valid)
  | _, _, _, _, .castParams hq hn hr hL t => hq ▸ hn ▸ hr ▸ hL ▸ t.valid

end ProofCarryingTraces

section DatabaseInterface

/-- A proof-carrying database entry for `(q, n, r)` storing lower and upper bounds, their
derivation traces, and replayed `QaryKLower` / `QaryKUpper` proof objects (Section 9.1, Table 4).
-/
structure BestBounds (q n r : ℕ) : Type where
  /-- Certified lower bound on `K_q(n, r)`. -/
  lower : ℕ
  /-- Certified upper bound on `K_q(n, r)`. -/
  upper : ℕ
  /-- Derivation trace witnessing `QaryKLower q n r lower`. -/
  lowerTrace : LowerTrace q n r lower
  /-- Derivation trace witnessing `QaryKUpper q n r upper`. -/
  upperTrace : UpperTrace q n r upper
  /-- Replayed lower-bound certificate `QaryKLower q n r lower`. -/
  lower_proof : QaryKLower q n r lower
  /-- Replayed upper-bound certificate `QaryKUpper q n r upper`. -/
  upper_proof : QaryKUpper q n r upper

/-- Construct a `BestBounds q n r` entry directly by replaying a pair of typed traces. -/
def BestBounds.ofTraces {q n r lower upper : ℕ} (lt : LowerTrace q n r lower)
    (ut : UpperTrace q n r upper) : BestBounds q n r where
  lower := lower
  upper := upper
  lowerTrace := lt
  upperTrace := ut
  lower_proof := lt.valid
  upper_proof := ut.valid

/-- Definitional lower bound of `BestBounds.ofTraces`. -/
@[simp]
theorem BestBounds.ofTraces_lower {q n r lower upper : ℕ}
    (lt : LowerTrace q n r lower) (ut : UpperTrace q n r upper) :
    (BestBounds.ofTraces lt ut).lower = lower := by
  rfl

/-- Definitional upper bound of `BestBounds.ofTraces`. -/
@[simp]
theorem BestBounds.ofTraces_upper {q n r lower upper : ℕ}
    (lt : LowerTrace q n r lower) (ut : UpperTrace q n r upper) :
    (BestBounds.ofTraces lt ut).upper = upper := by
  rfl

/-- Internal mathematical consistency `b.lower ≤ b.upper` proved via `qaryKLower_le_qaryKUpper`
(Section 9.6, Table 4). -/
theorem BestBounds.consistent {q n r : ℕ} (b : BestBounds q n r) : b.lower ≤ b.upper :=
  qaryKLower_le_qaryKUpper b.lower_proof b.upper_proof

/-- Whenever lower and upper bounds in a `BestBounds` record coincide, they yield an exact
`QaryKSpec` certificate. -/
theorem BestBounds.exact {q n r : ℕ} (b : BestBounds q n r) (heq : b.lower = b.upper) :
    QaryKSpec q n r b.lower :=
  QaryKSpec.ofUpperLower (heq ▸ b.upper_proof) b.lower_proof

/-- Canonical `TauCeti.minCoveringCard` interval certified by a `BestBounds` entry for `1 ≤ q`. -/
theorem BestBounds.minCoveringCard_mem {q n r : ℕ} (hq : 1 ≤ q) (b : BestBounds q n r) :
    b.lower ≤ TauCeti.minCoveringCard q n r ∧ TauCeti.minCoveringCard q n r ≤ b.upper :=
  ⟨(qaryKLower_iff_le_minCoveringCard hq n r b.lower).mp b.lower_proof,
   (qaryKUpper_iff_minCoveringCard_le hq n r b.upper).mp b.upper_proof⟩

end DatabaseInterface

section CertifiedEntries

private def entry231 : BestBounds 2 3 1 :=
  BestBounds.ofTraces (lower := 2) (upper := 2)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 2 3 1)))
    (.primitive (.constCode 2 3 1 (by decide)))

private def entry251 : BestBounds 2 5 1 :=
  BestBounds.ofTraces (.primitive .binary251ParityHole) (.primitive .binary251)

private def entry262 : BestBounds 2 6 2 :=
  BestBounds.ofTraces (.primitive .binary262NormalizedHole) (.primitive .binary262)

private def entry271 : BestBounds 2 7 1 :=
  BestBounds.ofTraces (lower := 16) (upper := 16)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 2 7 1)))
    (.primitive .binaryHamming7)

private def entry331 : BestBounds 3 3 1 :=
  BestBounds.ofTraces (lower := 5) (upper := 5)
    (.primitive .ternary331Overlap)
    (.castParams rfl rfl rfl (by dsimp [UpperPrimitive.bound]) (.primitive (.twoBlockCyclic331 3)))

private def entry341 : BestBounds 3 4 1 :=
  BestBounds.ofTraces (lower := 9) (upper := 9)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 3 4 1)))
    (.primitive .ternaryHamming4)

private def entry431 : BestBounds 4 3 1 :=
  BestBounds.ofTraces (lower := 8) (upper := 8)
    (.primitive (.sparseSlice331 4 8 (by decide) (fun s hs ↦ by
      have : s ≤ 1 := by omega
      interval_cases s <;> decide)))
    (.castParams rfl rfl rfl (by dsimp [UpperPrimitive.bound]) (.primitive (.twoBlockCyclic331 4)))

private def entry451 : BestBounds 4 5 1 :=
  BestBounds.ofTraces (lower := 64) (upper := 64)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 4 5 1)))
    (.primitive .quaternaryHamming5)

private def entry531 : BestBounds 5 3 1 :=
  BestBounds.ofTraces (lower := 10) (upper := 13)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 5 3 1)))
    (.castParams rfl rfl rfl (by dsimp [UpperPrimitive.bound]) (.primitive (.twoBlockCyclic331 5)))

private def entry641 : BestBounds 6 4 1 :=
  BestBounds.ofTraces (lower := 62) (upper := 108)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 6 4 1)))
    (.castParams rfl rfl rfl (by dsimp [UpperPrimitive.q, UpperPrimitive.bound])
      (.lengthenFreeN 1 (.primitive (.twoBlockCyclic331 6))))

private def entry931 : BestBounds 9 3 1 :=
  BestBounds.ofTraces (lower := 36) (upper := 41)
    (.primitive (.sparseSlice331 9 36 (by decide) (fun s hs ↦ by
      have : s ≤ 3 := by omega
      interval_cases s <;> decide)))
    (.castParams rfl rfl rfl (by dsimp [UpperPrimitive.bound]) (.primitive (.twoBlockCyclic331 9)))

private def entry351 : BestBounds 3 5 1 :=
  BestBounds.ofTraces (lower := 23) (upper := 73)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 3 5 1)))
    (.castParams rfl rfl rfl rfl (.puncture 1 (Or.inl (by decide)) (.primitive .vanLaarhoven6)))

private def entry361 : BestBounds 3 6 1 :=
  BestBounds.ofTraces (lower := 57) (upper := 73)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 3 6 1)))
    (.primitive .vanLaarhoven6)

private def entry371 : BestBounds 3 7 1 :=
  BestBounds.ofTraces (lower := 146) (upper := 186)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 3 7 1)))
    (.primitive .vanLaarhoven7)

private def entry381 : BestBounds 3 8 1 :=
  BestBounds.ofTraces (lower := 386) (upper := 486)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 3 8 1)))
    (.primitive .vanLaarhoven8)

private def entry391 : BestBounds 3 9 1 :=
  BestBounds.ofTraces (lower := 1036) (upper := 1458)
    (.castParams rfl rfl rfl
      (by dsimp [LowerPrimitive.bound]; rw [sphereLower_one_radius, natCeilDiv_def]; norm_num)
      (.primitive (.sphereCovering 3 9 1)))
    (.castParams rfl rfl rfl (by dsimp [UpperPrimitive.q, UpperPrimitive.bound])
      (.lengthenFreeN 1 (.primitive .vanLaarhoven8)))

private def entryDefault (q n r : ℕ) : BestBounds q n r :=
  if h0 : q = 0 ∧ 0 < n then
    BestBounds.ofTraces
      (.castParams h0.1.symm rfl rfl rfl (.primitive (.zeroFallback 0 n r)))
      (.castParams h0.1.symm rfl rfl rfl (.primitive (.emptySpace n r h0.2)))
  else if hr : n ≤ r then
    have hne : 0 < q ∨ n = 0 := by omega
    BestBounds.ofTraces
      (.primitive (.largeRadius q n r hne))
      (.primitive (.largeRadius q n r hne hr))
  else if hr0 : r = 0 then
    BestBounds.ofTraces
      (.castParams rfl rfl hr0.symm rfl (.primitive (.zeroRadius q n)))
      (.castParams rfl rfl hr0.symm rfl (.primitive (.trivialSpace q n 0)))
  else if hnd : 1 ≤ n ∧ r = n - 1 then
    BestBounds.ofTraces
      (.castParams rfl rfl hnd.2.symm rfl (.primitive (.nearDiameter q n hnd.1)))
      (.castParams rfl rfl hnd.2.symm rfl (.primitive (.nearDiameter q n hnd.1)))
  else if h31 : n = 3 ∧ r = 1 then
    BestBounds.ofTraces
      (.primitive (.sphereCovering q n r))
      (.castParams rfl h31.1.symm h31.2.symm rfl (.primitive (.twoBlockCyclic331 q)))
  else
    BestBounds.ofTraces
      (.primitive (.sphereCovering q n r))
      (.primitive (.trivialSpace q n r))

/-- Public proof-carrying database query returning a certified `BestBounds q n r` record for any
parameter triple `(q, n, r)` (Table 4, Table 5, and Section 9.6). -/
def bestBounds (q n r : ℕ) : BestBounds q n r :=
  match q, n, r with
  | 2, 3, 1 => entry231
  | 2, 5, 1 => entry251
  | 2, 6, 2 => entry262
  | 2, 7, 1 => entry271
  | 3, 3, 1 => entry331
  | 3, 4, 1 => entry341
  | 4, 3, 1 => entry431
  | 4, 5, 1 => entry451
  | 5, 3, 1 => entry531
  | 6, 4, 1 => entry641
  | 9, 3, 1 => entry931
  | 3, 5, 1 => entry351
  | 3, 6, 1 => entry361
  | 3, 7, 1 => entry371
  | 3, 8, 1 => entry381
  | 3, 9, 1 => entry391
  | q, n, r => entryDefault q n r

/-- Public database consistency theorem: for every `(q, n, r)`, `(bestBounds q n r).lower ≤
(bestBounds q n r).upper` (Section 9.6, Table 4). -/
theorem bestBounds_consistent (q n r : ℕ) :
    (bestBounds q n r).lower ≤ (bestBounds q n r).upper :=
  (bestBounds q n r).consistent

/-- Whenever a database entry satisfies `lower = upper`, `bestBounds q n r` yields an exact
`QaryKSpec` certificate. -/
theorem bestBounds_exact {q n r : ℕ} (heq : (bestBounds q n r).lower = (bestBounds q n r).upper) :
    QaryKSpec q n r (bestBounds q n r).lower :=
  (bestBounds q n r).exact heq

/-- Canonical `TauCeti.minCoveringCard` interval derived from `bestBounds q n r` when `1 ≤ q`. -/
theorem bestBounds_minCoveringCard_mem {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    (bestBounds q n r).lower ≤ TauCeti.minCoveringCard q n r ∧
      TauCeti.minCoveringCard q n r ≤ (bestBounds q n r).upper :=
  (bestBounds q n r).minCoveringCard_mem hq

end CertifiedEntries

section DatabaseValidation

/-- Exact Table 5 (`tab:selected-db-certificates`) query checks on `bestBounds`. -/
theorem bestBounds_table5_values :
    (bestBounds 2 3 1).lower = 2 ∧ (bestBounds 2 3 1).upper = 2 ∧
    (bestBounds 2 5 1).lower = 7 ∧ (bestBounds 2 5 1).upper = 7 ∧
    (bestBounds 2 6 2).lower = 4 ∧ (bestBounds 2 6 2).upper = 4 ∧
    (bestBounds 2 7 1).lower = 16 ∧ (bestBounds 2 7 1).upper = 16 ∧
    (bestBounds 3 3 1).lower = 5 ∧ (bestBounds 3 3 1).upper = 5 ∧
    (bestBounds 3 4 1).lower = 9 ∧ (bestBounds 3 4 1).upper = 9 ∧
    (bestBounds 4 3 1).lower = 8 ∧ (bestBounds 4 3 1).upper = 8 ∧
    (bestBounds 4 5 1).lower = 64 ∧ (bestBounds 4 5 1).upper = 64 ∧
    (bestBounds 5 3 1).lower = 10 ∧ (bestBounds 5 3 1).upper = 13 ∧
    (bestBounds 6 4 1).lower = 62 ∧ (bestBounds 6 4 1).upper = 108 ∧
    (bestBounds 9 3 1).lower = 36 ∧ (bestBounds 9 3 1).upper = 41 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Certified van Laarhoven database bounds and derived punctured/lengthened entries
(Section 9.3, Table 7). -/
theorem bestBounds_vanLaarhoven_values :
    (bestBounds 3 5 1).lower = 23 ∧ (bestBounds 3 5 1).upper = 73 ∧
    (bestBounds 3 6 1).lower = 57 ∧ (bestBounds 3 6 1).upper = 73 ∧
    (bestBounds 3 7 1).lower = 146 ∧ (bestBounds 3 7 1).upper = 186 ∧
    (bestBounds 3 8 1).lower = 386 ∧ (bestBounds 3 8 1).upper = 486 ∧
    (bestBounds 3 9 1).lower = 1036 ∧ (bestBounds 3 9 1).upper = 1458 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Demonstration of `UpperTrace.lengthenDummyN` replay on the van Laarhoven `n = 8` seed:
`K_3(9, 2) ≤ 486` via trace replay (Table 7). -/
def vanLaarhoven9Radius2Trace : UpperTrace 3 9 2 486 :=
  .lengthenDummyN 1 (.primitive .vanLaarhoven8)

/-- Trace replay of `vanLaarhoven9Radius2Trace` gives `QaryKUpper 3 9 2 486`. -/
theorem vanLaarhoven9Radius2Upper_valid : QaryKUpper 3 9 2 486 :=
  vanLaarhoven9Radius2Trace.valid

/-- Demonstration of `UpperTrace.alphabetExpand` replay: expanding `K_3(6, 1) ≤ 73` to `Q = 5`
with `s = 2` (`5 ≤ 2 * 3`) yields `K_5(6, 1) ≤ 4672` (Table 7). -/
def alphabetExpandExampleTrace : UpperTrace 5 6 1 (2 ^ 6 * 73) :=
  .alphabetExpand 2 5 (by decide) (.primitive .vanLaarhoven6)

/-- Trace replay of `alphabetExpandExampleTrace` yields `QaryKUpper 5 6 1 4672`. -/
theorem alphabetExpandExample_valid : QaryKUpper 5 6 1 4672 := by
  simpa using alphabetExpandExampleTrace.valid

/-- Demonstration of `LowerTrace.radiusBack` and `LowerTrace.lowerBlockGroup` replay:
transporting `K_9(3, 1) ≥ 36` down to `K_3(6, 0) ≥ 36` (Table 7). -/
def blockGroupRadiusBackTrace : LowerTrace 3 6 0 36 :=
  .radiusBack 0 (Nat.zero_le _) (.lowerBlockGroup 3 2 rfl
    (.primitive (.sparseSlice331 9 36 (by decide) (fun s hs ↦ by
      have : s ≤ 3 := by omega
      interval_cases s <;> decide))))

/-- Trace replay of `blockGroupRadiusBackTrace` yields `QaryKLower 3 6 0 36`. -/
theorem blockGroupRadiusBack_valid : QaryKLower 3 6 0 36 :=
  blockGroupRadiusBackTrace.valid

/-- Demonstration of `LowerTrace.lengthBack` replay: lifting the binary parity-hole lower bound
`K_2(5, 1) ≥ 7` backward to `K_2(6, 1) ≥ 7` (Table 7). -/
def lengthBackExampleTrace : LowerTrace 2 6 1 7 :=
  .lengthBack 6 1 rfl (Or.inl (by decide)) (.primitive .binary251ParityHole)

/-- Trace replay of `lengthBackExampleTrace` yields `QaryKLower 2 6 1 7`. -/
theorem lengthBackExample_valid : QaryKLower 2 6 1 7 :=
  lengthBackExampleTrace.valid

end DatabaseValidation

end Papers.arxiv_2606_09600
