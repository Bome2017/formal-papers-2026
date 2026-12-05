module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Masters, "Computations of
   $\tilde{A}_2$ Bruhat intervals via shadows", arXiv:2607.21054,
   https://arxiv.org/abs/2607.21054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21054.Coordinates
public import Papers.arxiv_2607_21054.WordsToCoords
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compiled Source Discrepancies and Sharp Repairs for `Shadows.tex`

Formalizes counterexamples and sharp repairs for the four compiled mathematical errata in
`Shadows.tex` (`arXiv:2607.21054`) under standard Lean axioms:

1. **Section 3.1 negative-`n` coordinate words (`Shadows.tex:453, 457-464`)**: displays
   `δ₂(-n) δ_{1-n}(m)` and `δ₂(-n) γ_{2-n}(-m)` instead of `δ₂(-n) δ_{n+1}(m)` and
   `δ₂(-n) γ_{n+2}(-m)` (and prose lines 453, 457-458 write `δ₂(n) δ_{2-n}(m)` and
   `δ₂(n) γ_{-n}(m)`).
2. **Section 4.1 Lemma `cover` proof (`Shadows.tex:1020, 1027, 1031`)**: Case 2 omits `+ 1` on
   `ν`, Case 5 omits `+ 2` on `ν`, and Case 7 omits the minus sign on `m` and `- 1 + ε_m` in
   the `δ`-length.
3. **Section 5.1 Lemma `betatunnels` proof (`Shadows.tex:1080`)**: writes `δ₂(n) s_{1-n} =
   δ₂(n+1)` instead of `δ₂(n) s_{2-n} = δ₂(n+1)`.
4. **Section 6.2 Proposition `numchannels` (`Shadows.tex:1534-1535`)**: for `m = 0` and odd `n`
   (misprinted "even"), writes `2^(2), 4^(3), ..., (n-3)^(3), (n+1)^(1)`, omitting `(n-1)^(3)`.
-/

public section

namespace Papers.arxiv_2607_21054

/-! ### Computable mirrors and `evalCoords` -/

private theorem zmod3_cases_all (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private def stepEvenComp (n m : ℤ) (k : ZMod 3) : ℤ × ℤ :=
  let j : ℤ := (m + 2 * n) % 6
  let kv : ℕ := k.val
  if j = 0 then (if kv = 0 then (n + 2, m - 1) else if kv = 1 then (n, m + 1) else (n, m - 1))
  else if j = 1 then
    (if kv = 0 then (n, m + 1) else if kv = 1 then (n, m - 1) else (n - 2, m + 1))
  else if j = 2 then
    (if kv = 0 then (n, m - 1) else if kv = 1 then (n + 2, m - 1) else (n, m + 1))
  else if j = 3 then
    (if kv = 0 then (n - 2, m + 1) else if kv = 1 then (n, m + 1) else (n, m - 1))
  else if j = 4 then
    (if kv = 0 then (n, m + 1) else if kv = 1 then (n, m - 1) else (n + 2, m - 1))
  else (if kv = 0 then (n, m - 1) else if kv = 1 then (n - 2, m + 1) else (n, m + 1))

private theorem zmod6_intCast_eq_iff (a : ℤ) (c : ℕ) (hc : c < 6) :
    ((a : ZMod 6) = (c : ZMod 6)) ↔ a % 6 = (c : ℤ) := by
  have hdiv : a = 6 * (a / 6) + a % 6 := by omega
  have hcast : (a : ZMod 6) = ((a % 6 : ℤ) : ZMod 6) := by
    conv_lhs => rw [hdiv]
    push_cast; rw [show (6 : ZMod 6) = 0 by decide, zero_mul, zero_add]
  rw [hcast]
  set r := a % 6
  have hr0 : 0 ≤ r := Int.emod_nonneg a (by decide)
  have hr6 : r < 6 := Int.emod_lt_of_pos a (by decide)
  interval_cases r <;> interval_cases c <;> decide

private theorem stepEvenComp_eq (n m : ℤ) (k : ZMod 3) :
    stepEvenComp n m k = coordStepEven n m k := by
  rw [stepEvenComp, coordStepEven_def]
  have hk0 : k = 0 ↔ k.val = 0 := by
    rcases zmod3_cases_all k with rfl | rfl | rfl <;>
      constructor <;> intro h <;> first | rfl | exact absurd h (by decide)
  have hk1 : k = 1 ↔ k.val = 1 := by
    rcases zmod3_cases_all k with rfl | rfl | rfl <;>
      constructor <;> intro h <;> first | rfl | exact absurd h (by decide)
  have hj0 : ((m + 2 * n : ℤ) : ZMod 6) = 0 ↔ (m + 2 * n) % 6 = 0 := by
    simpa using zmod6_intCast_eq_iff (m + 2 * n) 0 (by decide)
  have hj1 : ((m + 2 * n : ℤ) : ZMod 6) = 1 ↔ (m + 2 * n) % 6 = 1 := by
    simpa using zmod6_intCast_eq_iff (m + 2 * n) 1 (by decide)
  have hj2 : ((m + 2 * n : ℤ) : ZMod 6) = 2 ↔ (m + 2 * n) % 6 = 2 := by
    simpa using zmod6_intCast_eq_iff (m + 2 * n) 2 (by decide)
  have hj3 : ((m + 2 * n : ℤ) : ZMod 6) = 3 ↔ (m + 2 * n) % 6 = 3 := by
    simpa using zmod6_intCast_eq_iff (m + 2 * n) 3 (by decide)
  have hj4 : ((m + 2 * n : ℤ) : ZMod 6) = 4 ↔ (m + 2 * n) % 6 = 4 := by
    simpa using zmod6_intCast_eq_iff (m + 2 * n) 4 (by decide)
  dsimp only
  simp only [hj0, hj1, hj2, hj3, hj4, hk0, hk1]

private def evalCoordsComp (ω : List (ZMod 3)) : ℤ × ℤ :=
  ω.foldl (fun p k ↦ stepEvenComp p.1 p.2 k) (0, 0)

private def gammaWordComp : ZMod 3 → ℕ → List (ZMod 3)
  | _, 0 => []
  | i, n + 1 => i :: gammaWordComp (i + 1) n

private theorem gammaWordComp_eq (i : ZMod 3) : ∀ n : ℕ, gammaWordComp i n = gammaWord i n
  | 0 => (gammaWord_zero i).symm
  | n + 1 => by simp only [gammaWordComp, gammaWord_succ, gammaWordComp_eq (i + 1) n]

private def deltaWordComp : ZMod 3 → ℕ → List (ZMod 3)
  | _, 0 => []
  | j, m + 1 => j :: deltaWordComp (j - 1) m

private theorem deltaWordComp_eq (j : ZMod 3) : ∀ m : ℕ, deltaWordComp j m = deltaWord j m
  | 0 => (deltaWord_zero j).symm
  | m + 1 => by simp only [deltaWordComp, deltaWord_succ, deltaWordComp_eq (j - 1) m]

private def normalFormWordComp (i : ZMod 3) (ν μ : ℕ) : List (ZMod 3) :=
  gammaWordComp i ν ++ deltaWordComp (i + ν + 1) μ

private theorem normalFormWordComp_eq (i : ZMod 3) (ν μ : ℕ) :
    normalFormWordComp i ν μ = normalFormWord i ν μ := by
  simp only [normalFormWordComp, normalFormWord_def, gammaWordComp_eq, deltaWordComp_eq]

private def epsParityComp (k : ℤ) : ℤ :=
  if k % 2 = 0 then 0 else 1

private theorem epsParityComp_eq (k : ℤ) : epsParityComp k = epsParity k := by
  simp only [epsParityComp, epsParity_def, Int.even_iff]

private def coordEvenWordComp (n m : ℤ) : List (ZMod 3) :=
  if 0 ≤ n then
    if 0 ≤ m then gammaWordComp 0 n.toNat ++ deltaWordComp ((n : ZMod 3) + 1) m.toNat
    else gammaWordComp 0 n.toNat ++ gammaWordComp ((n : ZMod 3) + 2) (-m).toNat
  else
    if 0 ≤ m then deltaWordComp 2 (-n).toNat ++ deltaWordComp ((n : ZMod 3) + 1) m.toNat
    else deltaWordComp 2 (-n).toNat ++ gammaWordComp ((n : ZMod 3) + 2) (-m).toNat

private theorem coordEvenWordComp_eq (n m : ℤ) : coordEvenWordComp n m = coordEvenWord n m := by
  simp only [coordEvenWordComp, coordEvenWord_def, gammaWordComp_eq, deltaWordComp_eq]

private def maxDecPrefixLenComp : List (ZMod 3) → ℕ
  | [] => 0 | [_] => 1 | a :: b :: t => if b = a - 1 then maxDecPrefixLenComp (b :: t) + 1 else 1

private theorem maxDecPrefixLenComp_eq : ∀ ω : List (ZMod 3),
    maxDecPrefixLenComp ω = maxDecPrefixLen ω
  | [] => maxDecPrefixLen_nil.symm
  | [a] => (maxDecPrefixLen_singleton a).symm
  | a :: b :: t => by
    simp only [maxDecPrefixLenComp, maxDecPrefixLen_cons_cons, maxDecPrefixLenComp_eq (b :: t)]

private def maxIncPrefixLenComp : List (ZMod 3) → ℕ
  | [] => 0 | [_] => 1 | a :: b :: t => if b = a + 1 then maxIncPrefixLenComp (b :: t) + 1 else 1

private theorem maxIncPrefixLenComp_eq : ∀ ω : List (ZMod 3),
    maxIncPrefixLenComp ω = maxIncPrefixLen ω
  | [] => maxIncPrefixLen_nil.symm
  | [a] => (maxIncPrefixLen_singleton a).symm
  | a :: b :: t => by
    simp only [maxIncPrefixLenComp, maxIncPrefixLen_cons_cons, maxIncPrefixLenComp_eq (b :: t)]

private def greedyBlocksAuxComp : ℕ → Bool → List (ZMod 3) → List ℕ
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, isInc, a :: t =>
    let d := if isInc then maxIncPrefixLenComp (a :: t) else maxDecPrefixLenComp (a :: t)
    d :: greedyBlocksAuxComp fuel (!isInc) ((a :: t).drop d)

private theorem greedyBlocksAuxComp_eq : ∀ (fuel : ℕ) (isInc : Bool) (ω : List (ZMod 3)),
    ω.length ≤ fuel → greedyBlocksAuxComp fuel isInc ω = greedyBlocks isInc ω
  | fuel, isInc, [], _ => by
    cases fuel <;> simp only [greedyBlocksAuxComp, greedyBlocks_nil]
  | 0, _, a :: t, hlen => by simp at hlen
  | fuel + 1, isInc, a :: t, hlen => by
    rw [greedyBlocksAuxComp, greedyBlocks_cons]
    have hd : (if isInc then maxIncPrefixLenComp (a :: t) else maxDecPrefixLenComp (a :: t)) =
        (if isInc then maxIncPrefixLen (a :: t) else maxDecPrefixLen (a :: t)) := by
      simp only [maxIncPrefixLenComp_eq, maxDecPrefixLenComp_eq]
    have hpos : 0 < (if isInc then maxIncPrefixLen (a :: t) else maxDecPrefixLen (a :: t)) := by
      cases isInc <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact maxDecPrefixLen_pos a t
      · exact maxIncPrefixLen_pos a t
    rw [hd]
    congr 1
    have hlen' : ((a :: t).drop (if isInc then maxIncPrefixLen (a :: t)
        else maxDecPrefixLen (a :: t))).length ≤ fuel := by
      simp only [List.length_drop, List.length_cons] at hlen ⊢
      omega
    exact greedyBlocksAuxComp_eq fuel (!isInc) _ hlen'

private def incBlockSumComp (isInc : Bool) : List ℕ → ℕ
  | [] => 0 | n :: rest => (if isInc then n else 0) + incBlockSumComp (!isInc) rest

private theorem incBlockSumComp_eq (isInc : Bool) : ∀ bs : List ℕ,
    incBlockSumComp isInc bs = incBlockSum isInc bs
  | [] => (incBlockSum_nil isInc).symm
  | n :: rest => by
    simp only [incBlockSumComp, incBlockSum_cons, incBlockSumComp_eq (!isInc) rest]

private def endsInOddIncComp (isInc : Bool) : List ℕ → Bool
  | [] => false | [n] => isInc && (n % 2 == 1)
  | _ :: b :: rest => endsInOddIncComp (!isInc) (b :: rest)

private theorem endsInOddIncComp_eq (isInc : Bool) : ∀ bs : List ℕ,
    endsInOddIncComp isInc bs = endsInOddInc isInc bs
  | [] => (endsInOddInc_nil isInc).symm
  | [n] => (endsInOddInc_singleton isInc n).symm
  | a :: b :: rest => by
    simp only [endsInOddIncComp, endsInOddInc_cons_cons, endsInOddIncComp_eq (!isInc) (b :: rest)]

private def wordsToCoordsComp (ω : List (ZMod 3)) : ℤ × ℤ :=
  match ω with
  | [] => (0, 0)
  | a :: t =>
    let d := maxDecPrefixLenComp (a :: t)
    let startDec := decide (d % 2 = 0 ∧ d < (a :: t).length)
    let j := if startDec then a - 1 else a
    let bs := greedyBlocksAuxComp (a :: t).length (!startDec) (a :: t)
    let u : ℕ := incBlockSumComp (!startDec) bs
    let oddEnd := endsInOddIncComp (!startDec) bs
    let xy : ℤ × ℤ :=
      if oddEnd then ((u : ℤ) + 1, ((a :: t).length : ℤ) - u - 1)
      else ((u : ℤ), ((a :: t).length : ℤ) - u)
    let eps : ℤ := if xy.2 % 2 = 0 then 0 else 1
    if j = 0 then if xy.1 % 2 = 0 then (xy.1, xy.2) else (xy.1 + xy.2 + 1 - eps, -xy.2 - 1)
    else if j = 1 then
      if xy.1 % 2 = 0 then (-xy.1 - xy.2 + eps, xy.1 - eps) else (1 - xy.1, xy.1 + xy.2)
    else if xy.1 % 2 = 0 then (xy.2 + eps, -xy.1 - xy.2) else (-xy.2 - eps, -xy.1 + eps)

private theorem wordsToCoordsComp_eq : ∀ ω : List (ZMod 3),
    wordsToCoordsComp ω = wordsToCoords ω
  | [] => by simp only [wordsToCoordsComp, wordsToCoords_nil]
  | a :: t => by
    have hsd : decide (maxDecPrefixLenComp (a :: t) % 2 = 0 ∧
        maxDecPrefixLenComp (a :: t) < (a :: t).length) = wordStartsDec (a :: t) := by
      simp only [maxDecPrefixLenComp_eq, wordStartsDec_cons, Nat.even_iff]
    have hwr : wordRegion (a :: t) = some (if wordStartsDec (a :: t) then a - 1 else a) := by
      rw [wordRegion_cons, wordStartsDec_cons]
      by_cases h : Even (maxDecPrefixLen (a :: t)) ∧
          maxDecPrefixLen (a :: t) < (a :: t).length <;>
        simp [h] <;> split_ifs <;> rfl
    have hbs : greedyBlocksAuxComp (a :: t).length (!wordStartsDec (a :: t)) (a :: t) =
        greedyBlocks (!wordStartsDec (a :: t)) (a :: t) :=
      greedyBlocksAuxComp_eq _ _ _ le_rfl
    have hinc : incBlockSumComp (!wordStartsDec (a :: t))
        (greedyBlocksAuxComp (a :: t).length (!wordStartsDec (a :: t)) (a :: t)) =
        wordIncCount (a :: t) := by
      rw [hbs, incBlockSumComp_eq, wordIncCount_def, decIncBlocks_def, incDecBlocks_def]
      cases wordStartsDec (a :: t) <;> rfl
    have hodd : endsInOddIncComp (!wordStartsDec (a :: t))
        (greedyBlocksAuxComp (a :: t).length (!wordStartsDec (a :: t)) (a :: t)) =
        wordEndsOddInc (a :: t) := by
      rw [hbs, endsInOddIncComp_eq, wordEndsOddInc_def, decIncBlocks_def, incDecBlocks_def]
      cases wordStartsDec (a :: t) <;> rfl
    simp only [wordsToCoordsComp, wordsToCoords_def, hsd, hwr, hinc, hodd]
    simp only [← wordXY_def, ← applyRegionFormula_def]

/-- Computable evaluator mapping a generator word `ω : List (ZMod 3)` to the unique even
coordinates `(n, m)` of `cs.wordProd ω`. -/
def evalCoords (ω : List (ZMod 3)) : ℤ × ℤ :=
  ω.foldl (fun p k ↦ coordStepEven p.1 p.2 k) (0, 0)

theorem evalCoords_def (ω : List (ZMod 3)) :
    evalCoords ω = ω.foldl (fun p k ↦ coordStepEven p.1 p.2 k) (0, 0) := by rfl

@[simp]
theorem evalCoords_nil : evalCoords [] = (0, 0) := by rfl

private theorem evalCoordsComp_eq (ω : List (ZMod 3)) : evalCoordsComp ω = evalCoords ω := by
  simp only [evalCoordsComp, evalCoords_def, stepEvenComp_eq]

private theorem foldl_coordStepEven_spec : ∀ (ω : List (ZMod 3)) (p : ℤ × ℤ), Even p.1 →
    let q := ω.foldl (fun r k ↦ coordStepEven r.1 r.2 k) p
    Even q.1 ∧ coordEven p.1 p.2 * cs.wordProd ω = coordEven q.1 q.2
  | [], p, hp => ⟨hp, by simp [cs.wordProd_nil]⟩
  | k :: t, p, hp => by
    simp only [List.foldl_cons, cs.wordProd_cons, ← s_def]
    have hstep : Even (coordStepEven p.1 p.2 k).1 := coordStepEven_even hp p.2 k
    have ih := foldl_coordStepEven_spec t (coordStepEven p.1 p.2 k) hstep
    rw [← mul_assoc, coordEven_mul_s hp p.2 k]
    exact ih

/-- The first coordinate of `evalCoords ω` is always even. -/
theorem even_evalCoords_fst (ω : List (ZMod 3)) : Even (evalCoords ω).1 :=
  (foldl_coordStepEven_spec ω (0, 0) ⟨0, rfl⟩).1

/-- Every word `ω : List (ZMod 3)` evaluates to `coordEven (evalCoords ω).1 (evalCoords ω).2`. -/
theorem wordProd_eq_coordEven_evalCoords (ω : List (ZMod 3)) :
    cs.wordProd ω = coordEven (evalCoords ω).1 (evalCoords ω).2 := by
  have h := (foldl_coordStepEven_spec ω (0, 0) ⟨0, rfl⟩).2
  rwa [coordEven_zero_zero, one_mul] at h

private theorem wordProd_ne_coordEven_of_evalCoords_ne {ω : List (ZMod 3)} {n m : ℤ}
    (hn : Even n) (h : evalCoords ω ≠ (n, m)) : cs.wordProd ω ≠ coordEven n m := by
  intro heq
  rw [wordProd_eq_coordEven_evalCoords] at heq
  exact h (coordEven_injOn (even_evalCoords_fst ω) hn heq)

private theorem wordProd_eq_coordEven_of_evalCoords_eq {ω : List (ZMod 3)} {n m : ℤ}
    (h : evalCoords ω = (n, m)) : cs.wordProd ω = coordEven n m := by
  rw [wordProd_eq_coordEven_evalCoords, h]

private theorem wordProd_ne_of_evalCoords_ne {ω₁ ω₂ : List (ZMod 3)}
    (h : evalCoords ω₁ ≠ evalCoords ω₂) : cs.wordProd ω₁ ≠ cs.wordProd ω₂ := by
  intro heq
  rw [wordProd_eq_coordEven_evalCoords ω₁, wordProd_eq_coordEven_evalCoords ω₂] at heq
  exact h (coordEven_injOn (even_evalCoords_fst ω₁) (even_evalCoords_fst ω₂) heq)

private theorem not_isReduced_of_evalCoords_eq {ω ω' : List (ZMod 3)}
    (heq : evalCoords ω = evalCoords ω') (hlen : ω'.length < ω.length) : ¬cs.IsReduced ω := by
  intro hred
  have hprod : cs.wordProd ω = cs.wordProd ω' := by
    rw [wordProd_eq_coordEven_evalCoords ω, wordProd_eq_coordEven_evalCoords ω', heq]
  have hlen' : cs.length (cs.wordProd ω) ≤ ω'.length := by
    rw [hprod]; exact cs.length_wordProd_le ω'
  have hred' := hred.eq
  omega

private theorem isReduced_of_length_eq_three {ω : List (ZMod 3)} (hlen : ω.length = 3)
    (h0 : evalCoords ω ≠ (0, 0))
    (h1 : ∀ a : ZMod 3, evalCoords [a] ≠ evalCoords ω)
    (h2 : ∀ a b : ZMod 3, evalCoords [a, b] ≠ evalCoords ω) : cs.IsReduced ω := by
  rw [CoxeterSystem.IsReduced, hlen]
  refine le_antisymm (cs.length_wordProd_le ω |>.trans_eq hlen) ?_
  by_contra hlt
  obtain ⟨ω', hred', hprod'⟩ := cs.exists_isReduced (cs.wordProd ω)
  have hlen' : ω'.length < 3 := by rw [← hred'.eq, ← hprod']; omega
  have hev : evalCoords ω' = evalCoords ω := by
    apply coordEven_injOn (even_evalCoords_fst ω') (even_evalCoords_fst ω)
    have h1' := (wordProd_eq_coordEven_evalCoords ω').symm
    have h2' := wordProd_eq_coordEven_evalCoords ω
    exact h1'.trans (hprod'.symm.trans h2')
  rcases ω' with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · exact h0 (by simpa using hev.symm)
  · exact h1 a hev
  · exact h2 a b hev
  · simp only [List.length_cons] at hlen'; omega

/-! ### 1. Section 3.1 negative-`n` formula errata (`Shadows.tex:453, 457-464`) -/

/-- Literal coordinate-word formula printed in `Shadows.tex:459-464`, differing from
`coordEvenWord` for `n < 0` (`1 - n` vs `n + 1`, and `2 - n` vs `n + 2`). -/
def printedCoordEvenWord (n m : ℤ) : List (ZMod 3) :=
  if 0 ≤ n then
    if 0 ≤ m then gammaWord 0 n.toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat
    else gammaWord 0 n.toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat
  else
    if 0 ≤ m then deltaWord 2 (-n).toNat ++ deltaWord (1 - (n : ZMod 3)) m.toNat
    else deltaWord 2 (-n).toNat ++ gammaWord (2 - (n : ZMod 3)) (-m).toNat

theorem printedCoordEvenWord_def (n m : ℤ) : printedCoordEvenWord n m =
    if 0 ≤ n then
      if 0 ≤ m then gammaWord 0 n.toNat ++ deltaWord ((n : ZMod 3) + 1) m.toNat
      else gammaWord 0 n.toNat ++ gammaWord ((n : ZMod 3) + 2) (-m).toNat
    else
      if 0 ≤ m then deltaWord 2 (-n).toNat ++ deltaWord (1 - (n : ZMod 3)) m.toNat
      else deltaWord 2 (-n).toNat ++ gammaWord (2 - (n : ZMod 3)) (-m).toNat := by rfl

private def printedCoordEvenWordComp (n m : ℤ) : List (ZMod 3) :=
  if 0 ≤ n then
    if 0 ≤ m then gammaWordComp 0 n.toNat ++ deltaWordComp ((n : ZMod 3) + 1) m.toNat
    else gammaWordComp 0 n.toNat ++ gammaWordComp ((n : ZMod 3) + 2) (-m).toNat
  else
    if 0 ≤ m then deltaWordComp 2 (-n).toNat ++ deltaWordComp (1 - (n : ZMod 3)) m.toNat
    else deltaWordComp 2 (-n).toNat ++ gammaWordComp (2 - (n : ZMod 3)) (-m).toNat

private theorem printedCoordEvenWordComp_eq (n m : ℤ) :
    printedCoordEvenWordComp n m = printedCoordEvenWord n m := by
  simp only [printedCoordEvenWordComp, printedCoordEvenWord_def, gammaWordComp_eq,
    deltaWordComp_eq]

/-- Prose formula `δ₂(|n|) δ_{2-n}(m)` from `Shadows.tex:453` for `n < 0, m ≥ 0` (using
`(-n).toNat` for the length so only the `2 - n` vs `n + 1` index error is isolated). -/
def printedCoordEvenNegNonnegProse (n m : ℤ) : List (ZMod 3) :=
  deltaWord 2 (-n).toNat ++ deltaWord (2 - (n : ZMod 3)) m.toNat

theorem printedCoordEvenNegNonnegProse_def (n m : ℤ) :
    printedCoordEvenNegNonnegProse n m =
      deltaWord 2 (-n).toNat ++ deltaWord (2 - (n : ZMod 3)) m.toNat := by rfl

/-- Prose formula `δ₂(|n|) γ_{-n}(|m|)` from `Shadows.tex:457-458` for `n < 0, m < 0` (using
`(-n).toNat, (-m).toNat` so only the `-n` vs `n + 2` index error is isolated). -/
def printedCoordEvenNegNegProse (n m : ℤ) : List (ZMod 3) :=
  deltaWord 2 (-n).toNat ++ gammaWord (-(n : ZMod 3)) (-m).toNat

theorem printedCoordEvenNegNegProse_def (n m : ℤ) :
    printedCoordEvenNegNegProse n m =
      deltaWord 2 (-n).toNat ++ gammaWord (-(n : ZMod 3)) (-m).toNat := by rfl

/-- Counterexamples to `Shadows.tex:461` (`n < 0, m ≥ 0`): at `(-2, 1)`, `(-4, 1)`, and `(-4, 2)`,
`printedCoordEvenWord` does not represent `coordEven n m` (for `(-4, 1)` it is also unreduced;
for `(-2, 1)` and `(-4, 2)` `wordsToCoords` also fails to return `(n, m)`). -/
theorem erratum_coordEvenWord_neg_nonneg_neg2_1 :
    (cs.wordProd (printedCoordEvenWord (-2) 1) ≠ coordEven (-2) 1 ∧
      wordsToCoords (printedCoordEvenWord (-2) 1) ≠ (-2, 1)) ∧
    (cs.wordProd (printedCoordEvenWord (-4) 1) ≠ coordEven (-4) 1 ∧
      ¬cs.IsReduced (printedCoordEvenWord (-4) 1)) ∧
    (cs.wordProd (printedCoordEvenWord (-4) 2) ≠ coordEven (-4) 2 ∧
      wordsToCoords (printedCoordEvenWord (-4) 2) ≠ (-4, 2)) := by
  simp only [← printedCoordEvenWordComp_eq, ← wordsToCoordsComp_eq]
  refine ⟨⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨-1, rfl⟩ ?_, by decide⟩,
    ⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨-2, rfl⟩ ?_,
      not_isReduced_of_evalCoords_eq (ω' := [2, 1, 0]) ?_ (by decide)⟩,
    ⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨-2, rfl⟩ ?_, by decide⟩⟩
  all_goals simp only [← evalCoordsComp_eq]; decide

/-- Counterexamples to `Shadows.tex:463` (`n < 0, m < 0`): at `(-2, -1)` and `(-2, -2)`,
`printedCoordEvenWord` is unreduced, fails `coordEven n m`, and fails `wordsToCoords`. -/
theorem erratum_coordEvenWord_neg_neg_neg2_neg1 :
    (cs.wordProd (printedCoordEvenWord (-2) (-1)) ≠ coordEven (-2) (-1) ∧
      wordsToCoords (printedCoordEvenWord (-2) (-1)) ≠ (-2, -1) ∧
      ¬cs.IsReduced (printedCoordEvenWord (-2) (-1))) ∧
    (cs.wordProd (printedCoordEvenWord (-2) (-2)) ≠ coordEven (-2) (-2) ∧
      wordsToCoords (printedCoordEvenWord (-2) (-2)) ≠ (-2, -2) ∧
      ¬cs.IsReduced (printedCoordEvenWord (-2) (-2))) := by
  simp only [← printedCoordEvenWordComp_eq, ← wordsToCoordsComp_eq]
  refine ⟨⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨-1, rfl⟩ ?_, by decide,
      not_isReduced_of_evalCoords_eq (ω' := [2]) ?_ (by decide)⟩,
    ⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨-1, rfl⟩ ?_, by decide,
      not_isReduced_of_evalCoords_eq (ω' := []) ?_ (by decide)⟩⟩
  all_goals simp only [← evalCoordsComp_eq]; decide

/-- Counterexamples to prose formulas `Shadows.tex:453` (`δ₂(n)δ_{2-n}(m)`) and `457-458`
(`δ₂(n)γ_{-n}(m)`), even after interpreting negative lengths via `(-·).toNat`. -/
theorem erratum_coordEvenWord_prose_453_457 :
    (cs.wordProd (printedCoordEvenNegNonnegProse (-2) 1) ≠ coordEven (-2) 1 ∧
      ¬cs.IsReduced (printedCoordEvenNegNonnegProse (-2) 1)) ∧
    (cs.wordProd (printedCoordEvenNegNonnegProse (-2) 2) ≠ coordEven (-2) 2 ∧
      wordsToCoords (printedCoordEvenNegNonnegProse (-2) 2) ≠ (-2, 2)) ∧
    (cs.wordProd (printedCoordEvenNegNegProse (-2) (-1)) ≠ coordEven (-2) (-1) ∧
      wordsToCoords (printedCoordEvenNegNegProse (-2) (-1)) ≠ (-2, -1)) := by
  simp only [printedCoordEvenNegNonnegProse_def, printedCoordEvenNegNegProse_def,
    ← deltaWordComp_eq, ← gammaWordComp_eq, ← wordsToCoordsComp_eq]
  refine ⟨⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨-1, rfl⟩ ?_,
      not_isReduced_of_evalCoords_eq (ω' := [2]) ?_ (by decide)⟩,
    ⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨-1, rfl⟩ ?_, by decide⟩,
    ⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨-1, rfl⟩ ?_, by decide⟩⟩
  all_goals simp only [← evalCoordsComp_eq]; decide

/-- Sharp repair characterization for `Shadows.tex:459-464`: `1 - n = n + 1` and `2 - n = n + 2`
hold in `ZMod 3` iff `(n : ZMod 3) = 0`. -/
theorem zmod3_printed_sub_eq_add_iff (n : ℤ) :
    (1 - (n : ZMod 3) = (n : ZMod 3) + 1 ↔ (n : ZMod 3) = 0) ∧
    (2 - (n : ZMod 3) = (n : ZMod 3) + 2 ↔ (n : ZMod 3) = 0) := by
  rcases zmod3_cases_all (n : ZMod 3) with h | h | h <;> rw [h] <;> constructor <;> decide

theorem printedCoordEvenWord_eq_coordEvenWord_of_nonneg {n : ℤ} (hn : 0 ≤ n) (m : ℤ) :
    printedCoordEvenWord n m = coordEvenWord n m := by
  simp only [printedCoordEvenWord_def, coordEvenWord_def, hn, ↓reduceIte]

theorem printedCoordEvenWord_eq_coordEvenWord_of_zmod3_zero {n : ℤ} (hn : (n : ZMod 3) = 0)
    (m : ℤ) : printedCoordEvenWord n m = coordEvenWord n m := by
  have h1 : 1 - (n : ZMod 3) = (n : ZMod 3) + 1 := (zmod3_printed_sub_eq_add_iff n).1.mpr hn
  have h2 : 2 - (n : ZMod 3) = (n : ZMod 3) + 2 := (zmod3_printed_sub_eq_add_iff n).2.mpr hn
  simp only [printedCoordEvenWord_def, coordEvenWord_def, h1, h2]

/-- Verification of the repaired `coordEvenWord` on `(-2, 1)`, `(-4, 1)`, and `(-2, -1)`. -/
theorem coordEvenWord_neg_repairs :
    (cs.IsReduced (coordEvenWord (-2) 1) ∧ wordsToCoords (coordEvenWord (-2) 1) = (-2, 1) ∧
      evalCoords (coordEvenWord (-2) 1) = (-2, 1)) ∧
    (wordsToCoords (coordEvenWord (-4) 1) = (-4, 1) ∧
      evalCoords (coordEvenWord (-4) 1) = (-4, 1)) ∧
    (cs.IsReduced (coordEvenWord (-2) (-1)) ∧
      wordsToCoords (coordEvenWord (-2) (-1)) = (-2, -1) ∧
      evalCoords (coordEvenWord (-2) (-1)) = (-2, -1)) := by
  simp only [← coordEvenWordComp_eq, ← wordsToCoordsComp_eq, ← evalCoordsComp_eq]
  refine ⟨⟨?_, by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨?_, by decide, by decide⟩⟩
  · refine isReduced_of_length_eq_three (by decide) ?_ ?_ ?_
    all_goals simp only [← evalCoordsComp_eq]; decide
  · refine isReduced_of_length_eq_three (by decide) ?_ ?_ ?_
    all_goals simp only [← evalCoordsComp_eq]; decide

/-! ### 2. Section 4.1 Lemma `cover` proof errata (`Shadows.tex:1020, 1027, 1031`) -/

/-- Literal normal-form candidate printed in `Shadows.tex:1020` (Case 2 of Lemma `cover`),
omitting `+ 1` on the subscript of `δ`. -/
def printedCoverCase2Word (n m : ℤ) : List (ZMod 3) :=
  gammaWord 0 (n + m - epsParity m + 1).toNat ++
    deltaWord ((n + m - epsParity m + 1 : ℤ) : ZMod 3) (-m - 1).toNat

theorem printedCoverCase2Word_def (n m : ℤ) : printedCoverCase2Word n m =
    gammaWord 0 (n + m - epsParity m + 1).toNat ++
      deltaWord ((n + m - epsParity m + 1 : ℤ) : ZMod 3) (-m - 1).toNat := by rfl

/-- Literal normal-form candidate printed in `Shadows.tex:1027` (Case 5 of Lemma `cover`),
omitting `+ 2` on the subscript of `δ`. -/
def printedCoverCase5Word (n m : ℤ) : List (ZMod 3) :=
  gammaWord 1 (1 - n).toNat ++ deltaWord ((1 - n : ℤ) : ZMod 3) (m + n - 1).toNat

theorem printedCoverCase5Word_def (n m : ℤ) : printedCoverCase5Word n m =
    gammaWord 1 (1 - n).toNat ++ deltaWord ((1 - n : ℤ) : ZMod 3) (m + n - 1).toNat := by rfl

/-- Literal normal-form candidate printed in `Shadows.tex:1031` (Case 7 of Lemma `cover`),
omitting the minus sign on `m` in the subscript of `δ` and `- 1 + ε_m` in the length of `δ`. -/
def printedCoverCase7Word (n m : ℤ) : List (ZMod 3) :=
  gammaWord 2 (-m + 1 - epsParity m).toNat ++
    deltaWord ((m + 1 - epsParity m : ℤ) : ZMod 3) (-n).toNat

theorem printedCoverCase7Word_def (n m : ℤ) : printedCoverCase7Word n m =
    gammaWord 2 (-m + 1 - epsParity m).toNat ++
      deltaWord ((m + 1 - epsParity m : ℤ) : ZMod 3) (-n).toNat := by rfl

private theorem barycenter0_coords_err :
    barycenter0.1.ofLp 0 = 1 / 3 ∧ barycenter0.1.ofLp 1 = 0 ∧ barycenter0.1.ofLp 2 = -1 / 3 := by
  have hnf := (inner_barycenter_normalFormWord_zero 0 0).1 (by decide)
  simp only [normalFormWord_def, gammaWord_zero, deltaWord_zero, List.nil_append, cs.wordProd_nil,
    barycenter_one, Nat.cast_zero, zero_div, zero_add, show Even (0 : ℕ) by decide,
    ↓reduceIte] at hnf
  have := inner_rootBeta barycenter0; have := inner_rootAlphaBeta barycenter0
  have := E_sum_coords barycenter0; exact ⟨by linarith, by linarith, by linarith⟩

private noncomputable def rot120Err (x : E) : E :=
  vecE (x.1.ofLp 1 + 1 / 3) (x.1.ofLp 2 + 1 / 3) (x.1.ofLp 0 - 2 / 3) (by
    have := E_sum_coords x; linarith)

private theorem rot120Err_s (i : ZMod 3) (x : E) :
    rot120Err ((toAffineWeyl (s i)).1 x) = (toAffineWeyl (s (i + 1))).1 (rot120Err x) := by
  have h01 : (0 : ZMod 3) + 1 = 1 := by decide
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  rcases zmod3_cases_all i with rfl | rfl | rfl
  · rw [h01]; apply E_ext <;>
      simp [rot120Err, toAffineWeyl_s0, toAffineWeyl_s1,
        affineRefl_rootAlphaBeta_coord, affineRefl_rootBeta_coord] <;> ring
  · rw [h11]; apply E_ext <;>
      simp [rot120Err, toAffineWeyl_s1, toAffineWeyl_s2,
        affineRefl_rootBeta_coord, affineRefl_rootAlpha_coord]
  · rw [h21]; apply E_ext <;>
      simp [rot120Err, toAffineWeyl_s2, toAffineWeyl_s0,
        affineRefl_rootAlpha_coord, affineRefl_rootAlphaBeta_coord] <;> ring

private theorem barycenter_shiftAut_one_err (w : W) :
    barycenter (shiftAut 1 w) = rot120Err (barycenter w) := by
  refine cs.simple_induction_left
    (p := fun x ↦ barycenter (shiftAut 1 x) = rot120Err (barycenter x)) w ?_ ?_
  · have hb := barycenter0_coords_err
    rw [map_one, barycenter_one]
    apply E_ext <;> simp only [rot120Err, vecE_coord0, vecE_coord1, vecE_coord2] <;> linarith
  · intro x i ih
    rw [← s_def, map_mul, shiftAut_simple, barycenter_mul, barycenter_mul, ih, rot120Err_s]

private theorem shiftAut_normalFormWord (i : ZMod 3) (ν μ : ℕ) :
    cs.wordProd (normalFormWord i ν μ) = shiftAut i (cs.wordProd (normalFormWord 0 ν μ)) := by
  rw [shiftAut_wordProd, normalFormWord_def, normalFormWord_def, List.map_append,
    map_add_gammaWord, map_add_deltaWord]
  simp only [zero_add]
  rw [add_assoc, add_comm i ((ν : ZMod 3) + 1)]

private theorem shiftAut_two_eq (w : W) : shiftAut 2 w = shiftAut 1 (shiftAut 1 w) := by
  have h : (shiftAut 2 : W →* W) = (shiftAut 1 : W →* W).comp (shiftAut 1 : W →* W) := by
    apply cs.ext_simple; intro k
    have h11 : (1 : ZMod 3) + 1 = 2 := by decide
    simp [← s_def, add_assoc, h11]
  exact DFunLike.congr_fun h w

private theorem eq_of_inner_alphaBeta_beta {x y : E}
    (hab : inner ℝ x rootAlphaBeta = inner ℝ y rootAlphaBeta)
    (hb : inner ℝ x rootBeta = inner ℝ y rootBeta) : x = y := by
  rw [inner_rootAlphaBeta, inner_rootAlphaBeta] at hab
  rw [inner_rootBeta, inner_rootBeta] at hb
  have hx := E_sum_coords x
  have hy := E_sum_coords y
  exact E_ext (by linarith) (by linarith) (by linarith)

/-- Sharp repair for Case 2 of Lemma `cover`: for all even `n > 0` and `-n ≤ m < 0`,
`γ₀(n + m - ε_m + 1) δ_{n + m - ε_m + 2}(-m - 1)` represents `coordEven n m`. -/
theorem cover_case2_repaired {n m : ℤ} (hn : Even n) (hn0 : 0 < n) (hmn : -n ≤ m) (hm0 : m < 0) :
    cs.wordProd (normalFormWord 0 (n + m - epsParity m + 1).toNat (-m - 1).toNat) =
      coordEven n m := by
  set ν := (n + m - epsParity m + 1).toNat
  set μ := (-m - 1).toNat
  have hν_nonneg : 0 ≤ n + m - epsParity m + 1 := by
    by_cases hm : Even m
    · rw [epsParity_def]; simp only [hm, ↓reduceIte]; omega
    · have hnm : m ≠ -n := by intro h; rw [h] at hm; exact hm hn.neg
      rw [epsParity_def]; simp only [hm, ↓reduceIte]; omega
  have hνZ : (ν : ℤ) = n + m - epsParity m + 1 := Int.toNat_of_nonneg hν_nonneg
  have hμZ : (μ : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
  have hν_odd : Odd ν := by
    rw [← Int.odd_natCast, hνZ]
    obtain ⟨k, rfl⟩ := hn
    by_cases hm : Even m
    · rw [epsParity_def]; simp only [hm, ↓reduceIte]
      obtain ⟨l, hl⟩ := hm; exact ⟨k + l, by omega⟩
    · obtain ⟨l, hl⟩ := Int.not_even_iff_odd.mp hm
      rw [epsParity_def]; simp only [hm, ↓reduceIte]
      exact ⟨k + l, by omega⟩
  have hev_μ : Even μ ↔ ¬Even m := by
    rw [← Int.even_natCast, hμZ, show (-m - 1 : ℤ) = -m + (-1) by ring, Int.even_add]
    simp [show ¬Even (-1 : ℤ) by decide]
  have hnf := (inner_barycenter_normalFormWord_zero ν μ).2 hν_odd
  have hc := inner_barycenter_coordEven hn m
  apply barycenter_injective; apply eq_of_inner_alphaBeta_beta
  · have hsum : (ν : ℝ) + μ = n - epsParity m := by exact_mod_cast (by omega : (ν : ℤ) + μ = _)
    by_cases hm : Even m
    · have hμ_odd : ¬Even μ := by rwa [hev_μ, not_not]
      have heps : (epsParity m : ℝ) = 0 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_odd, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.1, hc.1, hsum, heps]
    · have hμ_ev : Even μ := hev_μ.mpr hm
      have heps : (epsParity m : ℝ) = 1 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_ev, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.1, hc.1, hsum, heps]
  · have hm_eq : (μ : ℝ) + 1 = -m := by exact_mod_cast (by omega : (μ : ℤ) + 1 = -m)
    by_cases hm : Even m
    · have hμ_odd : ¬Even μ := by rwa [hev_μ, not_not]
      have heps : (epsParity m : ℝ) = 0 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_odd, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.2, hc.2.1, hm_eq, heps]
    · have hμ_ev : Even μ := hev_μ.mpr hm
      have heps : (epsParity m : ℝ) = 1 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_ev, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.2, hc.2.1, hm_eq, heps]

/-- Counterexample and sharp repair for Case 2 of Lemma `cover` (`Shadows.tex:1020`) at
`n = 2, m = -2`. -/
theorem erratum_cover_case2 :
    (cs.wordProd (printedCoverCase2Word 2 (-2)) ≠ coordEven 2 (-2) ∧
      wordsToCoords (printedCoverCase2Word 2 (-2)) ≠ (2, -2)) ∧
    let w := normalFormWord 0 (2 + (-2) - epsParity (-2) + 1).toNat (-(-2) - 1).toNat
    cs.wordProd w = coordEven 2 (-2) ∧ wordsToCoords w = (2, -2) := by
  simp only [printedCoverCase2Word_def, ← epsParityComp_eq, ← gammaWordComp_eq,
    ← deltaWordComp_eq, ← normalFormWordComp_eq, ← wordsToCoordsComp_eq]
  refine ⟨⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨1, rfl⟩ ?_, by decide⟩,
    wordProd_eq_coordEven_of_evalCoords_eq ?_, by decide⟩
  all_goals simp only [← evalCoordsComp_eq]; decide

/-- Sharp repair for Case 5 of Lemma `cover`: for all even `n ≤ 0` and `m > -n`,
`γ₁(1 - n) δ_{3 - n}(m + n - 1) = normalFormWord 1 (1 - n) (m + n - 1)` represents
`coordEven n m`. -/
theorem cover_case5_repaired {n m : ℤ} (hn : Even n) (hn0 : n ≤ 0) (hmn : -n < m) :
    cs.wordProd (normalFormWord 1 (1 - n).toNat (m + n - 1).toNat) = coordEven n m := by
  set ν := (1 - n).toNat
  set μ := (m + n - 1).toNat
  have hνZ : (ν : ℤ) = 1 - n := Int.toNat_of_nonneg (by omega)
  have hμZ : (μ : ℤ) = m + n - 1 := Int.toNat_of_nonneg (by omega)
  have hν_odd : Odd ν := by
    rw [← Int.odd_natCast, hνZ]; obtain ⟨k, rfl⟩ := hn; exact ⟨-k, by ring⟩
  have hev_μ : Even μ ↔ ¬Even m := by
    rw [← Int.even_natCast, hμZ, show m + n - 1 = m + (n + (-1)) by ring, Int.even_add]
    have hodd : ¬Even (n + (-1)) := by
      rw [Int.even_add]; simp [hn, show ¬Even (-1 : ℤ) by decide]
    simp [hodd]
  have hnf := (inner_barycenter_normalFormWord_zero ν μ).2 hν_odd
  have hc := inner_barycenter_coordEven hn m
  set b := barycenter (cs.wordProd (normalFormWord 0 ν μ))
  have hrot_ab : inner ℝ (rot120Err b) rootAlphaBeta =
      1 - (inner ℝ b rootAlphaBeta - inner ℝ b rootBeta) := by
    simp only [rot120Err, inner_rootAlphaBeta, inner_rootBeta, vecE_coord0, vecE_coord2]; ring
  have hrot_b : inner ℝ (rot120Err b) rootBeta = 1 - inner ℝ b rootAlphaBeta := by
    simp only [rot120Err, inner_rootAlphaBeta, inner_rootBeta, vecE_coord1, vecE_coord2]; ring
  apply barycenter_injective; apply eq_of_inner_alphaBeta_beta
  · rw [shiftAut_normalFormWord, barycenter_shiftAut_one_err, hrot_ab]
    have h1 : (ν : ℝ) + μ = m := by exact_mod_cast (by omega : (ν : ℤ) + μ = m)
    have h2 : (μ : ℝ) + 1 = m + n := by exact_mod_cast (by omega : (μ : ℤ) + 1 = m + n)
    by_cases hm : Even m
    · have hμ_odd : ¬Even μ := by rwa [hev_μ, not_not]
      have heps : (epsParity m : ℝ) = 0 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_odd, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.1, hnf.2, hc.1, h1, h2, heps]
    · have hμ_ev : Even μ := hev_μ.mpr hm
      have heps : (epsParity m : ℝ) = 1 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_ev, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.1, hnf.2, hc.1, h1, h2, heps]
  · rw [shiftAut_normalFormWord, barycenter_shiftAut_one_err, hrot_b]
    have h1 : (ν : ℝ) + μ = m := by exact_mod_cast (by omega : (ν : ℤ) + μ = m)
    by_cases hm : Even m
    · have hμ_odd : ¬Even μ := by rwa [hev_μ, not_not]
      have heps : (epsParity m : ℝ) = 0 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_odd, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.1, hc.2.1, h1, heps]
    · have hμ_ev : Even μ := hev_μ.mpr hm
      have heps : (epsParity m : ℝ) = 1 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_ev, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.1, hc.2.1, h1, heps]

/-- Counterexamples and sharp repairs for Case 5 of Lemma `cover` (`Shadows.tex:1027`) at
`(0, 2)` and `(-6, 8)`: both printed words are unreduced and fail to represent `coordEven n m`.
-/
theorem erratum_cover_case5 :
    (¬cs.IsReduced (printedCoverCase5Word 0 2) ∧
      cs.wordProd (printedCoverCase5Word 0 2) ≠ coordEven 0 2) ∧
    (¬cs.IsReduced (printedCoverCase5Word (-6) 8) ∧
      cs.wordProd (printedCoverCase5Word (-6) 8) ≠ coordEven (-6) 8) ∧
    (let w1 := normalFormWord 1 (1 - (0 : ℤ)).toNat (2 + 0 - (1 : ℤ)).toNat
      let w2 := normalFormWord 1 (1 - (-6 : ℤ)).toNat (8 + (-6) - 1).toNat
      cs.wordProd w1 = coordEven 0 2 ∧ wordsToCoords w1 = (0, 2) ∧
      cs.wordProd w2 = coordEven (-6) 8 ∧ wordsToCoords w2 = (-6, 8)) := by
  simp only [printedCoverCase5Word_def, ← gammaWordComp_eq, ← deltaWordComp_eq,
    ← normalFormWordComp_eq, ← wordsToCoordsComp_eq]
  refine ⟨⟨not_isReduced_of_evalCoords_eq (ω' := []) ?_ (by decide),
      wordProd_ne_coordEven_of_evalCoords_ne ⟨0, rfl⟩ ?_⟩,
    ⟨not_isReduced_of_evalCoords_eq (ω' := [1, 2, 0, 1, 2, 0]) ?_ (by decide),
      wordProd_ne_coordEven_of_evalCoords_ne ⟨-3, rfl⟩ ?_⟩,
    wordProd_eq_coordEven_of_evalCoords_eq ?_, by decide,
    wordProd_eq_coordEven_of_evalCoords_eq ?_, by decide⟩
  all_goals simp only [← evalCoordsComp_eq]; decide

/-- Sharp repair for Case 7 of Lemma `cover`: for all even `n < 0` and `m ≤ 0`,
`γ₂(-m + 1 - ε_m) δ_{-m + 1 - ε_m}(-n - 1 + ε_m)` represents `coordEven n m`. -/
theorem cover_case7_repaired {n m : ℤ} (hn : Even n) (hn0 : n < 0) (hm0 : m ≤ 0) :
    cs.wordProd (normalFormWord 2 (-m + 1 - epsParity m).toNat
      (-n - 1 + epsParity m).toNat) = coordEven n m := by
  set ν := (-m + 1 - epsParity m).toNat
  set μ := (-n - 1 + epsParity m).toNat
  have heps_01 := epsParity_zero_or_one m
  have hνZ : (ν : ℤ) = -m + 1 - epsParity m :=
    Int.toNat_of_nonneg (by rcases heps_01 with h | h <;> rw [h] <;> omega)
  have hμZ : (μ : ℤ) = -n - 1 + epsParity m := by
    have hn2 : n ≤ -2 := by obtain ⟨k, rfl⟩ := hn; omega
    exact Int.toNat_of_nonneg (by rcases heps_01 with h | h <;> rw [h] <;> omega)
  have hν_odd : Odd ν := by
    rw [← Int.odd_natCast, hνZ]
    by_cases hm : Even m
    · rw [epsParity_def]; simp only [hm, ↓reduceIte]; obtain ⟨l, rfl⟩ := hm; exact ⟨-l, by ring⟩
    · obtain ⟨l, hl⟩ := Int.not_even_iff_odd.mp hm
      rw [epsParity_def]; simp only [hm, ↓reduceIte]; exact ⟨-l - 1, by omega⟩
  have hev_μ : Even μ ↔ ¬Even m := by
    rw [← Int.even_natCast, hμZ]
    by_cases hm : Even m
    · rw [epsParity_def]; simp only [hm, ↓reduceIte, not_true_eq_false, iff_false]
      obtain ⟨k, rfl⟩ := hn; rw [show -(k + k) - 1 + 0 = 2 * (-k - 1) + 1 by ring]
      exact Int.not_even_iff_odd.mpr ⟨-k - 1, rfl⟩
    · rw [epsParity_def]; simp only [hm, ↓reduceIte, not_false_eq_true, iff_true]
      obtain ⟨k, rfl⟩ := hn; exact ⟨-k, by ring⟩
  have hnf := (inner_barycenter_normalFormWord_zero ν μ).2 hν_odd
  have hc := inner_barycenter_coordEven hn m
  set b := barycenter (cs.wordProd (normalFormWord 0 ν μ))
  have hrot2_ab : inner ℝ (rot120Err (rot120Err b)) rootAlphaBeta =
      1 - inner ℝ b rootBeta := by
    simp only [rot120Err, inner_rootAlphaBeta, inner_rootBeta, vecE_coord0, vecE_coord1,
      vecE_coord2]; ring
  have hrot2_b : inner ℝ (rot120Err (rot120Err b)) rootBeta =
      inner ℝ b rootAlphaBeta - inner ℝ b rootBeta := by
    simp only [rot120Err, inner_rootAlphaBeta, inner_rootBeta, vecE_coord0, vecE_coord1,
      vecE_coord2]; ring
  apply barycenter_injective; apply eq_of_inner_alphaBeta_beta
  · rw [shiftAut_normalFormWord, shiftAut_two_eq, barycenter_shiftAut_one_err,
      barycenter_shiftAut_one_err, hrot2_ab]
    have h1 : (μ : ℝ) + 1 = -n + epsParity m := by exact_mod_cast (by omega : (μ : ℤ) + 1 = _)
    by_cases hm : Even m
    · have hμ_odd : ¬Even μ := by rwa [hev_μ, not_not]
      have heps : (epsParity m : ℝ) = 0 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_odd, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.2, hc.1, h1, heps]
    · have hμ_ev : Even μ := hev_μ.mpr hm
      have heps : (epsParity m : ℝ) = 1 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_ev, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.2, hc.1, h1, heps]
  · rw [shiftAut_normalFormWord, shiftAut_two_eq, barycenter_shiftAut_one_err,
      barycenter_shiftAut_one_err, hrot2_b]
    have h1 : (ν : ℝ) + μ = -m - n := by exact_mod_cast (by omega : (ν : ℤ) + μ = _)
    have h2 : (μ : ℝ) + 1 = -n + epsParity m := by exact_mod_cast (by omega : (μ : ℤ) + 1 = _)
    by_cases hm : Even m
    · have hμ_odd : ¬Even μ := by rwa [hev_μ, not_not]
      have heps : (epsParity m : ℝ) = 0 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_odd, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.1, hnf.2, hc.2.1, h1, h2, heps]
    · have hμ_ev : Even μ := hev_μ.mpr hm
      have heps : (epsParity m : ℝ) = 1 := by exact_mod_cast (by simp [epsParity_def, hm])
      simp only [hμ_ev, ↓reduceIte] at hnf; push_cast at hnf
      linarith [hnf.1, hnf.2, hc.2.1, h1, h2, heps]

/-- Counterexamples and sharp repairs for Case 7 of Lemma `cover` (`Shadows.tex:1031`) at
`(-2, 0)` and `(-8, -8)`. -/
theorem erratum_cover_case7 :
    (cs.wordProd (printedCoverCase7Word (-2) 0) ≠ coordEven (-2) 0 ∧
      wordsToCoords (printedCoverCase7Word (-2) 0) ≠ (-2, 0)) ∧
    (cs.wordProd (printedCoverCase7Word (-8) (-8)) ≠ coordEven (-8) (-8) ∧
      wordsToCoords (printedCoverCase7Word (-8) (-8)) ≠ (-8, -8)) ∧
    (let w1 := normalFormWord 2 (-0 + 1 - epsParity 0).toNat (-(-2) - 1 + epsParity 0).toNat
      let w2 := normalFormWord 2 (-(-8) + 1 - epsParity (-8)).toNat
        (-(-8) - 1 + epsParity (-8)).toNat
      cs.wordProd w1 = coordEven (-2) 0 ∧ wordsToCoords w1 = (-2, 0) ∧
      cs.wordProd w2 = coordEven (-8) (-8) ∧ wordsToCoords w2 = (-8, -8)) := by
  simp only [printedCoverCase7Word_def, ← epsParityComp_eq, ← gammaWordComp_eq,
    ← deltaWordComp_eq, ← normalFormWordComp_eq, ← wordsToCoordsComp_eq]
  refine ⟨⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨-1, rfl⟩ ?_, by decide⟩,
    ⟨wordProd_ne_coordEven_of_evalCoords_ne ⟨-4, rfl⟩ ?_, by decide⟩,
    wordProd_eq_coordEven_of_evalCoords_eq ?_, by decide,
    wordProd_eq_coordEven_of_evalCoords_eq ?_, by decide⟩
  all_goals simp only [← evalCoordsComp_eq]; decide

/-! ### 3. Section 5.1 Lemma `betatunnels` proof erratum (`Shadows.tex:1080`) -/

/-- Counterexample at `n = 1` to `δ₂(n) s_{1-n} = δ₂(n+1)` printed in `Shadows.tex:1080`. -/
theorem erratum_betatunnels_1 :
    deltaWord 2 1 ++ [1 - (1 : ZMod 3)] ≠ deltaWord 2 2 ∧
    cs.wordProd (deltaWord 2 1 ++ [1 - (1 : ZMod 3)]) ≠ cs.wordProd (deltaWord 2 2) := by
  rw [← deltaWordComp_eq, ← deltaWordComp_eq]
  refine ⟨by decide, wordProd_ne_of_evalCoords_ne ?_⟩
  simp only [← evalCoordsComp_eq]; decide

/-- Sharp repair for `Shadows.tex:1080`: `δ₂(n) s_{2-n} = δ₂(n+1)` for every `n : ℕ`. -/
theorem betatunnels_delta2_succ (n : ℕ) :
    deltaWord 2 n ++ [2 - (n : ZMod 3)] = deltaWord 2 (n + 1) :=
  (deltaWord_succ_right 2 n).symm

/-- Universal refutation of `Shadows.tex:1080`: for every `n : ℕ`, `δ₂(n) s_{1-n} ≠ δ₂(n+1)` both
as words and as group elements in `Ã₂`. -/
theorem erratum_betatunnels_forall (n : ℕ) :
    deltaWord 2 n ++ [1 - (n : ZMod 3)] ≠ deltaWord 2 (n + 1) ∧
    cs.wordProd (deltaWord 2 n ++ [1 - (n : ZMod 3)]) ≠ cs.wordProd (deltaWord 2 (n + 1)) := by
  rw [← betatunnels_delta2_succ n]
  have hne_z : (1 - (n : ZMod 3)) ≠ 2 - (n : ZMod 3) := by
    rcases zmod3_cases_all (n : ZMod 3) with h | h | h <;> rw [h] <;> decide
  have hs_inj : ∀ a b : ZMod 3, s a = s b → a = b := by
    intro a b hab
    by_contra hne
    have hce : coordEven (evalCoords [a]).1 (evalCoords [a]).2 =
        coordEven (evalCoords [b]).1 (evalCoords [b]).2 := by
      rw [← wordProd_eq_coordEven_evalCoords [a], ← wordProd_eq_coordEven_evalCoords [b],
        cs.wordProd_singleton, cs.wordProd_singleton, ← s_def, ← s_def, hab]
    have hev : evalCoords [a] = evalCoords [b] :=
      coordEven_injOn (even_evalCoords_fst [a]) (even_evalCoords_fst [b]) hce
    have hcomp : ∀ x y : ZMod 3, x ≠ y → evalCoordsComp [x] ≠ evalCoordsComp [y] := by decide
    exact hcomp a b hne (by simpa only [evalCoordsComp_eq] using hev)
  refine ⟨fun h ↦ hne_z (by simpa using List.append_cancel_left h), fun h ↦ ?_⟩
  simp only [cs.wordProd_append, cs.wordProd_singleton, ← s_def] at h
  exact hne_z (hs_inj _ _ (mul_left_cancel h))

/-! ### 4. Section 6.2 Proposition `numchannels` erratum (`Shadows.tex:1534-1535`) -/

/-- Literal channel-size sequence printed in `Shadows.tex:1534-1535` for `m = 0` and odd `n`
(misprinted "even"): `2^(2), 4^(3), ..., (n-3)^(3), (n+1)^(1)`. -/
def printedNumChannelsZeroOdd (n : ℕ) : List ℕ :=
  [2, 2] ++ ((List.range' 2 ((n - 3) / 2 - 1)).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++ [n + 1]

theorem printedNumChannelsZeroOdd_def (n : ℕ) : printedNumChannelsZeroOdd n = [2, 2] ++
    ((List.range' 2 ((n - 3) / 2 - 1)).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++ [n + 1] := by
  rfl

/-- Repaired channel-size sequence for `m = 0` and odd `n ≥ 3`:
`2^(2), 4^(3), ..., (n-1)^(3), (n+1)^(1)`. -/
def repairedNumChannelsZeroOdd (n : ℕ) : List ℕ :=
  [2, 2] ++ ((List.range' 2 ((n - 1) / 2 - 1)).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++ [n + 1]

theorem repairedNumChannelsZeroOdd_def (n : ℕ) : repairedNumChannelsZeroOdd n = [2, 2] ++
    ((List.range' 2 ((n - 1) / 2 - 1)).flatMap fun k ↦ [2 * k, 2 * k, 2 * k]) ++ [n + 1] := by
  rfl

/-- The element `coord 5 0` equals `cs.wordProd (gammaWord 0 5)`. -/
theorem coord_five_zero : coord 5 0 = cs.wordProd (gammaWord 0 5) := by
  rw [coord_of_odd (by decide : Odd (5 : ℤ)), coordInv_def, ← epsParityComp_eq]
  have h1 : (5 + 0 + 1 - epsParityComp 0, -0 - (1 : ℤ)) = (6, -1) := by decide
  rw [show (5 + 0 + 1 - epsParityComp 0 : ℤ) = 6 by decide, show (-0 - 1 : ℤ) = -1 by decide,
    coordEven_def, wordProd_eq_coordEven_evalCoords (coordEvenWord 6 (-1)),
    wordProd_eq_coordEven_evalCoords (gammaWord 0 5)]
  have heq : evalCoords (coordEvenWord 6 (-1)) = evalCoords (gammaWord 0 5) := by
    rw [← coordEvenWordComp_eq, ← gammaWordComp_eq, ← evalCoordsComp_eq, ← evalCoordsComp_eq]
    decide
  rw [heq]

/-- Finite set of all even-coordinate pairs `(i, j)` arising from sublists of `γ₀(5)`. -/
def shadow50Coords : Finset (ℤ × ℤ) :=
  ((gammaWord 0 5).sublists.map evalCoords).toFinset

theorem shadow50Coords_def :
    shadow50Coords = ((gammaWord 0 5).sublists.map evalCoords).toFinset := by rfl

/-- The `c`-th `(α + β)`-channel `{p ∈ shadow50Coords | p.1 + 2 * p.2 = 2 * c}` in `Sh(5, 0)`. -/
def shadow50Channel (c : ℤ) : Finset (ℤ × ℤ) :=
  shadow50Coords.filter (fun p ↦ p.1 + 2 * p.2 = 2 * c)

theorem shadow50Channel_def (c : ℤ) :
    shadow50Channel c = shadow50Coords.filter (fun p ↦ p.1 + 2 * p.2 = 2 * c) := by rfl

private def shadow50CoordsComp : Finset (ℤ × ℤ) :=
  ((gammaWordComp 0 5).sublists.map evalCoordsComp).toFinset

private theorem shadow50CoordsComp_eq : shadow50CoordsComp = shadow50Coords := by
  simp only [shadow50CoordsComp, shadow50Coords_def, gammaWordComp_eq]
  congr 1; apply List.map_congr_left; intro σ _; exact evalCoordsComp_eq σ

private def shadow50ChannelComp (c : ℤ) : Finset (ℤ × ℤ) :=
  shadow50CoordsComp.filter (fun p ↦ p.1 + 2 * p.2 = 2 * c)

private theorem shadow50ChannelComp_eq (c : ℤ) : shadow50ChannelComp c = shadow50Channel c := by
  simp only [shadow50ChannelComp, shadow50Channel_def, shadow50CoordsComp_eq]

/-- Exact characterization of `Sh (coord 5 0)` in even coordinates via `shadow50Coords`. -/
theorem mem_shadow50Coords_iff (p : ℤ × ℤ) :
    p ∈ shadow50Coords ↔ Even p.1 ∧ coordEven p.1 p.2 ∈ Sh (coord 5 0) := by
  rw [shadow50Coords_def, List.mem_toFinset, List.mem_map, mem_Sh_iff_bruhatLE, coord_five_zero,
    cs.bruhatLE_iff_exists_sublist_wordProd_eq (isReduced_gammaWord 0 5)]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨even_evalCoords_fst σ, σ, List.mem_sublists.mp hσ, wordProd_eq_coordEven_evalCoords σ⟩
  · rintro ⟨hp, σ, hsub, hprod⟩
    refine ⟨σ, List.mem_sublists.mpr hsub, ?_⟩
    have hce := (wordProd_eq_coordEven_evalCoords σ).symm.trans hprod
    exact coordEven_injOn (even_evalCoords_fst σ) hp hce

/-- Exact characterization of the `c`-th `(α + β)`-channel of `Sh (coord 5 0)`. -/
theorem mem_shadow50Channel_iff (c : ℤ) (p : ℤ × ℤ) :
    p ∈ shadow50Channel c ↔
      Even p.1 ∧ coordEven p.1 p.2 ∈ Sh (coord 5 0) ∧ p.1 + 2 * p.2 = 2 * c := by
  rw [shadow50Channel_def, Finset.mem_filter, mem_shadow50Coords_iff, and_assoc]

theorem set_shadow50_channel_eq_coe (c : ℤ) :
    {p : ℤ × ℤ | Even p.1 ∧ coordEven p.1 p.2 ∈ Sh (coord 5 0) ∧ p.1 + 2 * p.2 = 2 * c} =
      (shadow50Channel c : Set (ℤ × ℤ)) := by
  ext p; exact (mem_shadow50Channel_iff c p).symm

theorem set_shadow50_channel_finite (c : ℤ) :
    {p : ℤ × ℤ | Even p.1 ∧ coordEven p.1 p.2 ∈ Sh (coord 5 0) ∧
      p.1 + 2 * p.2 = 2 * c}.Finite := by
  rw [set_shadow50_channel_eq_coe]; exact (shadow50Channel c).finite_toSet

/-- Total cardinality of `Sh(5, 0)` is `22`. -/
theorem shadow50Coords_card : shadow50Coords.card = 22 := by
  rw [← shadow50CoordsComp_eq]; decide

/-- Channel sizes across `c ∈ [-3, -2, -1, 0, 1, 2]` equal `[2, 2, 4, 4, 4, 6]`. -/
theorem shadow50Channel_card_list :
    ([-3, -2, -1, 0, 1, 2] : List ℤ).map (fun c ↦ (shadow50Channel c).card) =
      [2, 2, 4, 4, 4, 6] := by
  simp only [← shadow50ChannelComp_eq]; decide

/-- Every `(α + β)`-channel outside `[-3, 2]` in `Sh(5, 0)` is empty. -/
theorem shadow50Channel_eq_empty_of_not_mem {c : ℤ}
    (hc : c ∉ ([-3, -2, -1, 0, 1, 2] : List ℤ)) : shadow50Channel c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [← shadow50ChannelComp_eq, shadow50ChannelComp, Finset.mem_filter] at hp
  have hmem : ∀ q ∈ shadow50CoordsComp, q.1 + 2 * q.2 ∈ ([-6, -4, -2, 0, 2, 4] : List ℤ) := by
    decide
  have hq := hmem p hp.1
  rw [hp.2] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hq
  omega

theorem shadow50Channel_card_eq_zero_of_not_mem {c : ℤ}
    (hc : c ∉ ([-3, -2, -1, 0, 1, 2] : List ℤ)) : (shadow50Channel c).card = 0 := by
  rw [shadow50Channel_eq_empty_of_not_mem hc, Finset.card_empty]

/-- Refutation and sharp repair of Proposition `numchannels` (`Shadows.tex:1534-1535`) at
`n = 5, m = 0`: the true channel sizes `[2, 2, 4, 4, 4, 6]` match `repairedNumChannelsZeroOdd 5`,
whereas `printedNumChannelsZeroOdd 5 = [2, 2, 6]` has sum `10 ≠ 22`. -/
theorem erratum_numchannels_zero_odd_5 :
    ([-3, -2, -1, 0, 1, 2] : List ℤ).map (fun c ↦ (shadow50Channel c).card) =
      repairedNumChannelsZeroOdd 5 ∧
    ([-3, -2, -1, 0, 1, 2] : List ℤ).map (fun c ↦ (shadow50Channel c).card) ≠
      printedNumChannelsZeroOdd 5 ∧
    (printedNumChannelsZeroOdd 5).sum ≠ shadow50Coords.card := by
  rw [shadow50Channel_card_list, shadow50Coords_card,
    repairedNumChannelsZeroOdd_def, printedNumChannelsZeroOdd_def]
  refine ⟨by decide, by decide, by decide⟩

end Papers.arxiv_2607_21054
