module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2606_06403.NormalizedResidualGerm
public import TauCeti.RingTheory.Cyclotomic.Basic

/-!
# Appendix B Cyclotomic-50 Verification for `L(25, 4)` vs `L(25, 9)` (`arXiv:2606.06403`)

This module formalizes the exact Appendix B verification inside `TauCeti.Cyclotomic 50` for the
second derivative `Φ''(0) = -6080` of the normalized relative residual-circle `η` germ on
`L(25, 4)` vs `L(25, 9)` (`Papers.arxiv_2606_06403.L25_exact_second_derivative`).

## Main definitions

* `Papers.arxiv_2606_06403.cyc50SinTerm`, `Papers.arxiv_2606_06403.cyc50CosTerm`:
  cyclotomic sine and cosine factors `ζ₅₀^m ∓ ζ₅₀^{-m}` in `TauCeti.Cyclotomic 50`.
* `Papers.arxiv_2606_06403.cyc50TermPair`, `Papers.arxiv_2606_06403.cyc50ClearedPair`:
  cleared-denominator pairs `(N_j, D_j)` and accumulated pair `(N, D)` in `TauCeti.Cyclotomic 50`.
* `Papers.arxiv_2606_06403.cyc50ExpEmbedding`:
  concrete complex realization `TauCeti.Cyclotomic 50 →+* ℂ` sending `ζ₅₀` to `exp(π i / 25)`.

## Main results

* `Papers.arxiv_2606_06403.L25_cyclotomic50_check`: exact kernel-verified identity
  `N + 6080 D = 0` in `TauCeti.Cyclotomic 50`, together with nonvanishing of `D` and agreement
  under both `TauCeti.Cyclotomic.complexEmbedding` and `cyc50ExpEmbedding` with the trigonometric
  sum and `iteratedDeriv 2 (relResEtaGerm 25 4 9) 0 = -6080`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_06403

/-- Cyclotomic sine factor `ζ₅₀^m - ζ₅₀^{-m}` in `TauCeti.Cyclotomic 50`. -/
def cyc50SinTerm (m : ℕ) : TauCeti.Cyclotomic 50 :=
  TauCeti.Cyclotomic.zeta 50 ^ (m % 50) -
    TauCeti.Cyclotomic.zeta 50 ^ ((50 - m % 50) % 50)

/-- Definitional unfolding of `cyc50SinTerm`. -/
theorem cyc50SinTerm_def (m : ℕ) :
    cyc50SinTerm m = TauCeti.Cyclotomic.zeta 50 ^ (m % 50) -
      TauCeti.Cyclotomic.zeta 50 ^ ((50 - m % 50) % 50) := by rfl

/-- Cyclotomic cosine factor `ζ₅₀^m + ζ₅₀^{-m}` in `TauCeti.Cyclotomic 50`. -/
def cyc50CosTerm (m : ℕ) : TauCeti.Cyclotomic 50 :=
  TauCeti.Cyclotomic.zeta 50 ^ (m % 50) +
    TauCeti.Cyclotomic.zeta 50 ^ ((50 - m % 50) % 50)

/-- Definitional unfolding of `cyc50CosTerm`. -/
theorem cyc50CosTerm_def (m : ℕ) :
    cyc50CosTerm m = TauCeti.Cyclotomic.zeta 50 ^ (m % 50) +
      TauCeti.Cyclotomic.zeta 50 ^ ((50 - m % 50) % 50) := by rfl

/-- Appendix B `j`-th cleared fraction `(N_j, D_j)` in `TauCeti.Cyclotomic 50`. -/
def cyc50TermPair (j : ℕ) : TauCeti.Cyclotomic 50 × TauCeti.Cyclotomic 50 :=
  (8 * (cyc50SinTerm (9 * j) - cyc50SinTerm (29 * j)) * (cyc50CosTerm j ^ 2 + 4),
    cyc50SinTerm (29 * j) * cyc50SinTerm (9 * j) * cyc50SinTerm j ^ 3)

/-- Definitional unfolding of `cyc50TermPair`. -/
theorem cyc50TermPair_def (j : ℕ) :
    cyc50TermPair j =
      (8 * (cyc50SinTerm (9 * j) - cyc50SinTerm (29 * j)) * (cyc50CosTerm j ^ 2 + 4),
        cyc50SinTerm (29 * j) * cyc50SinTerm (9 * j) * cyc50SinTerm j ^ 3) := by rfl

/-- Cleared numerator/denominator pair `(N, D)` in `TauCeti.Cyclotomic 50` for the Appendix B
check of `2 ∑_{j=1}^{12} C_j (csc(x_j) cot^2(x_j) + csc^3(x_j))`. -/
def cyc50ClearedPair : TauCeti.Cyclotomic 50 × TauCeti.Cyclotomic 50 :=
  (List.range' 1 12).foldr
    (fun j acc ↦ let p := cyc50TermPair j; (p.1 * acc.2 + acc.1 * p.2, p.2 * acc.2)) (0, 1)

/-- Definitional unfolding of `cyc50ClearedPair`. -/
theorem cyc50ClearedPair_def :
    cyc50ClearedPair = (List.range' 1 12).foldr
      (fun j acc ↦ let p := cyc50TermPair j; (p.1 * acc.2 + acc.1 * p.2, p.2 * acc.2))
      (0, 1) := by rfl

/-- Concrete complex realization of `TauCeti.Cyclotomic 50` sending `ζ₅₀` to `exp(π i / 25)`. -/
noncomputable def cyc50ExpEmbedding : TauCeti.Cyclotomic 50 →+* ℂ :=
  TauCeti.Cyclotomic.evalRingHom (Int.castRingHom ℂ)
    (Complex.exp (2 * Real.pi * Complex.I / 50))
    ((Complex.isPrimitiveRoot_exp 50 (by decide)).eval₂_cyclotomic (Int.castRingHom ℂ))

/-- `cyc50ExpEmbedding` sends `ζ₅₀` to `exp(π i / 25)`. -/
theorem cyc50ExpEmbedding_zeta :
    cyc50ExpEmbedding (TauCeti.Cyclotomic.zeta 50) = Complex.exp (2 * Real.pi * Complex.I / 50) :=
  TauCeti.Cyclotomic.evalRingHom_zeta _ _ _

private lemma zeta50_pow_25 : TauCeti.Cyclotomic.zeta 50 ^ 25 = -1 := by
  let ζ := TauCeti.Cyclotomic.complexRoot 50
  have hprim : IsPrimitiveRoot ζ 50 := TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot
  have hsq : (ζ ^ 25 - 1) * (ζ ^ 25 + 1) = 0 := by
    have hpow : (ζ ^ 25) ^ 2 = 1 := by rw [← pow_mul]; exact hprim.pow_eq_one
    linear_combination hpow
  have h25 : ζ ^ 25 = -1 := (mul_eq_zero.mp hsq).elim
    (fun h ↦ absurd (sub_eq_zero.mp h) (hprim.pow_ne_one_of_pos_of_lt (by decide) (by decide)))
    eq_neg_of_add_eq_zero_left
  apply TauCeti.Cyclotomic.complexEmbedding_injective
  simpa [TauCeti.Cyclotomic.complexEmbedding_zeta] using h25

private lemma phi50_zeta50 :
    TauCeti.Cyclotomic.zeta 50 ^ 20 - TauCeti.Cyclotomic.zeta 50 ^ 15 +
      TauCeti.Cyclotomic.zeta 50 ^ 10 - TauCeti.Cyclotomic.zeta 50 ^ 5 + 1 = 0 := by
  let ζ := TauCeti.Cyclotomic.complexRoot 50
  have hprim : IsPrimitiveRoot ζ 50 := TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot
  have h25 : ζ ^ 25 = -1 := by
    simpa [TauCeti.Cyclotomic.complexEmbedding_zeta] using
      congrArg TauCeti.Cyclotomic.complexEmbedding zeta50_pow_25
  have h5_ne : ζ ^ 5 + 1 ≠ 0 := fun h0 ↦ by
    have h10 : ζ ^ 10 = 1 := by
      rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, eq_neg_of_add_eq_zero_left h0, neg_one_sq]
    exact hprim.pow_ne_one_of_pos_of_lt (by decide) (by decide) h10
  have hfac : (ζ ^ 5 + 1) * (ζ ^ 20 - ζ ^ 15 + ζ ^ 10 - ζ ^ 5 + 1) = 0 := by
    linear_combination h25
  apply TauCeti.Cyclotomic.complexEmbedding_injective
  simpa [TauCeti.Cyclotomic.complexEmbedding_zeta] using (mul_eq_zero.mp hfac).resolve_left h5_ne

private def evalZ50 : List ℤ → TauCeti.Cyclotomic 50
  | [] => 0
  | a :: l => (a : TauCeti.Cyclotomic 50) + TauCeti.Cyclotomic.zeta 50 * evalZ50 l

private def intIsZero : ℤ → Bool
  | Int.ofNat Nat.zero => true
  | _ => false

private lemma eq_zero_of_intIsZero {a : ℤ} (h : intIsZero a = true) : a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l₁, b :: l₂ => (a + b) :: polyAdd l₁ l₂

private def polyScale (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | a :: l₁, l₂ =>
    if intIsZero a then 0 :: polyMul l₁ l₂
    else polyAdd (polyScale a l₂) (0 :: polyMul l₁ l₂)

private def polyStep25Aux : ℕ → List ℤ → List ℤ → List ℤ
  | 0, acc, hi => polyAdd acc.reverse (polyScale (-1) hi)
  | _ + 1, acc, [] => acc.reverse
  | n + 1, acc, a :: l => polyStep25Aux n (a :: acc) l

private def polyStep25 (l : List ℤ) : List ℤ :=
  polyStep25Aux 25 [] l

private def phi50Tail : List ℤ :=
  [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1]

private def remPhi50Aux : ℕ → List ℤ → List ℤ → List ℤ
  | 0, acc, hi => polyAdd acc.reverse (polyMul hi phi50Tail)
  | _ + 1, acc, [] => acc.reverse
  | n + 1, acc, a :: l => remPhi50Aux n (a :: acc) l

private def remPhi50 (l : List ℤ) : List ℤ :=
  remPhi50Aux 20 [] l

private def polyTrimAux (zeros : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: l =>
    if intIsZero a then polyTrimAux (0 :: zeros) l
    else zeros ++ a :: polyTrimAux [] l

private def polyTrim (l : List ℤ) : List ℤ :=
  polyTrimAux [] l

private def polyMulMod50 (l₁ l₂ : List ℤ) : List ℤ :=
  polyTrim (remPhi50 (polyStep25 (polyMul l₁ l₂)))

private def polyZetaPow (m : ℕ) : List ℤ :=
  let r := m % 50
  if r < 25 then List.replicate r 0 ++ [1] else List.replicate (r - 25) 0 ++ [-1]

private def polySin (m : ℕ) : List ℤ :=
  polyAdd (polyZetaPow m) (polyScale (-1) (polyZetaPow (50 - m % 50)))

private def polyCos (m : ℕ) : List ℤ :=
  polyAdd (polyZetaPow m) (polyZetaPow (50 - m % 50))

private def polyTermPair (j : ℕ) : List ℤ × List ℤ :=
  let s9 := polySin (9 * j)
  let s29 := polySin (29 * j)
  let cj := polyCos j
  let sj := polySin j
  let sj2 := polyMulMod50 sj sj
  (polyMulMod50 (polyScale 8 (polyAdd s9 (polyScale (-1) s29)))
    (polyAdd (polyMulMod50 cj cj) [4]),
    polyMulMod50 (polyMulMod50 s29 s9) (polyMulMod50 sj2 sj))

private def cyc50Combine (p q : TauCeti.Cyclotomic 50 × TauCeti.Cyclotomic 50) :
    TauCeti.Cyclotomic 50 × TauCeti.Cyclotomic 50 :=
  (p.1 * q.2 + q.1 * p.2, p.2 * q.2)

private lemma cyc50Combine_assoc (p q r : TauCeti.Cyclotomic 50 × TauCeti.Cyclotomic 50) :
    cyc50Combine (cyc50Combine p q) r = cyc50Combine p (cyc50Combine q r) :=
  Prod.ext (by dsimp [cyc50Combine]; ring) (by dsimp [cyc50Combine]; ring)

private lemma cyc50Combine_id_right (p : TauCeti.Cyclotomic 50 × TauCeti.Cyclotomic 50) :
    cyc50Combine p (0, 1) = p :=
  Prod.ext (by dsimp [cyc50Combine]; ring) (by dsimp [cyc50Combine]; ring)

private def polyCombine (p q : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (polyTrim (polyAdd (polyMulMod50 p.1 q.2) (polyMulMod50 q.1 p.2)), polyMulMod50 p.2 q.2)

private def polyClearedTree : List ℤ × List ℤ :=
  polyCombine
    (polyCombine
      (polyCombine (polyCombine (polyTermPair 1) (polyTermPair 2)) (polyTermPair 3))
      (polyCombine (polyCombine (polyTermPair 4) (polyTermPair 5)) (polyTermPair 6)))
    (polyCombine
      (polyCombine (polyCombine (polyTermPair 7) (polyTermPair 8)) (polyTermPair 9))
      (polyCombine (polyCombine (polyTermPair 10) (polyTermPair 11)) (polyTermPair 12)))

private def polyAllZero : List ℤ → Bool
  | [] => true
  | a :: l => a == 0 && polyAllZero l

private lemma evalZ50_polyAdd (l₁ l₂ : List ℤ) :
    evalZ50 (polyAdd l₁ l₂) = evalZ50 l₁ + evalZ50 l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [polyAdd, evalZ50]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [polyAdd, evalZ50]
    | cons b l₂ => simp only [polyAdd, evalZ50, ih, Int.cast_add]; ring

private lemma evalZ50_polyScale (c : ℤ) (l : List ℤ) :
    evalZ50 (polyScale c l) = (c : TauCeti.Cyclotomic 50) * evalZ50 l := by
  induction l with
  | nil => simp [polyScale, evalZ50]
  | cons a l ih =>
    change evalZ50 ((c * a) :: polyScale c l) = _
    rw [evalZ50, ih, evalZ50, Int.cast_mul]; ring

private lemma evalZ50_polyMul (l₁ l₂ : List ℤ) :
    evalZ50 (polyMul l₁ l₂) = evalZ50 l₁ * evalZ50 l₂ := by
  induction l₁ with
  | nil =>
    change (0 : TauCeti.Cyclotomic 50) = 0 * evalZ50 l₂
    rw [zero_mul]
  | cons a l₁ ih =>
    cases l₂ with
    | nil =>
      change (0 : TauCeti.Cyclotomic 50) = evalZ50 (a :: l₁) * 0
      rw [mul_zero]
    | cons b l₂ =>
      dsimp only [polyMul]
      split_ifs with ha
      · have ha0 : a = 0 := eq_zero_of_intIsZero ha
        calc evalZ50 (0 :: polyMul l₁ (b :: l₂))
            = ((0 : ℤ) : TauCeti.Cyclotomic 50) +
                TauCeti.Cyclotomic.zeta 50 * evalZ50 (polyMul l₁ (b :: l₂)) := rfl
          _ = TauCeti.Cyclotomic.zeta 50 * (evalZ50 l₁ * evalZ50 (b :: l₂)) := by
              rw [ih, Int.cast_zero, zero_add]
          _ = (((0 : ℤ) : TauCeti.Cyclotomic 50) +
                TauCeti.Cyclotomic.zeta 50 * evalZ50 l₁) * evalZ50 (b :: l₂) := by
              rw [Int.cast_zero, zero_add]; ring
          _ = evalZ50 (a :: l₁) * evalZ50 (b :: l₂) := by rw [ha0]; rfl
      · calc evalZ50 (polyAdd (polyScale a (b :: l₂)) (0 :: polyMul l₁ (b :: l₂)))
            = (a : TauCeti.Cyclotomic 50) * evalZ50 (b :: l₂) +
                (((0 : ℤ) : TauCeti.Cyclotomic 50) +
                  TauCeti.Cyclotomic.zeta 50 * evalZ50 (polyMul l₁ (b :: l₂))) := by
              rw [evalZ50_polyAdd, evalZ50_polyScale]; rfl
          _ = ((a : TauCeti.Cyclotomic 50) + TauCeti.Cyclotomic.zeta 50 * evalZ50 l₁) *
                evalZ50 (b :: l₂) := by
              rw [ih, Int.cast_zero, zero_add]; ring
          _ = evalZ50 (a :: l₁) * evalZ50 (b :: l₂) := rfl

private lemma evalZ50_append (l₁ l₂ : List ℤ) :
    evalZ50 (l₁ ++ l₂) = evalZ50 l₁ + TauCeti.Cyclotomic.zeta 50 ^ l₁.length * evalZ50 l₂ := by
  induction l₁ with
  | nil => simp [evalZ50]
  | cons a l₁ ih => simp only [List.cons_append, evalZ50, ih, List.length_cons, pow_succ]; ring

private lemma evalZ50_replicate_zero (k : ℕ) (l : List ℤ) :
    evalZ50 (List.replicate k 0 ++ l) = TauCeti.Cyclotomic.zeta 50 ^ k * evalZ50 l := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, evalZ50, ih, Int.cast_zero, zero_add,
      pow_succ]
    ring

private lemma evalZ50_polyStep25Aux (n : ℕ) (acc l : List ℤ) (hn : acc.length + n = 25) :
    evalZ50 (polyStep25Aux n acc l) =
      evalZ50 acc.reverse + TauCeti.Cyclotomic.zeta 50 ^ acc.length * evalZ50 l := by
  induction n generalizing acc l with
  | zero =>
    have hlen : acc.length = 25 := by omega
    dsimp only [polyStep25Aux]
    rw [evalZ50_polyAdd, evalZ50_polyScale, hlen, zeta50_pow_25]
    push_cast; ring
  | succ n ih =>
    cases l with
    | nil =>
      change evalZ50 acc.reverse =
        evalZ50 acc.reverse + TauCeti.Cyclotomic.zeta 50 ^ acc.length * 0
      rw [mul_zero, add_zero]
    | cons a l =>
      have hn' : (a :: acc).length + n = 25 := by rw [List.length_cons]; omega
      calc evalZ50 (polyStep25Aux (n + 1) acc (a :: l))
          = evalZ50 (polyStep25Aux n (a :: acc) l) := rfl
        _ = evalZ50 (a :: acc).reverse +
              TauCeti.Cyclotomic.zeta 50 ^ (a :: acc).length * evalZ50 l := ih (a :: acc) l hn'
        _ = evalZ50 (acc.reverse ++ [a]) +
              TauCeti.Cyclotomic.zeta 50 ^ (acc.length + 1) * evalZ50 l := by
            rw [List.reverse_cons, List.length_cons]
        _ = (evalZ50 acc.reverse +
              TauCeti.Cyclotomic.zeta 50 ^ acc.length * (a : TauCeti.Cyclotomic 50)) +
              (TauCeti.Cyclotomic.zeta 50 ^ acc.length * TauCeti.Cyclotomic.zeta 50) *
                evalZ50 l := by
            rw [evalZ50_append, List.length_reverse, pow_succ]
            have ha : evalZ50 [a] = (a : TauCeti.Cyclotomic 50) := by
              change (a : TauCeti.Cyclotomic 50) + TauCeti.Cyclotomic.zeta 50 * 0 =
                (a : TauCeti.Cyclotomic 50)
              rw [mul_zero, add_zero]
            rw [ha]
        _ = evalZ50 acc.reverse + TauCeti.Cyclotomic.zeta 50 ^ acc.length * evalZ50 (a :: l) := by
            have hal : evalZ50 (a :: l) =
                (a : TauCeti.Cyclotomic 50) + TauCeti.Cyclotomic.zeta 50 * evalZ50 l := rfl
            rw [hal]; ring

private lemma evalZ50_polyStep25 (l : List ℤ) : evalZ50 (polyStep25 l) = evalZ50 l := by
  calc evalZ50 (polyStep25 l)
      = evalZ50 (polyStep25Aux 25 [] l) := rfl
    _ = evalZ50 ([] : List ℤ).reverse +
          TauCeti.Cyclotomic.zeta 50 ^ ([] : List ℤ).length * evalZ50 l :=
        evalZ50_polyStep25Aux 25 [] l rfl
    _ = evalZ50 l := by
        rw [List.reverse_nil, List.length_nil, pow_zero, one_mul, evalZ50, zero_add]

private lemma evalZ50_phi50Tail :
    evalZ50 phi50Tail = TauCeti.Cyclotomic.zeta 50 ^ 20 := by
  have h : evalZ50 phi50Tail =
      TauCeti.Cyclotomic.zeta 50 ^ 15 - TauCeti.Cyclotomic.zeta 50 ^ 10 +
        TauCeti.Cyclotomic.zeta 50 ^ 5 - 1 := by
    simp only [phi50Tail, evalZ50]
    push_cast; ring
  rw [h]
  linear_combination -phi50_zeta50

private lemma evalZ50_remPhi50Aux (n : ℕ) (acc l : List ℤ) (hn : acc.length + n = 20) :
    evalZ50 (remPhi50Aux n acc l) =
      evalZ50 acc.reverse + TauCeti.Cyclotomic.zeta 50 ^ acc.length * evalZ50 l := by
  induction n generalizing acc l with
  | zero =>
    have hlen : acc.length = 20 := by omega
    dsimp only [remPhi50Aux]
    rw [evalZ50_polyAdd, evalZ50_polyMul, evalZ50_phi50Tail, hlen, mul_comm (evalZ50 l)]
  | succ n ih =>
    cases l with
    | nil =>
      change evalZ50 acc.reverse =
        evalZ50 acc.reverse + TauCeti.Cyclotomic.zeta 50 ^ acc.length * 0
      rw [mul_zero, add_zero]
    | cons a l =>
      have hn' : (a :: acc).length + n = 20 := by rw [List.length_cons]; omega
      calc evalZ50 (remPhi50Aux (n + 1) acc (a :: l))
          = evalZ50 (remPhi50Aux n (a :: acc) l) := rfl
        _ = evalZ50 (a :: acc).reverse +
              TauCeti.Cyclotomic.zeta 50 ^ (a :: acc).length * evalZ50 l := ih (a :: acc) l hn'
        _ = evalZ50 (acc.reverse ++ [a]) +
              TauCeti.Cyclotomic.zeta 50 ^ (acc.length + 1) * evalZ50 l := by
            rw [List.reverse_cons, List.length_cons]
        _ = (evalZ50 acc.reverse +
              TauCeti.Cyclotomic.zeta 50 ^ acc.length * (a : TauCeti.Cyclotomic 50)) +
              (TauCeti.Cyclotomic.zeta 50 ^ acc.length * TauCeti.Cyclotomic.zeta 50) *
                evalZ50 l := by
            rw [evalZ50_append, List.length_reverse, pow_succ]
            have ha : evalZ50 [a] = (a : TauCeti.Cyclotomic 50) := by
              change (a : TauCeti.Cyclotomic 50) + TauCeti.Cyclotomic.zeta 50 * 0 =
                (a : TauCeti.Cyclotomic 50)
              rw [mul_zero, add_zero]
            rw [ha]
        _ = evalZ50 acc.reverse + TauCeti.Cyclotomic.zeta 50 ^ acc.length * evalZ50 (a :: l) := by
            have hal : evalZ50 (a :: l) =
                (a : TauCeti.Cyclotomic 50) + TauCeti.Cyclotomic.zeta 50 * evalZ50 l := rfl
            rw [hal]; ring

private lemma evalZ50_remPhi50 (l : List ℤ) : evalZ50 (remPhi50 l) = evalZ50 l := by
  calc evalZ50 (remPhi50 l)
      = evalZ50 (remPhi50Aux 20 [] l) := rfl
    _ = evalZ50 ([] : List ℤ).reverse +
          TauCeti.Cyclotomic.zeta 50 ^ ([] : List ℤ).length * evalZ50 l :=
        evalZ50_remPhi50Aux 20 [] l rfl
    _ = evalZ50 l := by
        rw [List.reverse_nil, List.length_nil, pow_zero, one_mul, evalZ50, zero_add]

private lemma evalZ50_polyTrimAux (l zeros : List ℤ) (hz : evalZ50 zeros = 0) :
    evalZ50 (polyTrimAux zeros l) = TauCeti.Cyclotomic.zeta 50 ^ zeros.length * evalZ50 l := by
  induction l generalizing zeros with
  | nil =>
    change (0 : TauCeti.Cyclotomic 50) = TauCeti.Cyclotomic.zeta 50 ^ zeros.length * 0
    rw [mul_zero]
  | cons a l ih =>
    dsimp only [polyTrimAux]
    split_ifs with ha
    · have ha0 : a = 0 := eq_zero_of_intIsZero ha
      have hz' : evalZ50 (0 :: zeros) = 0 := by
        change ((0 : ℤ) : TauCeti.Cyclotomic 50) +
          TauCeti.Cyclotomic.zeta 50 * evalZ50 zeros = 0
        rw [hz, Int.cast_zero, mul_zero, add_zero]
      calc evalZ50 (polyTrimAux (0 :: zeros) l)
          = TauCeti.Cyclotomic.zeta 50 ^ (0 :: zeros).length * evalZ50 l := ih (0 :: zeros) hz'
        _ = TauCeti.Cyclotomic.zeta 50 ^ zeros.length *
              (((0 : ℤ) : TauCeti.Cyclotomic 50) +
                TauCeti.Cyclotomic.zeta 50 * evalZ50 l) := by
            rw [List.length_cons, pow_succ, Int.cast_zero, zero_add]; ring
        _ = TauCeti.Cyclotomic.zeta 50 ^ zeros.length * evalZ50 (a :: l) := by rw [ha0]; rfl
    · calc evalZ50 (zeros ++ a :: polyTrimAux [] l)
          = evalZ50 zeros +
              TauCeti.Cyclotomic.zeta 50 ^ zeros.length * evalZ50 (a :: polyTrimAux [] l) :=
            evalZ50_append _ _
        _ = TauCeti.Cyclotomic.zeta 50 ^ zeros.length *
              ((a : TauCeti.Cyclotomic 50) +
                TauCeti.Cyclotomic.zeta 50 * evalZ50 (polyTrimAux [] l)) := by
            rw [hz, zero_add]; rfl
        _ = TauCeti.Cyclotomic.zeta 50 ^ zeros.length *
              ((a : TauCeti.Cyclotomic 50) +
                TauCeti.Cyclotomic.zeta 50 *
                  (TauCeti.Cyclotomic.zeta 50 ^ ([] : List ℤ).length * evalZ50 l)) := by
            rw [ih [] rfl]
        _ = TauCeti.Cyclotomic.zeta 50 ^ zeros.length * evalZ50 (a :: l) := by
            rw [List.length_nil, pow_zero, one_mul]; rfl

private lemma evalZ50_polyTrim (l : List ℤ) : evalZ50 (polyTrim l) = evalZ50 l := by
  calc evalZ50 (polyTrim l)
      = evalZ50 (polyTrimAux [] l) := rfl
    _ = TauCeti.Cyclotomic.zeta 50 ^ ([] : List ℤ).length * evalZ50 l :=
        evalZ50_polyTrimAux l [] rfl
    _ = evalZ50 l := by rw [List.length_nil, pow_zero, one_mul]

private lemma evalZ50_polyMulMod50 (l₁ l₂ : List ℤ) :
    evalZ50 (polyMulMod50 l₁ l₂) = evalZ50 l₁ * evalZ50 l₂ := by
  rw [polyMulMod50, evalZ50_polyTrim, evalZ50_remPhi50, evalZ50_polyStep25, evalZ50_polyMul]

private lemma evalZ50_polyZetaPow (m : ℕ) :
    evalZ50 (polyZetaPow m) = TauCeti.Cyclotomic.zeta 50 ^ (m % 50) := by
  dsimp only [polyZetaPow]
  split_ifs with hr
  · rw [evalZ50_replicate_zero]; simp [evalZ50]
  · have h25 : 25 ≤ m % 50 := by omega
    rw [evalZ50_replicate_zero]
    simp only [evalZ50, Int.cast_neg, Int.cast_one, mul_zero, add_zero]
    calc TauCeti.Cyclotomic.zeta 50 ^ (m % 50 - 25) * (-1)
        = (-1) * TauCeti.Cyclotomic.zeta 50 ^ (m % 50 - 25) := mul_comm _ _
      _ = TauCeti.Cyclotomic.zeta 50 ^ 25 * TauCeti.Cyclotomic.zeta 50 ^ (m % 50 - 25) := by
          rw [zeta50_pow_25]
      _ = TauCeti.Cyclotomic.zeta 50 ^ (m % 50) := by
          rw [← pow_add, Nat.add_sub_cancel' h25]

private lemma evalZ50_polySin (m : ℕ) : evalZ50 (polySin m) = cyc50SinTerm m := by
  rw [polySin, evalZ50_polyAdd, evalZ50_polyScale, evalZ50_polyZetaPow, evalZ50_polyZetaPow,
    cyc50SinTerm_def]
  push_cast; ring

private lemma evalZ50_polyCos (m : ℕ) : evalZ50 (polyCos m) = cyc50CosTerm m := by
  rw [polyCos, evalZ50_polyAdd, evalZ50_polyZetaPow, evalZ50_polyZetaPow, cyc50CosTerm_def]

private lemma evalZ50_polyTermPair (j : ℕ) :
    (evalZ50 (polyTermPair j).1, evalZ50 (polyTermPair j).2) = cyc50TermPair j := by
  dsimp only [polyTermPair]
  rw [cyc50TermPair_def]
  refine Prod.ext ?_ ?_
  · simp only [evalZ50_polyMulMod50, evalZ50_polyScale, evalZ50_polyAdd, evalZ50_polySin,
      evalZ50_polyCos, evalZ50, mul_zero, add_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    ring
  · simp only [evalZ50_polyMulMod50, evalZ50_polySin]; ring

private lemma evalZ50_polyCombine (p q : List ℤ × List ℤ) :
    (evalZ50 (polyCombine p q).1, evalZ50 (polyCombine p q).2) =
      cyc50Combine (evalZ50 p.1, evalZ50 p.2) (evalZ50 q.1, evalZ50 q.2) :=
  Prod.ext
    (by dsimp [polyCombine, cyc50Combine]
        rw [evalZ50_polyTrim, evalZ50_polyAdd, evalZ50_polyMulMod50, evalZ50_polyMulMod50])
    (by dsimp [polyCombine, cyc50Combine]; rw [evalZ50_polyMulMod50])

private lemma evalZ50_polyClearedTree :
    (evalZ50 polyClearedTree.1, evalZ50 polyClearedTree.2) = cyc50ClearedPair := by
  dsimp only [polyClearedTree]
  simp only [evalZ50_polyCombine, evalZ50_polyTermPair, cyc50ClearedPair_def]
  change cyc50Combine
      (cyc50Combine (cyc50Combine (cyc50Combine (cyc50TermPair 1) (cyc50TermPair 2))
        (cyc50TermPair 3))
        (cyc50Combine (cyc50Combine (cyc50TermPair 4) (cyc50TermPair 5)) (cyc50TermPair 6)))
      (cyc50Combine (cyc50Combine (cyc50Combine (cyc50TermPair 7) (cyc50TermPair 8))
        (cyc50TermPair 9))
        (cyc50Combine (cyc50Combine (cyc50TermPair 10) (cyc50TermPair 11)) (cyc50TermPair 12))) =
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].foldr
      (fun j acc ↦ cyc50Combine (cyc50TermPair j) acc) (0, 1)
  simp only [List.foldr_cons, List.foldr_nil, cyc50Combine_id_right, cyc50Combine_assoc]

private lemma evalZ50_eq_zero_of_polyAllZero {l : List ℤ} (h : polyAllZero l = true) :
    evalZ50 l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [polyAllZero, Bool.and_eq_true, beq_iff_eq] at h
    rw [evalZ50, h.1, ih h.2, Int.cast_zero, mul_zero, add_zero]

private def t1Lit : List ℤ × List ℤ :=
  ([0, -48, 8, -8, 48, 0, 56, 8, 8, 48, 0, -40, 0, -8, 8, 0, 96, 0, 16, 8],
    [0, -3, -1, 1, 3, 0, 0, 0, 0, -1, 1, 0, -3, -2, 3, 1, 2, 1, -1, -3])

private def t2Lit : List ℤ × List ℤ :=
  ([0, 8, -8, 8, -8, 0, -8, 56, -48, 0, 0, 16, -16, -8, 8, 0, -8, -40, 48],
    [1, 2, -3, 3, -2, -2, 1, 2, -3, 2, 1, -1, 0, 3, -3, -1, 0, 0, -1, 3])

private def t3Lit : List ℤ × List ℤ :=
  ([0, -8, -48, 48, 8, 0, 16, 8, -56, 0, 0, -8, 48, 96, 0, 0, 8, -8, -40, 8],
    [1, 1, 1, -1, -1, -2, -1, -3, -2, 1, 1, 3, 3, 2, 2, -1, 0, -3, -2])

private def t4Lit : List ℤ × List ℤ :=
  ([0, -8, 8, -8, 8, 0, -8, -8, -8, -56, 0, -48, 8, 0, -40, 0, -48, -16, 0, -16],
    [0, 3, -3, 3, -3, 0, -3, 1, -2, 0, 1, 1, 0, 3, -2, 1, -3, 1, -2])

private def t5Lit : List ℤ × List ℤ :=
  ([],
    [-10, 0, 0, 0, 0, 20, 0, 0, 0, 0, -15, 0, 0, 0, 0, 5])

private def t6Lit : List ℤ × List ℤ :=
  ([0, -96, 0, 0, 96, 0, 48, 0, -8, -40, 0, -40, -8, -8, 56, 0, 56, -8, 0, -48],
    [0, -2, -2, 2, 2, 0, -1, 3, 1, 0, -1, -2, -2, 0, 0, -1, 2, 3, 1, -3])

private def t7Lit : List ℤ × List ℤ :=
  ([0, -8, 40, -40, 8, 0, 0, -48, -16, -8, 0, 8, 96, 56, 16, 0, 0, -56, -8, -8],
    [-1, 0, 0, 0, 0, 2, 1, -3, 0, 3, -1, -1, 2, 2, -1, 1, 3, 0, -3, 1])

private def t8Lit : List ℤ × List ℤ :=
  ([0, 0, -40, 40, 0, 0, 8, 96, 8, -8, 0, 0, -56, -16, 0, 0, -8, 48, 56, 8],
    [-1, 3, -2, 2, -3, 2, -3, 2, -3, 1, -1, 2, -2, 0, -1, 1, -2, -1])

private def t9Lit : List ℤ × List ℤ :=
  ([0, -16, 0, 0, 16, 0, -40, 8, 0, -8, 0, -56, 8, 8, -40, 0, 8, 0, 8, -56],
    [0, 0, -1, 1, 0, 0, -2, 0, -3, -3, -1, 0, -1, 0, 0, -1, -3, -2, -1, -2])

private def t10Lit : List ℤ × List ℤ :=
  ([],
    [-5, 0, 0, 0, 0, 10, 0, 0, 0, 0, 5, 0, 0, 0, 0, 15])

private def t11Lit : List ℤ × List ℤ :=
  ([0, -56, -16, 16, 56, 0, -40, 8, -8, -40, 0, -8, -8, 8, 48, 0, 16, 8, -8, -96],
    [0, -2, 1, -1, 2, 0, 0, 2, 0, -2, 1, -3, 0, -1, -1, 1, 0, -1, 3, -2])

private def t12Lit : List ℤ × List ℤ :=
  ([0, -8, 56, -56, 8, 0, 0, -16, 96, -16, 0, 0, 8, -48, 8, 0, -8, 40, 40, -8],
    [1, 0, 0, 0, 0, -2, -2, 0, 2, 1, 1, -1, -3, -3, -1, -1, 1, 2, 0, -2])

private def g1aLit : List ℤ × List ℤ :=
  ([264, -48, -224, -224, -48, 0, 192, 352, -256, -120, 368, -152, -264, 40, 104, -368, 168,
      480, -128, -144],
    [20, -8, -8, -8, -8, 0, 19, -2, -1, 3, 0, -3, 10, -18, -5, 0, 5, 9, 10, -11])

private def g1Lit : List ℤ × List ℤ :=
  ([1096, -928, -664, 664, 928, -2192, 2176, 1128, -2848, 584, 1528, -2184, 768, 1432, -1256,
      -664, 1512, -2184, 464, 1248],
    [-1, -22, 17, -17, 22, 2, 14, -9, -6, -4, -8, -6, 11, -6, 16, -6, 18, -23, 8, -8])

private def g2aLit : List ℤ × List ℤ :=
  ([0, -120, 120, 120, -120, 0, -120, -160, -120, 800, 0, 720, 120, 0, -840, 0, -680, 0, 40, 240],
    [5, 10, 20, 20, 10, 0, 15, -50, -5, -30, -15, -25, 40, -20, 35, 15, 20, -15, 30, -25])

private def g2Lit : List ℤ × List ℤ :=
  ([-3160, 1520, -4040, 4040, -1520, 6320, -3040, 3280, -4280, 240, -4480, 2360, -920, 3120,
      840, 1840, -1280, -240, -760, -1520],
    [0, -135, 60, -60, 135, 0, 270, -20, 145, -70, 0, -230, -70, -130, -95, 0, 65, 85, 40, 135])

private def g3aLit : List ℤ × List ℤ :=
  ([432, 200, -264, -264, 200, 0, -616, 216, 320, -104, -416, 568, 104, -368, -368, 416, -96,
      -56, 48, 416],
    [10, 7, 1, 1, 7, 0, -10, 4, 2, 2, -5, 14, 0, 1, -7, 5, -9, -3, -5, 3])

private def g3Lit : List ℤ × List ℤ :=
  ([464, -192, -2216, 2216, 192, -928, -1256, 3552, -1592, -1904, 832, 2144, -2768, -552, 2336,
      -96, -1712, 624, 1336, -1448],
    [26, 17, -37, 37, -17, -52, -74, 29, -74, -61, -7, 26, -76, -39, 9, -59, -78, -37, -8, -57])

private def g4aLit : List ℤ × List ℤ :=
  ([0, 800, 0, 0, 800, 0, -1080, -160, 160, 880, 0, -160, -120, 120, 960, 0, -1680, -160, 160,
      280],
    [-35, 70, -20, -20, 70, 0, -35, 35, -30, 5, -20, 20, 5, -25, 50, 20, -75, 50, -15, -35])

private def g4Lit : List ℤ × List ℤ :=
  ([4840, 1680, -6680, 6680, -1680, -9680, 840, 3960, 840, 1360, -2480, 1040, -1640, 5040, -640,
      -12160, -320, 7520, -2720, 2520],
    [50, -35, -65, 65, 35, -100, -30, 5, -30, -45, -25, -55, -45, 20, -20, -125, -10, 35, -60,
      -65])

private def g12Lit : List ℤ × List ℤ :=
  ([-27000, -76200, -32600, -32600, -76200, 0, -152400, 135400, 16000, 180200, 285000, 112800,
      14600, -47200, -189000, -285000, -104000, 16600, -102800, 228600],
    [-425, -200, -75, -75, -200, 0, -100, -100, 400, 650, 525, 400, 275, -350, -600, -525, -450,
      -325, 175, 300])

private def g34Lit : List ℤ × List ℤ :=
  ([-396000, -345000, -332000, -332000, -345000, 0, 71200, 79200, 8800, 106800, -220000,
      -212600, -187600, -144400, -132400, 220000, 238200, 323200, 252800, 273800],
    [-29575, -30325, -30700, -30700, -30325, 0, 2650, 4775, 6650, 9275, -18025, -17475, -16225,
      -14475, -12850, 18025, 21050, 24050, 25925, 27675])

private theorem t1_eq : polyTermPair 1 = t1Lit := by decide
private theorem t2_eq : polyTermPair 2 = t2Lit := by decide
private theorem t3_eq : polyTermPair 3 = t3Lit := by decide
private theorem t4_eq : polyTermPair 4 = t4Lit := by decide
private theorem t5_eq : polyTermPair 5 = t5Lit := by decide
private theorem t6_eq : polyTermPair 6 = t6Lit := by decide
private theorem t7_eq : polyTermPair 7 = t7Lit := by decide
private theorem t8_eq : polyTermPair 8 = t8Lit := by decide
private theorem t9_eq : polyTermPair 9 = t9Lit := by decide
private theorem t10_eq : polyTermPair 10 = t10Lit := by decide
private theorem t11_eq : polyTermPair 11 = t11Lit := by decide
private theorem t12_eq : polyTermPair 12 = t12Lit := by decide
private theorem g1a_eq : polyCombine t1Lit t2Lit = g1aLit := by decide
private theorem g1_eq : polyCombine g1aLit t3Lit = g1Lit := by decide
private theorem g2a_eq : polyCombine t4Lit t5Lit = g2aLit := by decide
private theorem g2_eq : polyCombine g2aLit t6Lit = g2Lit := by decide
private theorem g3a_eq : polyCombine t7Lit t8Lit = g3aLit := by decide
private theorem g3_eq : polyCombine g3aLit t9Lit = g3Lit := by decide
private theorem g4a_eq : polyCombine t10Lit t11Lit = g4aLit := by decide
private theorem g4_eq : polyCombine g4aLit t12Lit = g4Lit := by decide
private theorem g12_eq : polyCombine g1Lit g2Lit = g12Lit := by decide
private theorem g34_eq : polyCombine g3Lit g4Lit = g34Lit := by decide
private theorem tree_eq : polyCombine g12Lit g34Lit = ([-19000000], [3125]) := by decide

private theorem polyClearedTree_eq : polyClearedTree = ([-19000000], [3125]) := by
  dsimp only [polyClearedTree]
  rw [t1_eq, t2_eq, t3_eq, t4_eq, t5_eq, t6_eq, t7_eq, t8_eq, t9_eq, t10_eq, t11_eq, t12_eq,
    g1a_eq, g1_eq, g2a_eq, g2_eq, g3a_eq, g3_eq, g4a_eq, g4_eq, g12_eq, g34_eq, tree_eq]

private theorem polyClearedTree_identity_bool :
    polyAllZero (remPhi50 (polyAdd polyClearedTree.1 (polyScale 6080 polyClearedTree.2))) =
      true := by
  rw [polyClearedTree_eq]
  decide

private theorem cyc50ClearedPair_identity :
    cyc50ClearedPair.1 + 6080 * cyc50ClearedPair.2 = 0 := by
  have h0 := evalZ50_eq_zero_of_polyAllZero polyClearedTree_identity_bool
  have h1 : evalZ50 polyClearedTree.1 = cyc50ClearedPair.1 :=
    congrArg Prod.fst evalZ50_polyClearedTree
  have h2 : evalZ50 polyClearedTree.2 = cyc50ClearedPair.2 :=
    congrArg Prod.snd evalZ50_polyClearedTree
  rw [evalZ50_remPhi50, evalZ50_polyAdd, evalZ50_polyScale, h1, h2] at h0
  simpa only [Int.cast_ofNat] using h0

private lemma cyc50ExpEmbedding_zeta50_pow_mod (m : ℕ) :
    cyc50ExpEmbedding (TauCeti.Cyclotomic.zeta 50 ^ (m % 50)) =
      Complex.exp (((m : ℝ) * Real.pi / 25 : ℝ) * Complex.I) := by
  have h50 : (Complex.exp (2 * Real.pi * Complex.I / 50)) ^ 50 = 1 :=
    (Complex.isPrimitiveRoot_exp 50 (by decide)).pow_eq_one
  rw [map_pow, cyc50ExpEmbedding_zeta]
  have hm : m = 50 * (m / 50) + m % 50 := (Nat.div_add_mod m 50).symm
  have hpow : (Complex.exp (2 * Real.pi * Complex.I / 50)) ^ (m % 50) =
      (Complex.exp (2 * Real.pi * Complex.I / 50)) ^ m := by
    conv_rhs => rw [hm, pow_add, pow_mul, h50, one_pow, one_mul]
  rw [hpow, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma cyc50ExpEmbedding_zeta50_pow_neg_mod (m : ℕ) :
    cyc50ExpEmbedding (TauCeti.Cyclotomic.zeta 50 ^ ((50 - m % 50) % 50)) =
      Complex.exp (-(((m : ℝ) * Real.pi / 25 : ℝ) * Complex.I)) := by
  have h50 : (Complex.exp (2 * Real.pi * Complex.I / 50)) ^ 50 = 1 :=
    (Complex.isPrimitiveRoot_exp 50 (by decide)).pow_eq_one
  have hmod : (m % 50 + (50 - m % 50) % 50) % 50 = 0 := by omega
  have hmul : cyc50ExpEmbedding (TauCeti.Cyclotomic.zeta 50 ^ (m % 50)) *
      cyc50ExpEmbedding (TauCeti.Cyclotomic.zeta 50 ^ ((50 - m % 50) % 50)) = 1 := by
    rw [← map_mul, ← pow_add, ← Nat.div_add_mod (m % 50 + (50 - m % 50) % 50) 50, hmod,
      add_zero, map_pow, cyc50ExpEmbedding_zeta, pow_mul, h50, one_pow]
  rw [cyc50ExpEmbedding_zeta50_pow_mod] at hmul
  rw [Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma cyc50ExpEmbedding_cyc50SinTerm (m : ℕ) :
    cyc50ExpEmbedding (cyc50SinTerm m) =
      2 * Complex.I * (Real.sin ((m : ℝ) * Real.pi / 25) : ℂ) := by
  rw [cyc50SinTerm_def, map_sub, cyc50ExpEmbedding_zeta50_pow_mod,
    cyc50ExpEmbedding_zeta50_pow_neg_mod, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  ring

private lemma cyc50ExpEmbedding_cyc50CosTerm (m : ℕ) :
    cyc50ExpEmbedding (cyc50CosTerm m) =
      2 * (Real.cos ((m : ℝ) * Real.pi / 25) : ℂ) := by
  rw [cyc50CosTerm_def, map_add, cyc50ExpEmbedding_zeta50_pow_mod,
    cyc50ExpEmbedding_zeta50_pow_neg_mod, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  ring

private lemma cyc50ExpEmbedding_foldr (l : List ℕ)
    (hl : ∀ j ∈ l, cyc50ExpEmbedding (cyc50TermPair j).2 ≠ 0) :
    let res := l.foldr (fun j acc ↦
      let p := cyc50TermPair j
      (p.1 * acc.2 + acc.1 * p.2, p.2 * acc.2)) (0, 1)
    cyc50ExpEmbedding res.2 ≠ 0 ∧
      cyc50ExpEmbedding res.1 / cyc50ExpEmbedding res.2 =
        (l.map fun j ↦
          cyc50ExpEmbedding (cyc50TermPair j).1 / cyc50ExpEmbedding (cyc50TermPair j).2).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hd_ne, hd_eq⟩ := ih fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
    have hj_ne : cyc50ExpEmbedding (cyc50TermPair j).2 ≠ 0 := hl j List.mem_cons_self
    simp only [List.foldr_cons, map_mul, map_add, List.map_cons, List.sum_cons]
    refine ⟨mul_ne_zero hj_ne hd_ne, ?_⟩
    rw [← hd_eq]; field_simp [hj_ne, hd_ne]

private lemma L25_sin_denoms_ne_zero {j : ℕ} (hj : j ∈ List.range' 1 12) :
    Real.sin (Real.pi * (j : ℝ) / 25) ≠ 0 ∧
      Real.sin (29 * (j : ℝ) * Real.pi / 25) ≠ 0 ∧
      Real.sin (9 * (j : ℝ) * Real.pi / 25) ≠ 0 := by
  have hj_mem : 1 ≤ j ∧ j < 25 := by simp only [List.mem_range'] at hj; omega
  have hfd := square_family_fixed_denominators_ne_zero (l := 5) (by decide) hj_mem.1 hj_mem.2
    (δ := 0) (by rw [abs_zero]; positivity)
  refine ⟨by simpa using hfd.2.2, ?_, ?_⟩
  · have harg : 29 * (j : ℝ) * Real.pi / 25 =
        ((5 - 1 : ℕ) : ℝ) * (Real.pi * (j : ℝ) / ((5 ^ 2 : ℕ) : ℝ)) + (j : ℕ) * Real.pi := by
      norm_num; ring
    rw [harg, Real.sin_add_nat_mul_pi]
    rcases Nat.even_or_odd j with he | ho
    · simpa [he.neg_one_pow] using hfd.1
    · simpa [ho.neg_one_pow] using hfd.1
  · have harg : 9 * (j : ℝ) * Real.pi / 25 =
        ((2 * 5 - 1 : ℕ) : ℝ) * (Real.pi * (j : ℝ) / ((5 ^ 2 : ℕ) : ℝ)) := by
      norm_num; ring
    rw [harg]; exact hfd.2.1

private lemma csc_alg_complex {s1 c1 s9 s29 : ℂ} (hs1 : s1 ≠ 0) (hs9 : s9 ≠ 0) (hs29 : s29 ≠ 0)
    (hsc : s1 ^ 2 + c1 ^ 2 = 1) :
    8 * (2 * Complex.I * s9 - 2 * Complex.I * s29) * ((2 * c1) ^ 2 + 4) /
        ((2 * Complex.I * s29) * (2 * Complex.I * s9) * (2 * Complex.I * s1) ^ 3) =
      2 * ((s29⁻¹ - s9⁻¹) * (2 * s1⁻¹ ^ 3 - s1⁻¹)) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Complex.I_sq]; ring
  have hc2 : c1 ^ 2 = 1 - s1 ^ 2 := by linear_combination hsc
  calc 8 * (2 * Complex.I * s9 - 2 * Complex.I * s29) * ((2 * c1) ^ 2 + 4) /
          ((2 * Complex.I * s29) * (2 * Complex.I * s9) * (2 * Complex.I * s1) ^ 3)
      = (64 * Complex.I * (s9 - s29) * (c1 ^ 2 + 1)) /
          (32 * Complex.I ^ 2 * Complex.I ^ 3 * s29 * s9 * s1 ^ 3) := by ring
    _ = (64 * Complex.I * (s9 - s29) * (2 - s1 ^ 2)) / (32 * Complex.I * s29 * s9 * s1 ^ 3) := by
          rw [Complex.I_sq, hI3, hc2]; ring
    _ = 2 * ((s29⁻¹ - s9⁻¹) * (2 * s1⁻¹ ^ 3 - s1⁻¹)) := by field_simp [hs1, hs9, hs29, hI]; ring

/-- **Appendix B (`app:L25-eta-second-derivative`).** Exact verification inside
`TauCeti.Cyclotomic 50` (`ζ = e^{π i / 25}`) that the cleared-denominator numerator of
`2 ∑_{j=1}^{12} C_j (csc(x_j) cot^2(x_j) + csc^3(x_j)) + 6080` vanishes identically, and under
both `TauCeti.Cyclotomic.complexEmbedding` and `cyc50ExpEmbedding` agrees with the exact
trigonometric sum and `iteratedDeriv 2 (relResEtaGerm 25 4 9) 0 = -6080`. -/
theorem L25_cyclotomic50_check :
    cyc50ClearedPair.1 + 6080 * cyc50ClearedPair.2 = 0 ∧
      TauCeti.Cyclotomic.complexEmbedding cyc50ClearedPair.2 ≠ 0 ∧
      TauCeti.Cyclotomic.complexEmbedding cyc50ClearedPair.1 /
        TauCeti.Cyclotomic.complexEmbedding cyc50ClearedPair.2 =
          ((iteratedDeriv 2 (relResEtaGerm 25 4 9) 0 : ℝ) : ℂ) ∧
      cyc50ExpEmbedding cyc50ClearedPair.1 / cyc50ExpEmbedding cyc50ClearedPair.2 =
        ((2 * ∑ j ∈ Finset.Ico 1 13, sqCoeffTerm 5 j *
          ((Real.sin (Real.pi * (j : ℝ) / 25))⁻¹ *
            (Real.cos (Real.pi * (j : ℝ) / 25) / Real.sin (Real.pi * (j : ℝ) / 25)) ^ 2 +
            (Real.sin (Real.pi * (j : ℝ) / 25))⁻¹ ^ 3) : ℝ) : ℂ) ∧
      cyc50ExpEmbedding cyc50ClearedPair.1 / cyc50ExpEmbedding cyc50ClearedPair.2 =
        ((iteratedDeriv 2 (relResEtaGerm 25 4 9) 0 : ℝ) : ℂ) := by
  have hden_ne : ∀ j ∈ List.range' 1 12,
      cyc50ExpEmbedding (cyc50TermPair j).2 ≠ 0 := fun j hj ↦ by
    rcases L25_sin_denoms_ne_zero hj with ⟨hsx, hs29, hs9⟩
    have hs3 : Real.sin ((j : ℝ) * Real.pi / 25) ≠ 0 := by simpa [mul_comm] using hsx
    simp only [cyc50TermPair_def, map_mul, map_pow, cyc50ExpEmbedding_cyc50SinTerm, Nat.cast_mul,
      Nat.cast_ofNat]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero 3 ?_)
    · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hs29)
    · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hs9)
    · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hs3)
  have hsum := cyc50ExpEmbedding_foldr (List.range' 1 12) hden_ne
  rw [← cyc50ClearedPair_def] at hsum
  have hD_emb_ne : TauCeti.Cyclotomic.complexEmbedding cyc50ClearedPair.2 ≠ 0 := by
    intro h0
    have hD0 : cyc50ClearedPair.2 = 0 :=
      TauCeti.Cyclotomic.complexEmbedding_injective (by rw [h0, map_zero])
    exact hsum.1 (by rw [hD0, map_zero])
  have hval_emb : TauCeti.Cyclotomic.complexEmbedding cyc50ClearedPair.1 /
      TauCeti.Cyclotomic.complexEmbedding cyc50ClearedPair.2 = (-6080 : ℂ) := by
    have h0 := congrArg TauCeti.Cyclotomic.complexEmbedding cyc50ClearedPair_identity
    simp only [map_add, map_mul, map_ofNat, map_zero] at h0
    rw [div_eq_iff hD_emb_ne]; linear_combination h0
  have hval_exp : cyc50ExpEmbedding cyc50ClearedPair.1 /
      cyc50ExpEmbedding cyc50ClearedPair.2 = (-6080 : ℂ) := by
    have h0 := congrArg cyc50ExpEmbedding cyc50ClearedPair_identity
    simp only [map_add, map_mul, map_ofNat, map_zero] at h0
    rw [div_eq_iff hsum.1]; linear_combination h0
  have htrig : ((2 * ∑ j ∈ Finset.Ico 1 13, sqCoeffTerm 5 j *
      ((Real.sin (Real.pi * (j : ℝ) / 25))⁻¹ *
        (Real.cos (Real.pi * (j : ℝ) / 25) / Real.sin (Real.pi * (j : ℝ) / 25)) ^ 2 +
        (Real.sin (Real.pi * (j : ℝ) / 25))⁻¹ ^ 3) : ℝ) : ℂ) = (-6080 : ℂ) := by
    have hsum_list := hsum.2
    have hterm_eq : ∀ j ∈ List.range' 1 12,
        cyc50ExpEmbedding (cyc50TermPair j).1 / cyc50ExpEmbedding (cyc50TermPair j).2 =
          ((2 * (sqCoeffTerm 5 j *
            ((Real.sin (Real.pi * (j : ℝ) / 25))⁻¹ *
              (Real.cos (Real.pi * (j : ℝ) / 25) / Real.sin (Real.pi * (j : ℝ) / 25)) ^ 2 +
              (Real.sin (Real.pi * (j : ℝ) / 25))⁻¹ ^ 3)) : ℝ) : ℂ) := fun j hj ↦ by
      rcases L25_sin_denoms_ne_zero hj with ⟨hsx, hs29, hs9⟩
      rw [csc_mul_cot_sq_add_csc_cubed hsx]
      simp only [cyc50TermPair_def, map_mul, map_sub, map_add, map_pow, map_ofNat,
        cyc50ExpEmbedding_cyc50SinTerm, cyc50ExpEmbedding_cyc50CosTerm, sqCoeffTerm_def]
      have h29 : (sqAlpha1 5 : ℝ) * (Real.pi * (j : ℝ) / ((5 ^ 2 : ℕ) : ℝ)) =
          29 * (j : ℝ) * Real.pi / 25 := by rw [sqAlpha1_def]; norm_num; ring
      have h9 : (sqAlpha2 5 : ℝ) * (Real.pi * (j : ℝ) / ((5 ^ 2 : ℕ) : ℝ)) =
          9 * (j : ℝ) * Real.pi / 25 := by rw [sqAlpha2_def]; norm_num; ring
      have h1' : Real.pi * (j : ℝ) / 25 = (j : ℝ) * Real.pi / 25 := by ring
      rw [h29, h9, h1']
      simp only [Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
      have hsc : (Real.sin ((j : ℝ) * Real.pi / 25) : ℂ) ^ 2 +
          (Real.cos ((j : ℝ) * Real.pi / 25) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq ((j : ℝ) * Real.pi / 25)
      exact csc_alg_complex (Complex.ofReal_ne_zero.mpr (by simpa [mul_comm] using hsx))
        (Complex.ofReal_ne_zero.mpr hs9) (Complex.ofReal_ne_zero.mpr hs29) hsc
    rw [List.map_congr_left hterm_eq] at hsum_list
    rw [← hval_exp, hsum_list]
    have hIco : Finset.Ico 1 13 = (List.range' 1 12).toFinset := by decide
    rw [hIco, Finset.mul_sum, Complex.ofReal_sum, List.sum_toFinset _ List.nodup_range']
  refine ⟨cyc50ClearedPair_identity, hD_emb_ne, ?_, ?_, ?_⟩
  · rw [hval_emb, L25_exact_second_derivative]; norm_num
  · rw [hval_exp, htrig]
  · rw [hval_exp, L25_exact_second_derivative]; norm_num
end Papers.arxiv_2606_06403
