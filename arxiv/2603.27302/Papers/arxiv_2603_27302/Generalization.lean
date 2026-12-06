module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Wu Chang, Liang-Ting Chen, Shin-Cheng
   Mu, "Folding the dragon", arXiv:2603.27302, https://arxiv.org/abs/2603.27302. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27302.Defs

import Papers.arxiv_2603_27302.Interleave

/-!
# Generalized Dragon Curves and the Second Duality Theorem

Formalization of Section 4 of Ting-Wu Chang, Liang-Ting Chen, and Shin-Cheng Mu,
*Folding the dragon* (`arXiv:2603.27302`), proving Bird's second duality theorem (`Theorem 1`,
`main.tex:906-911`) and applying it to establish the equivalence of the generalized unfolding
(`genDragonU`) and generalized folding (`genDragonF`) constructions on arbitrary lists of
rotation instructions `List Rot`.

## Main results

* `Papers.arxiv_2603_27302.second_duality`,
  `Papers.arxiv_2603_27302.second_duality_iff`: Bird's second duality theorem equating
  `List.foldr opR e xs` and `List.foldl opL e xs` (`Theorem 1`, `main.tex:906-911`), in both
  unconditional and range-restricted biconditional forms.
* `Papers.arxiv_2603_27302.unfoldOp_nil_eq_foldOp_nil`: first duality requirement
  `r ⊕_U [] = [] ⊕_F r` (`main.tex:917-920`).
* `Papers.arxiv_2603_27302.unfoldOp_foldOp_assoc`: second duality requirement
  `r ⊕_U (ts ⊕_F s) = (r ⊕_U ts) ⊕_F s` (`eq:2ndDualityCond`, `main.tex:926-940`).
* `Papers.arxiv_2603_27302.genDragonU_eq_genDragonF`: equivalence of generalized unfolding and
  folding dragon curves (`main.tex:901, 913-940`).
* `Papers.arxiv_2603_27302.genDragonU_replicate_C`,
  `Papers.arxiv_2603_27302.genDragonF_replicate_C`: specialization back to the Section 2
  Heighway dragon curve on `List.replicate n Rot.C`.
-/

public section

namespace Papers.arxiv_2603_27302

private lemma opR_foldl_eq_foldl_opR_of_range {α β : Type*}
    (opR : α → β → β) (opL : β → α → β) (e : β)
    (hassoc : ∀ (x : α) (y : β) (z : α),
      (∃ ys : List α, ys.foldl opL e = y) → opR x (opL y z) = opL (opR x y) z)
    (x : α) (ys xs : List α) :
    opR x (xs.foldl opL (ys.foldl opL e)) = xs.foldl opL (opR x (ys.foldl opL e)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    have hstep : opL (ys.foldl opL e) z = (ys ++ [z]).foldl opL e := by
      simp [List.foldl_append]
    rw [hstep, ih (ys ++ [z]), ← hstep, hassoc x (ys.foldl opL e) z ⟨ys, rfl⟩]

/-- Range-restricted biconditional form of Bird's second duality theorem:
`xs.foldr opR e = xs.foldl opL e` holds for all finite lists `xs` if and only if
`opR x e = opL e x` for all `x` and `opR x (opL y z) = opL (opR x y) z` for all `x`, `z` and
all `y` in the range of `fun ys : List α ↦ ys.foldl opL e`. -/
theorem second_duality_iff {α β : Type*} (opR : α → β → β) (opL : β → α → β) (e : β) :
    (∀ xs : List α, xs.foldr opR e = xs.foldl opL e) ↔
      (∀ x : α, opR x e = opL e x) ∧
        ∀ (x : α) (y : β) (z : α),
          (∃ ys : List α, ys.foldl opL e = y) →
            opR x (opL y z) = opL (opR x y) z := by
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun x y z ⟨ys, hy⟩ ↦ ?_⟩
    · simpa using h [x]
    · subst hy
      have h1 := h (ys ++ [z])
      have h2 := h (x :: ys ++ [z])
      have h3 := h (x :: ys)
      have h4 := h ys
      calc
        opR x (opL (ys.foldl opL e) z)
            = opR x ((ys ++ [z]).foldl opL e) := by simp [List.foldl_append]
        _ = opR x ((ys ++ [z]).foldr opR e) := by rw [← h1]
        _ = (x :: (ys ++ [z])).foldr opR e := rfl
        _ = (x :: (ys ++ [z])).foldl opL e := h2
        _ = ((x :: ys) ++ [z]).foldl opL e := rfl
        _ = opL ((x :: ys).foldl opL e) z := by simp [List.foldl_append]
        _ = opL ((x :: ys).foldr opR e) z := by rw [← h3]
        _ = opL (opR x (ys.foldr opR e)) z := rfl
        _ = opL (opR x (ys.foldl opL e)) z := by rw [h4]
  · rintro ⟨hbase, hassoc⟩ xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      calc
        (x :: xs).foldr opR e
            = opR x (xs.foldr opR e) := rfl
        _ = opR x (xs.foldl opL e) := by rw [ih]
        _ = opR x (xs.foldl opL ([].foldl opL e)) := rfl
        _ = xs.foldl opL (opR x ([].foldl opL e)) :=
              opR_foldl_eq_foldl_opR_of_range opR opL e hassoc x [] xs
        _ = xs.foldl opL (opL e x) := by rw [List.foldl_nil, hbase]
        _ = (x :: xs).foldl opL e := rfl

/-- **Second duality theorem** (Bird 1998, Section 4.6, p. 128; `Theorem 1`, `main.tex:906-911`):
for all finite lists `xs : List α`, `xs.foldr opR e = xs.foldl opL e` whenever `opR x e = opL e x`
and `opR x (opL y z) = opL (opR x y) z`. -/
theorem second_duality {α β : Type*} (opR : α → β → β) (opL : β → α → β) (e : β)
    (hbase : ∀ x : α, opR x e = opL e x)
    (hassoc : ∀ (x : α) (y : β) (z : α), opR x (opL y z) = opL (opR x y) z)
    (xs : List α) :
    xs.foldr opR e = xs.foldl opL e :=
  (second_duality_iff opR opL e).mpr ⟨hbase, fun x y z _ ↦ hassoc x y z⟩ xs

/-- First duality condition for generalized dragon curves: `r ⊕_U [] = [] ⊕_F r`
(`main.tex:917-920`). -/
theorem unfoldOp_nil_eq_foldOp_nil (r : Rot) : unfoldOp r [] = foldOp [] r := by
  cases r <;> simp

/-- Second duality condition for generalized dragon curves:
`r ⊕_U (ts ⊕_F s) = (r ⊕_U ts) ⊕_F s` (`eq:2ndDualityCond`, `main.tex:926-940`). -/
theorem unfoldOp_foldOp_assoc (r : Rot) (ts : Curve) (s : Rot) :
    unfoldOp r (foldOp ts s) = foldOp (unfoldOp r ts) s := by
  cases r <;> cases s
  · simpa only [unfoldOp_C, foldOp_C] using (interleave_lr_distr_turn .L ts).symm
  · simpa only [unfoldOp_C, foldOp_A] using (interleave_rl_distr_turn .L ts).symm
  · simpa only [unfoldOp_A, foldOp_C] using (interleave_lr_distr_turn .R ts).symm
  · simpa only [unfoldOp_A, foldOp_A] using (interleave_rl_distr_turn .R ts).symm

/-- Pointwise equivalence of generalized unfolding and folding dragon curves (`main.tex:901,
913-940`), proved via the second duality theorem (`second_duality`). -/
theorem genDragonU_eq_genDragonF_apply (rs : List Rot) : genDragonU rs = genDragonF rs := by
  rw [genDragonU_eq_foldr, genDragonF_eq_foldl]
  exact second_duality unfoldOp foldOp [] unfoldOp_nil_eq_foldOp_nil unfoldOp_foldOp_assoc rs

/-- Functional equivalence of generalized unfolding and folding dragon curves (`main.tex:901`). -/
theorem genDragonU_eq_genDragonF : genDragonU = genDragonF :=
  funext genDragonU_eq_genDragonF_apply

/-- Appending a single rotation instruction `r` to `genDragonF rs` applies `foldOp`. -/
theorem genDragonF_append_singleton (rs : List Rot) (r : Rot) :
    genDragonF (rs ++ [r]) = foldOp (genDragonF rs) r := by
  rw [genDragonF_eq_foldl, genDragonF_eq_foldl, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- Length of `genDragonU rs` is `2 ^ rs.length - 1`. -/
@[simp]
theorem length_genDragonU (rs : List Rot) : (genDragonU rs).length = 2 ^ rs.length - 1 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hpow : 1 ≤ 2 ^ rs.length := Nat.one_le_pow rs.length 2 (by decide)
    rw [genDragonU_cons, List.length_cons, Nat.pow_succ']
    cases r <;>
      simp only [unfoldOp_C, unfoldOp_A, List.length_append, List.length_singleton,
        List.length_map, List.length_reverse, ih] <;>
      omega

/-- Length of `genDragonF rs` is `2 ^ rs.length - 1`. -/
@[simp]
theorem length_genDragonF (rs : List Rot) : (genDragonF rs).length = 2 ^ rs.length - 1 := by
  rw [← genDragonU_eq_genDragonF_apply, length_genDragonU]

/-- Applying `genDragonU` to `n` clockwise instructions recovers `dragonU n` (`main.tex:850`). -/
theorem genDragonU_replicate_C (n : ℕ) : genDragonU (List.replicate n .C) = dragonU n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, ih]

/-- Applying `genDragonF` to `n` clockwise instructions recovers `dragonF n` (`main.tex:875`). -/
theorem genDragonF_replicate_C (n : ℕ) : genDragonF (List.replicate n .C) = dragonF n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', genDragonF_append_singleton, foldOp_C, ih, dragonF_succ]

/-- Concrete evaluation of `genDragonU` on `[C, A]` yields `[R, L, L]`. -/
theorem genDragonU_C_A : genDragonU [.C, .A] = [.R, .L, .L] := by
  simp

/-- Concrete evaluation of `genDragonU` on `[A, C]` yields `[L, R, R]`. -/
theorem genDragonU_A_C : genDragonU [.A, .C] = [.L, .R, .R] := by
  simp

end Papers.arxiv_2603_27302

end
