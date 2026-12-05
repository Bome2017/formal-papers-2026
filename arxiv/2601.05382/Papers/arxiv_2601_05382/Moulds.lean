module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorAlgebra.Shuffle
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# The Associative Algebra of Moulds

Formalizes the associative unital `ℂ`-algebra `(M(A), +, ×)` of moulds `A^* → ℂ` with
deconcatenation convolution product `M * N = List.wordConv M N` from Section 3 and Section 5.1
of Jacky Cresson and Jordy Palafox,
"Variance of vector fields -- Definition and properties" (`arXiv:2601.05382`), reusing
`List.wordSplits`, `List.wordConv`, and `List.sum_map_wordSplits` from
`PaperLib.LinearAlgebra.TensorAlgebra.Shuffle`.

## Main declarations

- `Papers.arxiv_2601_05382.Mould`: the associative unital `ℂ`-algebra of moulds `List α → ℂ`
  with deconcatenation convolution `M * N = List.wordConv M N`.
- `Papers.arxiv_2601_05382.Mould.letterMould`, `Papers.arxiv_2601_05382.Mould.unitMould`,
  `Papers.arxiv_2601_05382.Mould.SupportedOn`: single-letter indicator mould `I_c`, uniform
  length-1 indicator mould `I`, and alphabet-support predicate.
- `Papers.arxiv_2601_05382.Mould.pow_apply_eq_zero_of_length_lt`: vanishing of `(M ^ k) w` for
  `w.length < k` whenever `M [] = 0`.

## Source correspondence

- `main.tex` (`\label{universal}`, lines 203–209;
  `\label{varnilpo}`, lines 692–700).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- None in Section 3 mould algebra definitions formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2601_05382

/-! ### 1. Mould algebra `(M(A), +, ×)` -/

/-- A `ℂ`-valued mould on an alphabet `α`, assigning a complex scalar `M w` to each word
`w : List α`. -/
structure Mould (α : Type*) where
  /-- Coefficient of the mould on a word `w : List α`. -/
  coeff : List α → ℂ

namespace Mould

section Algebra

variable {α : Type*}

instance instFunLike : FunLike (Mould α) (List α) ℂ where
  coe M := M.coeff
  coe_injective M N h := by cases M; cases N; congr

/-- Extensionality for moulds via word-by-word evaluation. -/
@[ext] theorem ext {M N : Mould α} (h : ∀ w : List α, M w = N w) : M = N :=
  DFunLike.ext M N h

/-- Definitional formula for coercion of a `Mould` to `List α → ℂ`. -/
theorem coe_def (M : Mould α) : (M : List α → ℂ) = M.coeff := rfl

@[simp] theorem mk_apply (f : List α → ℂ) (w : List α) :
    ({ coeff := f } : Mould α) w = f w := rfl

instance : Zero (Mould α) := ⟨⟨0⟩⟩
instance : One (Mould α) := ⟨⟨fun w ↦ if w = [] then 1 else 0⟩⟩
instance : Add (Mould α) := ⟨fun M N ↦ ⟨fun w ↦ M w + N w⟩⟩
instance : Neg (Mould α) := ⟨fun M ↦ ⟨fun w ↦ -M w⟩⟩
instance : Sub (Mould α) := ⟨fun M N ↦ ⟨fun w ↦ M w - N w⟩⟩
instance : SMul ℕ (Mould α) := ⟨fun n M ↦ ⟨fun w ↦ (n : ℂ) * M w⟩⟩
instance : SMul ℤ (Mould α) := ⟨fun n M ↦ ⟨fun w ↦ (n : ℂ) * M w⟩⟩
instance : SMul ℂ (Mould α) := ⟨fun c M ↦ ⟨fun w ↦ c * M w⟩⟩
instance : Mul (Mould α) := ⟨fun M N ↦ ⟨List.wordConv M N⟩⟩

@[simp] theorem zero_apply (w : List α) : (0 : Mould α) w = 0 := rfl

@[simp] theorem one_apply (w : List α) : (1 : Mould α) w = if w = [] then 1 else 0 := rfl

@[simp] theorem add_apply (M N : Mould α) (w : List α) : (M + N) w = M w + N w := rfl

@[simp] theorem neg_apply (M : Mould α) (w : List α) : (-M) w = -M w := rfl

@[simp] theorem sub_apply (M N : Mould α) (w : List α) : (M - N) w = M w - N w := rfl

@[simp] theorem nsmul_apply (n : ℕ) (M : Mould α) (w : List α) :
    (n • M) w = (n : ℂ) * M w := rfl

@[simp] theorem zsmul_apply (n : ℤ) (M : Mould α) (w : List α) :
    (n • M) w = (n : ℂ) * M w := rfl

@[simp] theorem smul_apply (c : ℂ) (M : Mould α) (w : List α) : (c • M) w = c * M w := rfl

theorem mul_apply (M N : Mould α) (w : List α) : (M * N) w = List.wordConv M N w := rfl

theorem mul_apply_fin (M N : Mould α) (w : List α) :
    (M * N) w = ∑ i : Fin (w.length + 1), M (w.take i.val) * N (w.drop i.val) := by
  rw [mul_apply, List.wordConv_def, List.sum_map_wordSplits]

private lemma wordConv_add_left (f₁ f₂ g : List α → ℂ) (w : List α) :
    List.wordConv (fun u ↦ f₁ u + f₂ u) g w = List.wordConv f₁ g w + List.wordConv f₂ g w := by
  simp only [List.wordConv_def, add_mul, List.sum_map_add]

private lemma wordConv_const_mul_left (c : ℂ) (f g : List α → ℂ) (w : List α) :
    List.wordConv (fun u ↦ c * f u) g w = c * List.wordConv f g w := by
  induction w generalizing f with
  | nil => simp [mul_assoc]
  | cons a w ih =>
    rw [List.wordConv_cons, List.wordConv_cons, ih (fun u ↦ f (a :: u))]
    ring

private lemma wordConv_assoc (f g h : List α → ℂ) (w : List α) :
    List.wordConv (List.wordConv f g) h w = List.wordConv f (List.wordConv g h) w := by
  induction w generalizing f with
  | nil => simp [mul_assoc]
  | cons a w ih =>
    rw [List.wordConv_cons, List.wordConv_nil, List.wordConv_cons]
    have hfun : (fun u ↦ List.wordConv f g (a :: u)) =
        fun u ↦ f [] * g (a :: u) + List.wordConv (fun x ↦ f (a :: x)) g u := by
      funext u; exact List.wordConv_cons f g a u
    rw [hfun, wordConv_add_left, wordConv_const_mul_left, ih (fun x ↦ f (a :: x)),
      List.wordConv_cons g h a w]
    ring

private lemma wordConv_one_left (f : List α → ℂ) (w : List α) :
    List.wordConv (fun u : List α ↦ if u = [] then (1 : ℂ) else 0) f w = f w := by
  cases w with
  | nil => simp
  | cons a w =>
    rw [List.wordConv_cons]
    simp only [↓reduceIte, one_mul]
    have hz : List.wordConv (fun _ : List α ↦ (0 : ℂ)) f w = 0 := by
      simp [List.wordConv_def]
    have hcongr : List.wordConv (fun u ↦ if a :: u = [] then (1 : ℂ) else 0) f w =
        List.wordConv (fun _ : List α ↦ (0 : ℂ)) f w := by
      simp [List.wordConv_def]
    rw [hcongr, hz, add_zero]

private lemma wordConv_one_right (f : List α → ℂ) (w : List α) :
    List.wordConv f (fun u : List α ↦ if u = [] then (1 : ℂ) else 0) w = f w := by
  induction w generalizing f with
  | nil => simp
  | cons a w ih =>
    rw [List.wordConv_cons, ih (fun u ↦ f (a :: u))]
    simp

private lemma wordConv_add_right (f g₁ g₂ : List α → ℂ) (w : List α) :
    List.wordConv f (fun u ↦ g₁ u + g₂ u) w = List.wordConv f g₁ w + List.wordConv f g₂ w := by
  simp only [List.wordConv_def, mul_add, List.sum_map_add]

private lemma wordConv_zero_left (g : List α → ℂ) (w : List α) :
    List.wordConv (fun _ : List α ↦ (0 : ℂ)) g w = 0 := by
  simp [List.wordConv_def]

private lemma wordConv_zero_right (f : List α → ℂ) (w : List α) :
    List.wordConv f (fun _ : List α ↦ (0 : ℂ)) w = 0 := by
  simp [List.wordConv_def]

private lemma wordConv_const_mul_right (c : ℂ) (f g : List α → ℂ) (w : List α) :
    List.wordConv f (fun u ↦ c * g u) w = c * List.wordConv f g w := by
  induction w generalizing f with
  | nil => simp; ring
  | cons a w ih =>
    rw [List.wordConv_cons, List.wordConv_cons, ih (fun u ↦ f (a :: u))]
    ring

instance instAddCommGroup : AddCommGroup (Mould α) where
  add_assoc M N P := by ext w; simp [add_assoc]
  zero_add M := by ext w; simp
  add_zero M := by ext w; simp
  nsmul := (· • ·)
  nsmul_zero M := by ext w; simp
  nsmul_succ n M := by ext w; simp; ring
  zsmul := (· • ·)
  zsmul_zero' M := by ext w; simp
  zsmul_succ' n M := by ext w; simp; ring
  zsmul_neg' n M := by ext w; simp; ring
  neg_add_cancel M := by ext w; simp
  add_comm M N := by ext w; simp [add_comm]

instance instModule : Module ℂ (Mould α) where
  one_smul M := by ext w; simp
  mul_smul c d M := by ext w; simp [mul_assoc]
  smul_zero c := by ext w; simp
  smul_add c M N := by ext w; simp [mul_add]
  add_smul c d M := by ext w; simp [add_mul]
  zero_smul M := by ext w; simp

instance instRing : Ring (Mould α) where
  mul_assoc M N P := by ext w; exact wordConv_assoc M N P w
  one_mul M := by ext w; exact wordConv_one_left M w
  mul_one M := by ext w; exact wordConv_one_right M w
  zero_mul M := by ext w; exact wordConv_zero_left M w
  mul_zero M := by ext w; exact wordConv_zero_right M w
  left_distrib M N P := by ext w; exact wordConv_add_right M N P w
  right_distrib M N P := by ext w; exact wordConv_add_left M N P w
  natCast n := ⟨fun w ↦ if w = [] then (n : ℂ) else 0⟩
  natCast_zero := by
    ext w
    change (if w = [] then ((0 : ℕ) : ℂ) else 0) = (0 : Mould α) w
    simp
  natCast_succ n := by
    ext w
    change (if w = [] then ((n + 1 : ℕ) : ℂ) else 0) =
      (if w = [] then (n : ℂ) else 0) + (1 : Mould α) w
    rw [one_apply]
    split_ifs <;> simp
  intCast n := ⟨fun w ↦ if w = [] then (n : ℂ) else 0⟩
  intCast_ofNat n := by
    ext w
    change (if w = [] then ((n : ℤ) : ℂ) else 0) = (if w = [] then (n : ℂ) else 0)
    simp
  intCast_negSucc n := by
    ext w
    change (if w = [] then ((Int.negSucc n : ℤ) : ℂ) else 0) =
      -(if w = [] then ((n + 1 : ℕ) : ℂ) else 0)
    split_ifs <;> simp

instance instAlgebra : Algebra ℂ (Mould α) where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : Mould α)
      map_one' := by simp
      map_mul' := fun c d ↦ by
        ext w
        change ((c * d) • (1 : Mould α)) w = ((c • (1 : Mould α)) * (d • (1 : Mould α))) w
        rw [smul_apply, one_apply, mul_apply]
        have h1 : (⇑(c • (1 : Mould α))) = fun u ↦ if u = [] then c else 0 := by
          funext u; rw [smul_apply, one_apply]; split_ifs <;> simp
        have h2 : (⇑(d • (1 : Mould α))) = fun u ↦ if u = [] then d else 0 := by
          funext u; rw [smul_apply, one_apply]; split_ifs <;> simp
        rw [h1, h2]
        cases w with
        | nil => simp
        | cons a w =>
          rw [List.wordConv_cons]
          simp [wordConv_zero_left]
      map_zero' := by simp
      map_add' := fun c d ↦ by rw [add_smul] }
  commutes' c M := by
    ext w
    change ((c • (1 : Mould α)) * M) w = (M * (c • (1 : Mould α))) w
    rw [mul_apply, mul_apply]
    change List.wordConv (fun u ↦ c * (1 : Mould α) u) M w =
      List.wordConv M (fun u ↦ c * (1 : Mould α) u) w
    rw [wordConv_const_mul_left, wordConv_const_mul_right]
    have h1 : List.wordConv (1 : Mould α) M w = M w := wordConv_one_left M w
    have h2 : List.wordConv M (1 : Mould α) w = M w := wordConv_one_right M w
    rw [h1, h2]
  smul_def' c M := by
    ext w
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, smul_apply, mul_apply]
    change c * M w = List.wordConv (fun u ↦ c * (1 : Mould α) u) M w
    rw [wordConv_const_mul_left]
    change c * M w = c * ((1 : Mould α) * M) w
    rw [one_mul]

@[simp] theorem pow_nil_of_zero_nil {M : Mould α} (hM : M [] = 0) {k : ℕ} (hk : k ≠ 0) :
    (M ^ k) [] = 0 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k =>
    rw [pow_succ, mul_apply, List.wordConv_nil, hM, mul_zero]

@[simp] theorem pow_apply_eq_zero_of_length_lt {M : Mould α} (hM : M [] = 0) {k : ℕ}
    {w : List α} (hw : w.length < k) : (M ^ k) w = 0 := by
  induction k generalizing w with
  | zero => exact absurd hw (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ, mul_apply, List.wordConv_def]
    refine List.sum_eq_zero fun x hx ↦ ?_
    simp only [List.mem_map, Prod.exists] at hx
    rcases hx with ⟨u, v, huv, rfl⟩
    have happ := List.append_eq_of_mem_wordSplits huv
    have hlen : u.length + v.length = w.length := by rw [← List.length_append, happ]
    by_cases hv : v = []
    · subst hv; rw [hM, mul_zero]
    · have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
      rw [ih (by omega), zero_mul]

/-- The single-letter indicator mould `I_c` supported on the length-1 word `[c]`. -/
def letterMould [DecidableEq α] (c : α) : Mould α :=
  ⟨fun w ↦ if w = [c] then 1 else 0⟩

@[simp] theorem letterMould_apply [DecidableEq α] (c : α) (w : List α) :
    letterMould c w = if w = [c] then 1 else 0 := rfl

theorem letterMould_mul [DecidableEq α] (c : α) (M : Mould α) (w : List α) :
    (letterMould c * M) w = match w with | a :: u => if a = c then M u else 0 | [] => 0 := by
  cases w with
  | nil => simp [mul_apply]
  | cons a w =>
    rw [mul_apply, List.wordConv_cons]
    have h0 : letterMould c [] = 0 := by simp
    rw [h0, zero_mul, zero_add]
    have hcongr : (fun u : List α ↦ letterMould c (a :: u)) =
        fun u ↦ (if a = c then (1 : ℂ) else 0) * (if u = [] then 1 else 0) := by
      funext u
      rw [letterMould_apply]
      cases u with
      | nil => simp [eq_comm]
      | cons b u => simp
    rw [hcongr, wordConv_const_mul_left, wordConv_one_left]
    by_cases ha : a = c <;> simp [ha]

theorem mul_letterMould [DecidableEq α] (M : Mould α) (c : α) (w : List α) :
    (M * letterMould c) w =
      if w ≠ [] ∧ w.getLast? = some c then M w.dropLast else 0 := by
  cases w using List.reverseRecOn with
  | nil => simp [mul_apply]
  | append_singleton w a =>
    have hne : w ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a [])
    have hlast : (w ++ [a]).getLast? = some a := by simp
    have hdrop : (w ++ [a]).dropLast = w := List.dropLast_concat
    rw [mul_apply_fin]
    let idx : Fin ((w ++ [a]).length + 1) :=
      ⟨w.length, by rw [List.length_append, List.length_singleton]; omega⟩
    rw [Finset.sum_eq_single idx]
    · have ht : (w ++ [a]).take idx.val = w := by simp [idx]
      have hd : (w ++ [a]).drop idx.val = [a] := by simp [idx]
      rw [ht, hd, letterMould_apply]
      by_cases ha : a = c
      · subst ha
        simp [hne, hdrop]
      · simp [hne, hlast, eq_comm (a := a)]
    · intro i _ hi
      have hne_c : (w ++ [a]).drop i.val ≠ [c] := by
        intro heq
        have hlen := congrArg List.length heq
        simp only [List.length_drop, List.length_append, List.length_singleton] at hlen
        have hi_lt : i.val < (w ++ [a]).length + 1 := i.isLt
        simp only [List.length_append, List.length_singleton] at hi_lt
        have hval : i.val = w.length := by omega
        exact hi (Fin.ext hval)
      rw [letterMould_apply, ite_eq_right hne_c, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ idx) hmem

/-- The uniform length-1 indicator mould `I` assigning `1` to words of length `1` and `0`
otherwise. -/
def unitMould (α : Type*) : Mould α :=
  ⟨fun w ↦ if w.length = 1 then 1 else 0⟩

@[simp] theorem unitMould_apply (w : List α) :
    unitMould α w = if w.length = 1 then 1 else 0 := rfl

theorem mul_unitMould (M : Mould α) (w : List α) :
    (M * unitMould α) w = if w = [] then 0 else M w.dropLast := by
  cases w using List.reverseRecOn with
  | nil => simp [mul_apply]
  | append_singleton w a =>
    have hne : w ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a [])
    have hdrop : (w ++ [a]).dropLast = w := List.dropLast_concat
    rw [mul_apply_fin]
    let idx : Fin ((w ++ [a]).length + 1) :=
      ⟨w.length, by rw [List.length_append, List.length_singleton]; omega⟩
    rw [Finset.sum_eq_single idx]
    · have ht : (w ++ [a]).take idx.val = w := by simp [idx]
      have hd : (w ++ [a]).drop idx.val = [a] := by simp [idx]
      rw [ht, hd, unitMould_apply]
      simp [hne, hdrop]
    · intro i _ hi
      have hlen : ((w ++ [a]).drop i.val).length ≠ 1 := by
        simp only [List.length_drop, List.length_append, List.length_singleton]
        have hi_lt : i.val < (w ++ [a]).length + 1 := i.isLt
        simp only [List.length_append, List.length_singleton] at hi_lt
        have hval : i.val ≠ w.length := fun h ↦ hi (Fin.ext h)
        omega
      rw [unitMould_apply, ite_eq_right hlen, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ idx) hmem

theorem unitMould_mul (M : Mould α) (w : List α) :
    (unitMould α * M) w = match w with | _ :: u => M u | [] => 0 := by
  cases w with
  | nil => simp [mul_apply]
  | cons a w =>
    rw [mul_apply, List.wordConv_cons, unitMould_apply]
    simp only [List.length_nil, zero_ne_one, ↓reduceIte, zero_mul, zero_add]
    have hcongr : (fun u : List α ↦ unitMould α (a :: u)) =
        fun u ↦ if u = [] then (1 : ℂ) else 0 := by
      funext u
      cases u <;> simp
    rw [hcongr, wordConv_one_left]

/-- A mould is supported on alphabet `A` if it vanishes on all words containing a letter outside
`A`. -/
def SupportedOn (A : Set α) (M : Mould α) : Prop :=
  ∀ w : List α, (∃ x ∈ w, x ∉ A) → M w = 0

@[simp] theorem supportedOn_iff {A : Set α} {M : Mould α} :
    SupportedOn A M ↔ ∀ w : List α, (∃ x ∈ w, x ∉ A) → M w = 0 := Iff.rfl

end Algebra

end Mould

end Papers.arxiv_2601_05382
