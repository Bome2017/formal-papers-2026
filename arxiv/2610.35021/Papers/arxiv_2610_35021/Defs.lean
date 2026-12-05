module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Multiple
   harmonic star sums involving central binomial coefficients as weights", arXiv:2610.35021
   (v1), https://arxiv.org/abs/2610.35021. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import PaperLib.NumberTheory.MultipleZeta.SeqHarmonicSum
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Canonical-Carrier Bridges (`arXiv:2610.35021v1`)

Formalizes the finite multiple harmonic sums, multiple harmonic star sums, multiple $t$-harmonic
sums, multiple $t$-harmonic star sums, and weighted multiple star sums from Section 1 of Karl
Dilcher and Christophe Vignat, *Multiple harmonic star sums involving central binomial coefficients
as weights* (`arXiv:2610.35021v1`, `harmonic4.tex`), bridging
monotone-index sums $1 \le k_1 \le \dots \le k_r \le n$ with `MultipleZeta.seqHarmonicSum`,
`MultipleZeta.seqHarmonicStarSum`, `MultipleZeta.unsignedHarmonicStar`, `Harmonic.oddHarmonic`,
and `harmonic`.

## Main declarations

- `Papers.arxiv_2610_35021.harmonic_cast_eq_genHarmonic`,
  `Papers.arxiv_2610_35021.harmonic_cast_eq_sum_Icc`: bridges between `Mathlib`'s `harmonic`
  and `Harmonic.genHarmonic` / `Finset.Icc 1 n` sums.
- `Papers.arxiv_2610_35021.multipleHarmonicSum`,
  `Papers.arxiv_2610_35021.multipleHarmonicStarSum`: finite multiple harmonic and star sums
  $H_n(s_1, \dots, s_r)$ and $H_n^\star(s_1, \dots, s_r)$ with monotone-tuple characterizations
  and bridges to `MultipleZeta.multipleHarmonic` and `MultipleZeta.unsignedHarmonicStar`.
- `Papers.arxiv_2610_35021.multipleTHarmonicSum`,
  `Papers.arxiv_2610_35021.multipleTHarmonicStarSum`: finite multiple $t$-harmonic and
  $t$-harmonic star sums $t_n(s_1, \dots, s_r)$ and $t_n^\star(s_1, \dots, s_r)$ with monotone-tuple
  characterizations and `Harmonic.oddHarmonic` depth-$1$ bridges.
- `Papers.arxiv_2610_35021.weightedStarSum`: weighted star sum
  $\sum_{1 \le k_1 \le \dots \le k_r \le n} w(k_1) g(k_1) \cdots g(k_r)$ with recursive and
  monotone-tuple characterizations.

## Source correspondence

- Equation `\eqref{1.1}` (`harmonic4.tex:68`): `harmonic_cast_eq_genHarmonic`,
  `harmonic_cast_eq_sum_Icc`.
- Equation `\eqref{1.2}` (`harmonic4.tex:76`): `multipleHarmonicSum`.
- Equation `\eqref{1.3}` (`harmonic4.tex:81`): `multipleHarmonicStarSum`.
- Equation `\eqref{1.4}` (`harmonic4.tex:87-90`): `multipleTHarmonicSum`,
  `multipleTHarmonicStarSum`.

## Formalization notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2610_35021

open Finset

section ReversedSequenceBridges

private lemma strictAnti_rev_of_strictMono {n r : ℕ} {k : Fin r → Fin n} (hk : StrictMono k) :
    StrictAnti (fun i : Fin r ↦ k i.rev) := fun _ _ hij ↦ hk (Fin.rev_lt_rev.mpr hij)

private lemma antitone_rev_of_monotone {n r : ℕ} {k : Fin r → Fin n} (hk : Monotone k) :
    Antitone (fun i : Fin r ↦ k i.rev) := fun _ _ hij ↦ hk (Fin.rev_le_rev.mpr hij)

private def strictMonoLenEquiv {n a b : ℕ} (h : a = b) :
    {k : Fin a → Fin n // StrictMono k} ≃ {k : Fin b → Fin n // StrictMono k} where
  toFun k := ⟨fun i ↦ k.1 (i.cast h.symm), fun _ _ hij ↦ k.2 hij⟩
  invFun k := ⟨fun i ↦ k.1 (i.cast h), fun _ _ hij ↦ k.2 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def strictAntiLenEquiv {n a b : ℕ} (h : a = b) :
    {k : Fin a → Fin n // StrictAnti k} ≃ {k : Fin b → Fin n // StrictAnti k} where
  toFun k := ⟨fun i ↦ k.1 (i.cast h.symm), fun _ _ hij ↦ k.2 hij⟩
  invFun k := ⟨fun i ↦ k.1 (i.cast h), fun _ _ hij ↦ k.2 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def monotoneLenEquiv {n a b : ℕ} (h : a = b) :
    {k : Fin a → Fin n // Monotone k} ≃ {k : Fin b → Fin n // Monotone k} where
  toFun k := ⟨fun i ↦ k.1 (i.cast h.symm), fun _ _ hij ↦ k.2 hij⟩
  invFun k := ⟨fun i ↦ k.1 (i.cast h), fun _ _ hij ↦ k.2 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def antitoneLenEquiv {n a b : ℕ} (h : a = b) :
    {k : Fin a → Fin n // Antitone k} ≃ {k : Fin b → Fin n // Antitone k} where
  toFun k := ⟨fun i ↦ k.1 (i.cast h.symm), fun _ _ hij ↦ k.2 hij⟩
  invFun k := ⟨fun i ↦ k.1 (i.cast h), fun _ _ hij ↦ k.2 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reversing the list in `MultipleZeta.seqHarmonicSum` expresses it as a sum over strictly
monotone tuples `1 ≤ k₁ < ... < kᵣ ≤ n`. -/
theorem seqHarmonicSum_reverse_eq_sum_strictMono {R : Type*} [CommSemiring R] (n : ℕ)
    (fs : List (ℕ → R)) :
    MultipleZeta.seqHarmonicSum n fs.reverse =
      ∑ k : {k : Fin fs.length → Fin n // StrictMono k},
        ∏ i : Fin fs.length, fs[i] ((k.1 i : ℕ) + 1) := by
  rw [MultipleZeta.seqHarmonicSum_eq_sum_strictAnti]
  let e : {k : Fin fs.length → Fin n // StrictMono k} ≃
      {k : Fin fs.reverse.length → Fin n // StrictAnti k} :=
    { toFun := fun k ↦
        ⟨fun i ↦ k.1 (i.cast fs.length_reverse).rev,
          fun _ _ hij ↦ strictAnti_rev_of_strictMono k.2 hij⟩
      invFun := fun k ↦
        ⟨fun i ↦ k.1 (i.rev.cast fs.length_reverse.symm),
          fun _ _ hij ↦ k.2 (by simpa [Fin.rev_lt_rev] using hij)⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by
        simp [Fin.cast_cast, Fin.rev_rev])
      right_inv := fun k ↦ Subtype.ext (funext fun i ↦ by
        simp [Fin.cast_cast, Fin.rev_rev]) }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Equiv.prod_comp (finCongr fs.length_reverse.symm) _, ← Equiv.prod_comp Fin.revPerm _]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hlen : fs.reverse.length = fs.length := fs.length_reverse
  have hi : (i : ℕ) < fs.length := i.isLt
  have hrev : fs.reverse[(i.rev.cast fs.length_reverse.symm : Fin fs.reverse.length)] =
      fs[i] := by
    simp only [Fin.getElem_fin, Fin.val_cast, Fin.val_rev]
    rw [List.getElem_reverse (by omega)]
    congr 1
    omega
  have hidx : (finCongr fs.length_reverse.symm) (Fin.revPerm i) =
      (i.rev.cast fs.length_reverse.symm : Fin fs.reverse.length) := rfl
  rw [hidx, hrev]
  simp [e]

/-- Reversing the list in `MultipleZeta.seqHarmonicStarSum` expresses it as a sum over monotone
tuples `1 ≤ k₁ ≤ ... ≤ kᵣ ≤ n`. -/
theorem seqHarmonicStarSum_reverse_eq_sum_monotone {R : Type*} [CommSemiring R] (n : ℕ)
    (fs : List (ℕ → R)) :
    MultipleZeta.seqHarmonicStarSum n fs.reverse =
      ∑ k : {k : Fin fs.length → Fin n // Monotone k},
        ∏ i : Fin fs.length, fs[i] ((k.1 i : ℕ) + 1) := by
  rw [MultipleZeta.seqHarmonicStarSum_eq_sum_antitone]
  let e : {k : Fin fs.length → Fin n // Monotone k} ≃
      {k : Fin fs.reverse.length → Fin n // Antitone k} :=
    { toFun := fun k ↦
        ⟨fun i ↦ k.1 (i.cast fs.length_reverse).rev,
          fun _ _ hij ↦ antitone_rev_of_monotone k.2 hij⟩
      invFun := fun k ↦
        ⟨fun i ↦ k.1 (i.rev.cast fs.length_reverse.symm),
          fun _ _ hij ↦ k.2 (by simpa [Fin.rev_le_rev] using hij)⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by
        simp [Fin.cast_cast, Fin.rev_rev])
      right_inv := fun k ↦ Subtype.ext (funext fun i ↦ by
        simp [Fin.cast_cast, Fin.rev_rev]) }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Equiv.prod_comp (finCongr fs.length_reverse.symm) _, ← Equiv.prod_comp Fin.revPerm _]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hlen : fs.reverse.length = fs.length := fs.length_reverse
  have hi : (i : ℕ) < fs.length := i.isLt
  have hrev : fs.reverse[(i.rev.cast fs.length_reverse.symm : Fin fs.reverse.length)] =
      fs[i] := by
    simp only [Fin.getElem_fin, Fin.val_cast, Fin.val_rev]
    rw [List.getElem_reverse (by omega)]
    congr 1
    omega
  have hidx : (finCongr fs.length_reverse.symm) (Fin.revPerm i) =
      (i.rev.cast fs.length_reverse.symm : Fin fs.reverse.length) := rfl
  rw [hidx, hrev]
  simp [e]

private lemma seqHarmonicSum_reverse_map_eq_sum_strictMono {R : Type*} [CommSemiring R]
    (n : ℕ) (s : List ℕ) (f : ℕ → ℕ → R) :
    MultipleZeta.seqHarmonicSum n (s.reverse.map f) =
      ∑ k : {k : Fin s.length → Fin n // StrictMono k},
        ∏ i : Fin s.length, f s[i] ((k.1 i : ℕ) + 1) := by
  have hmap : s.reverse.map f = (s.map f).reverse := List.map_reverse
  rw [hmap, seqHarmonicSum_reverse_eq_sum_strictMono]
  have hlen : (s.map f).length = s.length := List.length_map f
  refine Fintype.sum_equiv (strictMonoLenEquiv hlen) (M := R) _ _ fun k ↦ ?_
  refine Fintype.prod_equiv (finCongr hlen) (M := R) _ _ fun i ↦ ?_
  simp [strictMonoLenEquiv, finCongr_apply]

private lemma seqHarmonicStarSum_reverse_map_eq_sum_monotone {R : Type*} [CommSemiring R]
    (n : ℕ) (s : List ℕ) (f : ℕ → ℕ → R) :
    MultipleZeta.seqHarmonicStarSum n (s.reverse.map f) =
      ∑ k : {k : Fin s.length → Fin n // Monotone k},
        ∏ i : Fin s.length, f s[i] ((k.1 i : ℕ) + 1) := by
  have hmap : s.reverse.map f = (s.map f).reverse := List.map_reverse
  rw [hmap, seqHarmonicStarSum_reverse_eq_sum_monotone]
  have hlen : (s.map f).length = s.length := List.length_map f
  refine Fintype.sum_equiv (monotoneLenEquiv hlen) (M := R) _ _ fun k ↦ ?_
  refine Fintype.prod_equiv (finCongr hlen) (M := R) _ _ fun i ↦ ?_
  simp [monotoneLenEquiv, finCongr_apply]

end ReversedSequenceBridges

section HarmonicNumbers

/-- Real cast of `Mathlib`'s `harmonic n` equals `Harmonic.genHarmonic n 1`. -/
theorem harmonic_cast_eq_genHarmonic (n : ℕ) :
    (harmonic n : ℝ) = Harmonic.genHarmonic n 1 :=
  (Harmonic.genHarmonic_one n).symm

/-- Real cast of `Mathlib`'s `harmonic n` equals $\sum_{k=1}^n \frac{1}{k}$. -/
theorem harmonic_cast_eq_sum_Icc (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  rw [harmonic_cast_eq_genHarmonic, Harmonic.genHarmonic_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_neg_one, one_div]

end HarmonicNumbers

section MultipleHarmonicAndT

/-- The finite multiple harmonic sum
$H_n(s_1, \dots, s_r) = \sum_{1 \le k_1 < \cdots < k_r \le n} \frac{1}{k_1^{s_1} \cdots k_r^{s_r}}$,
defined via `MultipleZeta.seqHarmonicSum` on the reversed sequence list. -/
noncomputable def multipleHarmonicSum (n : ℕ) (s : List ℕ) : ℝ :=
  MultipleZeta.seqHarmonicSum n (s.reverse.map fun e k ↦ (1 : ℝ) / (k : ℝ) ^ e)

/-- Definitional formula for `multipleHarmonicSum`. -/
theorem multipleHarmonicSum_def (n : ℕ) (s : List ℕ) :
    multipleHarmonicSum n s =
      MultipleZeta.seqHarmonicSum n (s.reverse.map fun e k ↦ (1 : ℝ) / (k : ℝ) ^ e) := by
  rfl

/-- At empty exponent list, `multipleHarmonicSum` equals $1$. -/
@[simp, grind =]
theorem multipleHarmonicSum_nil (n : ℕ) : multipleHarmonicSum n [] = 1 := by
  simp [multipleHarmonicSum]

/-- At $n = 0$ and nonempty $s$, `multipleHarmonicSum` vanishes. -/
theorem multipleHarmonicSum_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) :
    multipleHarmonicSum 0 s = 0 := by
  rw [multipleHarmonicSum_def]
  exact MultipleZeta.seqHarmonicSum_zero_of_ne_nil (by simp [hs])

/-- Depth-$1$ evaluation of `multipleHarmonicSum`. -/
theorem multipleHarmonicSum_singleton (n e : ℕ) :
    multipleHarmonicSum n [e] = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ e := by
  simp [multipleHarmonicSum]

/-- Monotone-tuple representation of `multipleHarmonicSum`:
$H_n(s_1, \dots, s_r) = \sum_{1 \le k_1 < \cdots < k_r \le n} \prod_{i=1}^r k_i^{-s_i}$. -/
theorem multipleHarmonicSum_eq_sum_strictMono (n : ℕ) (s : List ℕ) :
    multipleHarmonicSum n s =
      ∑ k : {k : Fin s.length → Fin n // StrictMono k},
        ∏ i : Fin s.length, (1 : ℝ) / (((k.1 i : ℕ) + 1 : ℝ) ^ s[i]) := by
  simpa [multipleHarmonicSum_def] using
    seqHarmonicSum_reverse_map_eq_sum_strictMono n s fun e k ↦ (1 : ℝ) / (k : ℝ) ^ e

/-- Recursive outer-index decomposition of `multipleHarmonicSum` on equal exponents `{e}^(r+1)`. -/
theorem multipleHarmonicSum_replicate_succ (n r e : ℕ) :
    multipleHarmonicSum n (List.replicate (r + 1) e) =
      ∑ j ∈ Finset.Icc 1 n,
        (1 / (j : ℝ) ^ e) * multipleHarmonicSum (j - 1) (List.replicate r e) := by
  rw [multipleHarmonicSum_def, List.reverse_replicate, List.replicate_succ, List.map_cons,
    List.map_replicate, MultipleZeta.seqHarmonicSum_cons]
  simp_rw [multipleHarmonicSum_def, List.reverse_replicate, List.map_replicate]

/-- Upper-endpoint recurrence for `multipleHarmonicSum` on equal exponents `{e}^(r+1)`. -/
theorem multipleHarmonicSum_succ_upper (n r e : ℕ) :
    multipleHarmonicSum (n + 1) (List.replicate (r + 1) e) =
      multipleHarmonicSum n (List.replicate (r + 1) e) +
        (1 / ((n + 1 : ℕ) : ℝ) ^ e) * multipleHarmonicSum n (List.replicate r e) := by
  rw [multipleHarmonicSum_def, multipleHarmonicSum_def, multipleHarmonicSum_def]
  simp only [List.reverse_replicate, List.map_replicate]
  exact MultipleZeta.seqHarmonicSum_succ n _ _

/-- Bridge between `multipleHarmonicSum` and `MultipleZeta.multipleHarmonic` on positive
exponent lists. -/
theorem multipleHarmonicSum_eq_multipleHarmonic (n : ℕ) (s : List ℕ) (hs : ∀ c ∈ s, 1 ≤ c) :
    multipleHarmonicSum n s =
      MultipleZeta.multipleHarmonic n
        (MultipleZeta.SignedIndex.ofPosList s.reverse (by simpa using hs)) := by
  let f : ℕ → ℕ → ℝ := fun e k ↦ (1 : ℝ) / (k : ℝ) ^ e
  rw [multipleHarmonicSum_def]
  change MultipleZeta.seqHarmonicSum n (s.reverse.map f) = _
  rw [MultipleZeta.seqHarmonicSum_eq_sum_strictAnti, MultipleZeta.multipleHarmonic_def]
  have hlen : (s.reverse.map f).length =
      (MultipleZeta.SignedIndex.ofPosList s.reverse (by simpa using hs)).length := by
    simp [MultipleZeta.SignedIndex.length_ofPosList]
  refine Fintype.sum_equiv (strictAntiLenEquiv hlen) (M := ℝ) _ _ fun k ↦ ?_
  refine Fintype.prod_equiv (finCongr hlen) (M := ℝ) _ _ fun i ↦ ?_
  have hi : (i : ℕ) < s.reverse.length := by
    simpa [List.length_map] using i.isLt
  have hsgn : (MultipleZeta.SignedIndex.ofPosList s.reverse (by simpa using hs))[
      (i.cast hlen)].sgn = 1 :=
    MultipleZeta.SignedIndex.getElem_ofPosList_sgn s.reverse (by simpa using hs) ⟨i.1, hi⟩
  have habs : (MultipleZeta.SignedIndex.ofPosList s.reverse (by simpa using hs))[
      (i.cast hlen)].abs = s.reverse[i.1] :=
    MultipleZeta.SignedIndex.getElem_ofPosList_abs s.reverse (by simpa using hs) ⟨i.1, hi⟩
  simp only [f, Fin.getElem_fin, List.getElem_map, Nat.cast_add, Nat.cast_one, finCongr_apply,
    Fin.val_cast, strictAntiLenEquiv]
  change 1 / ((k.1 i : ℕ) + 1 : ℝ) ^ s.reverse[i.1] =
    (MultipleZeta.SignedIndex.ofPosList s.reverse (by simpa using hs))[
      (i.cast hlen)].sgn ^ ((k.1 ((i.cast hlen).cast hlen.symm) : ℕ) + 1) /
      (((k.1 i : ℕ) + 1 : ℝ) ^
        (MultipleZeta.SignedIndex.ofPosList s.reverse (by simpa using hs))[
          (i.cast hlen)].abs)
  simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.getElem_fin, Fin.val_cast]
  simp only [Fin.getElem_fin, Fin.val_cast] at hsgn habs
  rw [hsgn, habs, one_pow]

/-- The finite multiple harmonic star sum
$H_n^\star(s_1, \dots, s_r) = \sum_{1 \le k_1 \le \cdots \le k_r \le n}
  \frac{1}{k_1^{s_1} \cdots k_r^{s_r}}$,
defined via `MultipleZeta.seqHarmonicStarSum` on the reversed sequence list. -/
noncomputable def multipleHarmonicStarSum (n : ℕ) (s : List ℕ) : ℝ :=
  MultipleZeta.seqHarmonicStarSum n (s.reverse.map fun e k ↦ (1 : ℝ) / (k : ℝ) ^ e)

/-- Definitional formula for `multipleHarmonicStarSum`. -/
theorem multipleHarmonicStarSum_def (n : ℕ) (s : List ℕ) :
    multipleHarmonicStarSum n s =
      MultipleZeta.seqHarmonicStarSum n (s.reverse.map fun e k ↦ (1 : ℝ) / (k : ℝ) ^ e) := by
  rfl

/-- At empty exponent list, `multipleHarmonicStarSum` equals $1$. -/
@[simp, grind =]
theorem multipleHarmonicStarSum_nil (n : ℕ) : multipleHarmonicStarSum n [] = 1 := by
  simp [multipleHarmonicStarSum]

/-- At $n = 0$ and nonempty $s$, `multipleHarmonicStarSum` vanishes. -/
theorem multipleHarmonicStarSum_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) :
    multipleHarmonicStarSum 0 s = 0 := by
  rw [multipleHarmonicStarSum_def]
  exact MultipleZeta.seqHarmonicStarSum_zero_of_ne_nil (by simp [hs])

/-- Depth-$1$ evaluation of `multipleHarmonicStarSum`. -/
theorem multipleHarmonicStarSum_singleton (n e : ℕ) :
    multipleHarmonicStarSum n [e] = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ e := by
  simp [multipleHarmonicStarSum]

/-- Monotone-tuple representation of `multipleHarmonicStarSum`:
$H_n^\star(s_1, \dots, s_r) = \sum_{1 \le k_1 \le \cdots \le k_r \le n}
  \prod_{i=1}^r k_i^{-s_i}$. -/
theorem multipleHarmonicStarSum_eq_sum_monotone (n : ℕ) (s : List ℕ) :
    multipleHarmonicStarSum n s =
      ∑ k : {k : Fin s.length → Fin n // Monotone k},
        ∏ i : Fin s.length, (1 : ℝ) / (((k.1 i : ℕ) + 1 : ℝ) ^ s[i]) := by
  simpa [multipleHarmonicStarSum_def] using
    seqHarmonicStarSum_reverse_map_eq_sum_monotone n s fun e k ↦ (1 : ℝ) / (k : ℝ) ^ e

/-- Bridge between `multipleHarmonicStarSum` and `MultipleZeta.unsignedHarmonicStar`. -/
theorem multipleHarmonicStarSum_eq_unsignedHarmonicStar (n : ℕ) (s : List ℕ) :
    multipleHarmonicStarSum n s = MultipleZeta.unsignedHarmonicStar n s.reverse := by
  let f : ℕ → ℕ → ℝ := fun e k ↦ (1 : ℝ) / (k : ℝ) ^ e
  rw [multipleHarmonicStarSum_def]
  change MultipleZeta.seqHarmonicStarSum n (s.reverse.map f) = _
  rw [MultipleZeta.seqHarmonicStarSum_eq_sum_antitone, MultipleZeta.unsignedHarmonicStar_def]
  have hlen : (s.reverse.map f).length = s.reverse.length := List.length_map f
  refine Fintype.sum_equiv (antitoneLenEquiv hlen) (M := ℝ) _ _ fun k ↦ ?_
  refine Fintype.prod_equiv (finCongr hlen) (M := ℝ) _ _ fun i ↦ ?_
  simp [antitoneLenEquiv, f, finCongr_apply]

/-- On equal exponents, `multipleHarmonicStarSum` coincides with `MultipleZeta.unsignedHarmonicStar`
directly. -/
theorem multipleHarmonicStarSum_replicate_eq_unsignedHarmonicStar (n r e : ℕ) :
    multipleHarmonicStarSum n (List.replicate r e) =
      MultipleZeta.unsignedHarmonicStar n (List.replicate r e) := by
  rw [multipleHarmonicStarSum_eq_unsignedHarmonicStar, List.reverse_replicate]

/-- Recursive outer-index decomposition of `multipleHarmonicStarSum` on `{e}^(r+1)`. -/
theorem multipleHarmonicStarSum_replicate_succ (n r e : ℕ) :
    multipleHarmonicStarSum n (List.replicate (r + 1) e) =
      ∑ j ∈ Finset.Icc 1 n,
        (1 / (j : ℝ) ^ e) * multipleHarmonicStarSum j (List.replicate r e) := by
  rw [multipleHarmonicStarSum_def, List.reverse_replicate, List.replicate_succ, List.map_cons,
    List.map_replicate, MultipleZeta.seqHarmonicStarSum_cons]
  simp_rw [multipleHarmonicStarSum_def, List.reverse_replicate, List.map_replicate]

/-- The finite multiple $t$-harmonic sum
$t_n(s_1, \dots, s_r) = \sum_{1 \le k_1 < \cdots < k_r \le n}
  \frac{1}{(2k_1 - 1)^{s_1} \cdots (2k_r - 1)^{s_r}}$,
defined via `MultipleZeta.seqHarmonicSum`. -/
noncomputable def multipleTHarmonicSum (n : ℕ) (s : List ℕ) : ℝ :=
  MultipleZeta.seqHarmonicSum n (s.reverse.map fun e k ↦ (1 : ℝ) / (2 * (k : ℝ) - 1) ^ e)

/-- Definitional formula for `multipleTHarmonicSum`. -/
theorem multipleTHarmonicSum_def (n : ℕ) (s : List ℕ) :
    multipleTHarmonicSum n s =
      MultipleZeta.seqHarmonicSum n
        (s.reverse.map fun e k ↦ (1 : ℝ) / (2 * (k : ℝ) - 1) ^ e) := by
  rfl

/-- At empty exponent list, `multipleTHarmonicSum` equals $1$. -/
@[simp, grind =]
theorem multipleTHarmonicSum_nil (n : ℕ) : multipleTHarmonicSum n [] = 1 := by
  simp [multipleTHarmonicSum]

/-- At $n = 0$ and nonempty $s$, `multipleTHarmonicSum` vanishes. -/
theorem multipleTHarmonicSum_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) :
    multipleTHarmonicSum 0 s = 0 := by
  rw [multipleTHarmonicSum_def]
  exact MultipleZeta.seqHarmonicSum_zero_of_ne_nil (by simp [hs])

/-- Depth-$1$ evaluation of `multipleTHarmonicSum` equals `Harmonic.oddHarmonic`. -/
theorem multipleTHarmonicSum_singleton_eq_oddHarmonic (n e : ℕ) :
    multipleTHarmonicSum n [e] = Harmonic.oddHarmonic n e := by
  simp [multipleTHarmonicSum, Harmonic.oddHarmonic_natCast]

/-- Monotone-tuple representation of `multipleTHarmonicSum`:
$t_n(s_1, \dots, s_r) = \sum_{1 \le k_1 < \cdots < k_r \le n} \prod_{i=1}^r (2k_i - 1)^{-s_i}$. -/
theorem multipleTHarmonicSum_eq_sum_strictMono (n : ℕ) (s : List ℕ) :
    multipleTHarmonicSum n s =
      ∑ k : {k : Fin s.length → Fin n // StrictMono k},
        ∏ i : Fin s.length, (1 : ℝ) / ((2 * (((k.1 i : ℕ) + 1 : ℕ) : ℝ) - 1) ^ s[i]) :=
  seqHarmonicSum_reverse_map_eq_sum_strictMono n s
    fun e k ↦ (1 : ℝ) / (2 * (k : ℝ) - 1) ^ e

/-- Recursive outer-index decomposition of `multipleTHarmonicSum` on equal exponents `{e}^(r+1)`. -/
theorem multipleTHarmonicSum_replicate_succ (n r e : ℕ) :
    multipleTHarmonicSum n (List.replicate (r + 1) e) =
      ∑ j ∈ Finset.Icc 1 n,
        (1 / (2 * (j : ℝ) - 1) ^ e) * multipleTHarmonicSum (j - 1) (List.replicate r e) := by
  rw [multipleTHarmonicSum_def, List.reverse_replicate, List.replicate_succ, List.map_cons,
    List.map_replicate, MultipleZeta.seqHarmonicSum_cons]
  simp_rw [multipleTHarmonicSum_def, List.reverse_replicate, List.map_replicate]

/-- Upper-endpoint recurrence for `multipleTHarmonicSum` on equal exponents `{e}^(r+1)`. -/
theorem multipleTHarmonicSum_succ_upper (n r e : ℕ) :
    multipleTHarmonicSum (n + 1) (List.replicate (r + 1) e) =
      multipleTHarmonicSum n (List.replicate (r + 1) e) +
        (1 / (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ e) * multipleTHarmonicSum n (List.replicate r e) := by
  rw [multipleTHarmonicSum_def, multipleTHarmonicSum_def, multipleTHarmonicSum_def]
  simp only [List.reverse_replicate, List.map_replicate]
  exact MultipleZeta.seqHarmonicSum_succ n _ _

/-- The finite multiple $t$-harmonic star sum
$t_n^\star(s_1, \dots, s_r) = \sum_{1 \le k_1 \le \cdots \le k_r \le n}
  \frac{1}{(2k_1 - 1)^{s_1} \cdots (2k_r - 1)^{s_r}}$,
defined via `MultipleZeta.seqHarmonicStarSum`. -/
noncomputable def multipleTHarmonicStarSum (n : ℕ) (s : List ℕ) : ℝ :=
  MultipleZeta.seqHarmonicStarSum n (s.reverse.map fun e k ↦ (1 : ℝ) / (2 * (k : ℝ) - 1) ^ e)

/-- Definitional formula for `multipleTHarmonicStarSum`. -/
theorem multipleTHarmonicStarSum_def (n : ℕ) (s : List ℕ) :
    multipleTHarmonicStarSum n s =
      MultipleZeta.seqHarmonicStarSum n
        (s.reverse.map fun e k ↦ (1 : ℝ) / (2 * (k : ℝ) - 1) ^ e) := by
  rfl

/-- At empty exponent list, `multipleTHarmonicStarSum` equals $1$. -/
@[simp, grind =]
theorem multipleTHarmonicStarSum_nil (n : ℕ) : multipleTHarmonicStarSum n [] = 1 := by
  simp [multipleTHarmonicStarSum]

/-- At $n = 0$ and nonempty $s$, `multipleTHarmonicStarSum` vanishes. -/
theorem multipleTHarmonicStarSum_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) :
    multipleTHarmonicStarSum 0 s = 0 := by
  rw [multipleTHarmonicStarSum_def]
  exact MultipleZeta.seqHarmonicStarSum_zero_of_ne_nil (by simp [hs])

/-- Depth-$1$ evaluation of `multipleTHarmonicStarSum` equals `Harmonic.oddHarmonic`. -/
theorem multipleTHarmonicStarSum_singleton_eq_oddHarmonic (n e : ℕ) :
    multipleTHarmonicStarSum n [e] = Harmonic.oddHarmonic n e := by
  simp [multipleTHarmonicStarSum, Harmonic.oddHarmonic_natCast]

/-- Monotone-tuple representation of `multipleTHarmonicStarSum`:
$t_n^\star(s_1, \dots, s_r) = \sum_{1 \le k_1 \le \cdots \le k_r \le n}
  \prod_{i=1}^r (2k_i - 1)^{-s_i}$. -/
theorem multipleTHarmonicStarSum_eq_sum_monotone (n : ℕ) (s : List ℕ) :
    multipleTHarmonicStarSum n s =
      ∑ k : {k : Fin s.length → Fin n // Monotone k},
        ∏ i : Fin s.length, (1 : ℝ) / ((2 * (((k.1 i : ℕ) + 1 : ℕ) : ℝ) - 1) ^ s[i]) :=
  seqHarmonicStarSum_reverse_map_eq_sum_monotone n s
    fun e k ↦ (1 : ℝ) / (2 * (k : ℝ) - 1) ^ e

/-- Recursive outer-index decomposition of `multipleTHarmonicStarSum` on `{e}^(r+1)`. -/
theorem multipleTHarmonicStarSum_replicate_succ (n r e : ℕ) :
    multipleTHarmonicStarSum n (List.replicate (r + 1) e) =
      ∑ j ∈ Finset.Icc 1 n,
        (1 / (2 * (j : ℝ) - 1) ^ e) * multipleTHarmonicStarSum j (List.replicate r e) := by
  rw [multipleTHarmonicStarSum_def, List.reverse_replicate, List.replicate_succ, List.map_cons,
    List.map_replicate, MultipleZeta.seqHarmonicStarSum_cons]
  simp_rw [multipleTHarmonicStarSum_def, List.reverse_replicate, List.map_replicate]

end MultipleHarmonicAndT

section WeightedStarSums

/-- The weighted multiple star sum
$\sum_{1 \le k_1 \le \dots \le k_r \le n} w(k_1) g(k_1) \cdots g(k_r)$ for $r \ge 1$ (and $0$
when $r = 0$), expressed via `MultipleZeta.seqHarmonicStarSum`. -/
def weightedStarSum {R : Type*} [Semiring R] (n r : ℕ) (w g : ℕ → R) : R :=
  match r with
  | 0 => 0
  | r' + 1 => MultipleZeta.seqHarmonicStarSum n (List.replicate r' g ++ [fun k ↦ w k * g k])

/-- Definitional formula for `weightedStarSum` at positive depth `r + 1`. -/
theorem weightedStarSum_succ_def {R : Type*} [Semiring R] (n r : ℕ) (w g : ℕ → R) :
    weightedStarSum n (r + 1) w g =
      MultipleZeta.seqHarmonicStarSum n (List.replicate r g ++ [fun k ↦ w k * g k]) := by
  rfl

/-- At depth $0$, `weightedStarSum` vanishes. -/
@[simp, grind =]
theorem weightedStarSum_zero {R : Type*} [Semiring R] (n : ℕ) (w g : ℕ → R) :
    weightedStarSum n 0 w g = 0 := by
  rfl

/-- At depth $1$, `weightedStarSum` is $\sum_{k=1}^n w(k) g(k)$. -/
theorem weightedStarSum_one {R : Type*} [Semiring R] (n : ℕ) (w g : ℕ → R) :
    weightedStarSum n 1 w g = ∑ k ∈ Finset.Icc 1 n, w k * g k := by
  simp [weightedStarSum]

/-- Outer-index recurrence for `weightedStarSum` at positive depth $r \ge 1$:
peels off the largest summation index $j = k_{r+1}$. -/
theorem weightedStarSum_succ_of_pos {R : Type*} [Semiring R] (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (w g : ℕ → R) :
    weightedStarSum n (r + 1) w g =
      ∑ j ∈ Finset.Icc 1 n, g j * weightedStarSum j r w g := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  rw [weightedStarSum_succ_def, List.replicate_succ, List.cons_append,
    MultipleZeta.seqHarmonicStarSum_cons]
  rfl

/-- At positive depth $r \ge 1$, `weightedStarSum` equals the sum over monotone tuples
$1 \le k_1 \le \dots \le k_r \le n$ with weight $w(k_1)$ on the smallest index $k_1$. -/
theorem weightedStarSum_eq_sum_monotone {R : Type*} [CommSemiring R] (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (w g : ℕ → R) :
    weightedStarSum n r w g =
      ∑ k : {k : Fin r → Fin n // Monotone k},
        w ((k.1 ⟨0, hr⟩ : ℕ) + 1) * ∏ i : Fin r, g ((k.1 i : ℕ) + 1) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  let fs : List (ℕ → R) := (fun k ↦ w k * g k) :: List.replicate r' g
  have hrev : fs.reverse = List.replicate r' g ++ [fun k ↦ w k * g k] := by
    simp [fs]
  have hlen : fs.length = r' + 1 := by simp [fs]
  rw [weightedStarSum_succ_def, ← hrev, seqHarmonicStarSum_reverse_eq_sum_monotone]
  refine Fintype.sum_equiv (monotoneLenEquiv hlen) (M := R) _ _ fun k ↦ ?_
  have hprod : ∏ i : Fin fs.length, fs[i] ((k.1 i : ℕ) + 1) =
      ∏ i : Fin (r' + 1),
        fs[i.cast hlen.symm] ((k.1 (i.cast hlen.symm) : ℕ) + 1) :=
    Fintype.prod_equiv (finCongr hlen) (M := R) _ _ fun i ↦ by simp [finCongr_apply]; rfl
  rw [hprod, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : fs[(0 : Fin (r' + 1)).cast hlen.symm] = fun x ↦ w x * g x := rfl
  have hsucc : ∀ i : Fin r', fs[(i.succ : Fin (r' + 1)).cast hlen.symm] = g := fun i ↦ by
    simp [fs]
  rw [h0]
  simp_rw [hsucc]
  change w ((k.1 ((0 : Fin (r' + 1)).cast hlen.symm) : ℕ) + 1) *
      g ((k.1 ((0 : Fin (r' + 1)).cast hlen.symm) : ℕ) + 1) *
      ∏ i : Fin r', g ((k.1 (i.succ.cast hlen.symm) : ℕ) + 1) =
    w ((k.1 ((0 : Fin (r' + 1)).cast hlen.symm) : ℕ) + 1) *
      (g ((k.1 ((0 : Fin (r' + 1)).cast hlen.symm) : ℕ) + 1) *
        ∏ i : Fin r', g ((k.1 (i.succ.cast hlen.symm) : ℕ) + 1))
  exact mul_assoc _ _ _

end WeightedStarSums

end Papers.arxiv_2610_35021
