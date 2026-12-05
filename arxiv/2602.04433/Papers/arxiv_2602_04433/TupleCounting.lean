module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04433.Symmetries
import Mathlib.Tactic

/-!
# Negative Orientable Sequences: Counting Tuple Classes (Lemma 2.2(i)–(vii))

Exact enumeration formulas for negasymmetric, uniform, negatively-alternating, alternating, and
combined classes of $k$-ary $n$-tuples `DeBruijnVertex (ZMod k) n`, corresponding to Lemma 2.2
parts (i)–(vii) of Mitchell and Wild (*New upper bounds for the period of a negative orientable
sequence*, `arXiv:2602.04433v3`).

## Main declarations

* `Papers.arxiv_2602_04433.card_isNegasymmetric`: Lemma 2.2(i)
* `Papers.arxiv_2602_04433.card_isUniform`: Lemma 2.2(ii)
* `Papers.arxiv_2602_04433.card_isNegativelyAlternating`: Lemma 2.2(iii)
* `Papers.arxiv_2602_04433.card_isUniform_and_isNegativelyAlternating`: Lemma 2.2(iv)
* `Papers.arxiv_2602_04433.card_isUniform_and_isNegasymmetric`: Lemma 2.2(v)
* `Papers.arxiv_2602_04433.card_isNegativelyAlternating_and_isNegasymmetric`: Lemma 2.2(vi)
* `Papers.arxiv_2602_04433.card_isAlternating_and_isNegasymmetric` (Lemma 2.2(vii)), together
  with `isNegativelyAlternating_of_isAlternating_of_isNegasymmetric_of_even` and
  `not_isNegativelyAlternating_of_isAlternating_of_isNegasymmetric_of_odd`
* `Papers.arxiv_2602_04433.card_isNegasymmetric_and_not_isUniform`,
  `Papers.arxiv_2602_04433.card_isNegasymmetric_and_zero_or_half`:
  derived counts used in the degree-parity bounds

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  `\label{lemma:NOS_tuple_numbers}` (Lemma 2.2, parts (i)–(vii)).

## Formalization notes

* Lemma 2.2 in `arXiv:2602.04433v3` states `n ≥ 1` in its preamble, whereas the definitions of
  uniform, alternating, and negatively-alternating tuples in Section 2.1 assume `n ≥ 2`. At
  `n = 1`, every 1-tuple is both uniform and negatively-alternating (so the count for (iv) is `k`
  rather than `1` or `2`), and no 1-tuple is alternating (so the count for (vii) is `0` rather
  than `2` for even `k`). Both `card_isUniform_and_isNegativelyAlternating` and
  `card_isAlternating_and_isNegasymmetric` therefore take `2 ≤ n` explicitly.
-/

public section

namespace Papers.arxiv_2602_04433

open scoped Finset

section ZModTwoTorsion

private theorem two_mul_neg_eq_zero {k : ℕ} {x : ZMod k} (hx : (2 : ZMod k) * x = 0) :
    (2 : ZMod k) * (-x) = 0 := by rw [mul_neg, hx, neg_zero]

private theorem neg_eq_self_of_two_mul_eq_zero {k : ℕ} {x : ZMod k}
    (hx : (2 : ZMod k) * x = 0) : -x = x :=
  (eq_neg_iff_add_eq_zero.mpr (by rwa [← two_mul])).symm

private theorem two_mul_eq_zero_of_neg_eq_self {k : ℕ} {x : ZMod k} (hx : -x = x) :
    (2 : ZMod k) * x = 0 := by
  calc (2 : ZMod k) * x = x + x := two_mul x
    _ = -x + x := by rw [hx]
    _ = 0 := neg_add_cancel x

private theorem half_ne_zero_of_even {k : ℕ} [NeZero k] (hk : Even k) :
    ((k / 2 : ℕ) : ZMod k) ≠ 0 := by
  have hpos : 0 < k := NeZero.pos k; obtain ⟨r, rfl⟩ := hk
  rw [show (r + r) / 2 = r by omega]
  intro h0; have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega

private theorem two_mul_half_eq_zero_of_even {k : ℕ} (hk : Even k) :
    (2 : ZMod k) * ((k / 2 : ℕ) : ZMod k) = 0 := by
  obtain ⟨r, rfl⟩ := hk
  rw [show (r + r) / 2 = r by omega]
  simpa using (show ((2 : ℕ) : ZMod (r + r)) * (r : ZMod (r + r)) =
    ((r + r : ℕ) : ZMod (r + r)) by push_cast; ring)

private theorem card_two_mul_eq_zero (k : ℕ) [NeZero k] :
    Fintype.card { c : ZMod k // (2 : ZMod k) * c = 0 } = if Odd k then 1 else 2 := by
  rw [Fintype.card_subtype]
  by_cases hodd : Odd k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
    have hset : (Finset.univ.filter fun c : ZMod k ↦ (2 : ZMod k) * c = 0) = {0} := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨eq_zero_of_two_mul_eq_zero_of_odd hodd, fun hc ↦ by simp [hc]⟩
    rw [hset, Finset.card_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
    have heven : Even k := Nat.not_odd_iff_even.mp hodd
    have hset : (Finset.univ.filter fun c : ZMod k ↦ (2 : ZMod k) * c = 0) =
        {0, ((k / 2 : ℕ) : ZMod k)} := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [two_mul_eq_zero_iff_zmod (NeZero.pos k)]
      exact ⟨fun h ↦ h.imp id And.right, fun h ↦ h.imp id fun hc ↦ ⟨heven, hc⟩⟩
    rw [hset, Finset.card_pair (half_ne_zero_of_even heven).symm]

end ZModTwoTorsion

section NegasymmetricCounting

private def negasymmetricEvenEquiv (k n : ℕ) (hn : Even n) (P : ZMod k → Prop)
    (hP : ∀ x : ZMod k, P x → P (-x)) :
    { u : DeBruijnVertex (ZMod k) n // IsNegasymmetric u ∧ ∀ x ∈ u.val, P x } ≃
      (Fin (n / 2) → { c : ZMod k // P c }) where
  toFun u i :=
    ⟨u.1.val[i.1]'(by rw [u.1.length_val]; obtain ⟨r, hnr⟩ := hn; omega),
      u.2.2 _ (List.getElem_mem _)⟩
  invFun f :=
    ⟨DeBruijnVertex.mk (List.ofFn fun i : Fin n ↦
        if hi : i.1 < n / 2 then (f ⟨i.1, hi⟩).1
        else -((f ⟨n - 1 - i.1, by obtain ⟨r, hnr⟩ := hn; omega⟩).1)) List.length_ofFn,
      by
        rw [isNegasymmetric_iff_forall_getElem]; intro i hi
        simp only [DeBruijnVertex.val_mk, List.getElem_ofFn]
        obtain ⟨r, hnr⟩ := hn
        by_cases hlt : i < n / 2
        · have hnot : ¬ (n - 1 - i < n / 2) := by omega
          simp only [hlt, ↓reduceDIte, hnot, neg_neg]
          congr 2; ext; dsimp; omega
        · have hlt' : n - 1 - i < n / 2 := by omega
          simp only [hlt, ↓reduceDIte, hlt'],
      by
        intro x hx; simp only [DeBruijnVertex.val_mk, List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx; split_ifs <;> [exact (f _).2; exact hP _ (f _).2]⟩
  left_inv u := by
    apply Subtype.ext; ext1
    refine List.ext_getElem (by simp [u.1.length_val]) fun i hi _ ↦ ?_
    rw [DeBruijnVertex.length_val] at hi
    simp only [DeBruijnVertex.val_mk, List.getElem_ofFn]
    split_ifs <;> [rfl; exact ((isNegasymmetric_iff_forall_getElem.mp u.2.1) i hi).symm]
  right_inv f := by
    funext i; apply Subtype.ext; simp only [DeBruijnVertex.val_mk, List.getElem_ofFn]
    split_ifs with h <;> [rfl; exact absurd i.2 h]

private def negasymmetricOddEquiv (k n : ℕ) (hn : Odd n) (P : ZMod k → Prop)
    (hP : ∀ x : ZMod k, P x → P (-x)) :
    { u : DeBruijnVertex (ZMod k) n // IsNegasymmetric u ∧ ∀ x ∈ u.val, P x } ≃
      (Fin ((n - 1) / 2) → { c : ZMod k // P c }) ×
        { c : ZMod k // (2 : ZMod k) * c = 0 ∧ P c } where
  toFun u :=
    let m := (n - 1) / 2
    ⟨fun i ↦ ⟨u.1.val[i.1]'(by rw [u.1.length_val]; obtain ⟨r, hnr⟩ := hn; omega),
        u.2.2 _ (List.getElem_mem _)⟩,
      ⟨u.1.val[m]'(by rw [u.1.length_val]; obtain ⟨r, hnr⟩ := hn; omega),
        ⟨by
          obtain ⟨r, hnr⟩ := hn
          have hmid := (isNegasymmetric_iff_forall_getElem.mp u.2.1) m (by omega)
          have hcongr : u.1.val[n - 1 - m]'(by rw [u.1.length_val]; omega) =
              u.1.val[m]'(by rw [u.1.length_val]; omega) := by congr 1; omega
          rw [hcongr] at hmid; exact two_mul_eq_zero_of_neg_eq_self hmid.symm,
          u.2.2 _ (List.getElem_mem _)⟩⟩⟩
  invFun p :=
    ⟨DeBruijnVertex.mk (List.ofFn fun i : Fin n ↦
        if hlt : i.1 < (n - 1) / 2 then (p.1 ⟨i.1, hlt⟩).1
        else if heq : i.1 = (n - 1) / 2 then p.2.1
        else -((p.1 ⟨n - 1 - i.1, by obtain ⟨r, hnr⟩ := hn; omega⟩).1)) List.length_ofFn,
      by
        rw [isNegasymmetric_iff_forall_getElem]; intro i hi
        simp only [DeBruijnVertex.val_mk, List.getElem_ofFn]
        obtain ⟨r, hnr⟩ := hn
        have hneq : n = 2 * ((n - 1) / 2) + 1 := by rw [hnr]; omega
        split_ifs <;> first
          | (exfalso; omega) | rfl
          | exact (neg_eq_self_of_two_mul_eq_zero p.2.2.1).symm
          | (rw [neg_neg]; exact congrArg (fun j ↦ (p.1 j).1) (Fin.ext (by dsimp; omega))),
      by
        intro x hx; simp only [DeBruijnVertex.val_mk, List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        split_ifs <;> [exact (p.1 _).2; exact p.2.2.2; exact hP _ (p.1 _).2]⟩
  left_inv u := by
    apply Subtype.ext; ext1
    refine List.ext_getElem (by simp [u.1.length_val]) fun i hi _ ↦ ?_
    rw [DeBruijnVertex.length_val] at hi
    simp only [DeBruijnVertex.val_mk, List.getElem_ofFn]
    split_ifs with _ heq
    · rfl
    · subst heq; rfl
    · exact ((isNegasymmetric_iff_forall_getElem.mp u.2.1) i hi).symm
  right_inv p := by
    rcases p with ⟨f, ⟨c, hc1, hc2⟩⟩
    refine Prod.ext (funext fun i ↦ Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [DeBruijnVertex.val_mk, List.getElem_ofFn]
      split_ifs with h <;> first | rfl | exact absurd i.2 h
    · simp only [DeBruijnVertex.val_mk, List.getElem_ofFn]
      split_ifs <;> [exact absurd ‹_› (lt_irrefl _); rfl]

/-- **Lemma 2.2(i)**: The number of $k$-ary negasymmetric $n$-tuples is $k^{n/2}$ if $n$ is even,
$k^{(n-1)/2}$ if $n$ and $k$ are odd, and $2 k^{(n-1)/2}$ if $n$ is odd and $k$ is even. -/
theorem card_isNegasymmetric {k n : ℕ} [NeZero k] :
    #{u : DeBruijnVertex (ZMod k) n | IsNegasymmetric u} =
      if Even n then k ^ (n / 2)
      else if Odd k then k ^ ((n - 1) / 2) else 2 * k ^ ((n - 1) / 2) := by
  have hsub : #{u : DeBruijnVertex (ZMod k) n | IsNegasymmetric u} =
      Fintype.card { u : DeBruijnVertex (ZMod k) n //
        IsNegasymmetric u ∧ ∀ x ∈ u.val, True } := by
    rw [Fintype.card_subtype]; congr 1; ext u; simp
  rw [hsub]
  by_cases hn : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h,
      Fintype.card_congr (negasymmetricEvenEquiv k n hn (fun _ ↦ True) (fun _ _ ↦ trivial)),
      Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_true, ZMod.card]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    rw [Fintype.card_congr (negasymmetricOddEquiv k n hodd (fun _ ↦ True) (fun _ _ ↦ trivial)),
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_true, ZMod.card]
    have heq : { c : ZMod k // (2 : ZMod k) * c = 0 ∧ True } ≃
        { c : ZMod k // (2 : ZMod k) * c = 0 } :=
      Equiv.subtypeEquivRight fun _ ↦ ⟨And.left, fun h ↦ ⟨h, trivial⟩⟩
    rw [Fintype.card_congr heq, card_two_mul_eq_zero]; split_ifs <;> ring

/-- The number of $k$-ary negasymmetric $n$-tuples whose entries all satisfy `2 * x = 0` is `1`
if `k` is odd and `2 ^ ((n + 1) / 2)` if `k` is even. -/
theorem card_isNegasymmetric_and_two_mul_eq_zero {k n : ℕ} [NeZero k] :
    #{u : DeBruijnVertex (ZMod k) n |
        IsNegasymmetric u ∧ ∀ x ∈ u.val, (2 : ZMod k) * x = 0} =
      if Odd k then 1 else 2 ^ ((n + 1) / 2) := by
  rw [← Fintype.card_subtype]
  have hclosed : ∀ x : ZMod k, (2 : ZMod k) * x = 0 → (2 : ZMod k) * (-x) = 0 :=
    fun _ hx ↦ two_mul_neg_eq_zero hx
  by_cases hn : Even n
  · rw [Fintype.card_congr (negasymmetricEvenEquiv k n hn _ hclosed),
      Fintype.card_fun, Fintype.card_fin, card_two_mul_eq_zero,
      show (n + 1) / 2 = n / 2 by obtain ⟨r, rfl⟩ := hn; omega]
    split_ifs <;> simp
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    rw [Fintype.card_congr (negasymmetricOddEquiv k n hodd _ hclosed)]
    have heq : { c : ZMod k // (2 : ZMod k) * c = 0 ∧ (2 : ZMod k) * c = 0 } ≃
        { c : ZMod k // (2 : ZMod k) * c = 0 } :=
      Equiv.subtypeEquivRight fun _ ↦ ⟨And.left, fun h ↦ ⟨h, h⟩⟩
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_congr heq,
      card_two_mul_eq_zero]
    have hexp : (n - 1) / 2 + 1 = (n + 1) / 2 := by obtain ⟨r, rfl⟩ := hodd; omega
    split_ifs <;> [simp; rw [← pow_succ, hexp]]

/-- The number of $k$-ary negasymmetric $n$-tuples whose entries all lie in `{0, k/2}` (with
`k/2` present only when `k` is even) is `1` if `k` is odd and `2 ^ ((n + 1) / 2)` if `k` is
even. -/
theorem card_isNegasymmetric_and_zero_or_half {k n : ℕ} [NeZero k] :
    #{u : DeBruijnVertex (ZMod k) n |
        IsNegasymmetric u ∧
          ∀ x ∈ u.val, x = 0 ∨ (Even k ∧ x = ((k / 2 : ℕ) : ZMod k))} =
      if Odd k then 1 else 2 ^ ((n + 1) / 2) := by
  rw [← card_isNegasymmetric_and_two_mul_eq_zero (k := k) (n := n)]
  congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  intro _; exact ⟨fun h x hx ↦ (two_mul_eq_zero_iff_zmod (NeZero.pos k) x).mpr (h x hx),
    fun h x hx ↦ (two_mul_eq_zero_iff_zmod (NeZero.pos k) x).mp (h x hx)⟩

end NegasymmetricCounting

section UniformAndAlternatingCounting

private def uniformEquiv (k n : ℕ) (hn : 1 ≤ n) :
    { u : DeBruijnVertex (ZMod k) n // IsUniform u } ≃ ZMod k where
  toFun u := u.1.val[0]'(by rw [u.1.length_val]; exact hn)
  invFun c := ⟨DeBruijnVertex.mk (List.replicate n c) List.length_replicate,
    fun i j hi hj ↦ by simp [List.getElem_replicate]⟩
  left_inv u := by
    apply Subtype.ext; ext1
    refine List.ext_getElem (by simp [u.1.length_val]) fun i hi _ ↦ ?_
    rw [DeBruijnVertex.length_val] at hi
    simpa [List.getElem_replicate] using ((isUniform_iff_eq_zero hn).mp u.2 i hi).symm
  right_inv c := by simp [List.getElem_replicate]

/-- **Lemma 2.2(ii)**: For `1 ≤ n`, the number of uniform $k$-ary $n$-tuples is `k`. -/
theorem card_isUniform {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | IsUniform u} = k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (uniformEquiv k n hn), ZMod.card]

private def negativelyAlternatingEquiv (k n : ℕ) (hn : 1 ≤ n) :
    { u : DeBruijnVertex (ZMod k) n // IsNegativelyAlternating u } ≃ ZMod k where
  toFun u := u.1.val[0]'(by rw [u.1.length_val]; exact hn)
  invFun c :=
    ⟨DeBruijnVertex.mk (List.ofFn fun i : Fin n ↦ if i.1 % 2 = 0 then c else -c)
        List.length_ofFn,
      by
        intro i hi; simp only [DeBruijnVertex.val_mk, List.getElem_ofFn]
        split_ifs <;> first | exact (neg_neg c).symm | rfl | (exfalso; omega)⟩
  left_inv u := by
    apply Subtype.ext; ext1
    refine List.ext_getElem (by simp [u.1.length_val]) fun i hi _ ↦ ?_
    rw [DeBruijnVertex.length_val] at hi; simp only [DeBruijnVertex.val_mk, List.getElem_ofFn]
    exact ((isNegativelyAlternating_iff_even_odd hn).mp u.2 i hi).symm
  right_inv c := by simp [DeBruijnVertex.val_mk, List.getElem_ofFn]

/-- **Lemma 2.2(iii)**: For `1 ≤ n`, the number of negatively-alternating $k$-ary $n$-tuples is
`k`. -/
theorem card_isNegativelyAlternating {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | IsNegativelyAlternating u} = k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (negativelyAlternatingEquiv k n hn), ZMod.card]

private def uniformTwoMulEquiv (k n : ℕ) (hn : 1 ≤ n) :
    { u : DeBruijnVertex (ZMod k) n //
        IsUniform u ∧ (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; exact hn)) = 0 } ≃
      { c : ZMod k // (2 : ZMod k) * c = 0 } where
  toFun u := ⟨u.1.val[0]'(by rw [u.1.length_val]; exact hn), u.2.2⟩
  invFun c := ⟨((uniformEquiv k n hn).symm c.1).1, ((uniformEquiv k n hn).symm c.1).2,
    by simpa [uniformEquiv] using c.2⟩
  left_inv u := by
    apply Subtype.ext; ext1
    refine List.ext_getElem (by simp [u.1.length_val]) fun i hi _ ↦ ?_
    rw [DeBruijnVertex.length_val] at hi
    simpa [uniformEquiv] using ((isUniform_iff_eq_zero hn).mp u.2.1 i hi).symm
  right_inv c := Subtype.ext ((uniformEquiv k n hn).right_inv c.1)

/-- **Lemma 2.2(iv)**: For `2 ≤ n`, the number of $k$-ary $n$-tuples that are both uniform and
negatively-alternating is `1` if `k` is odd and `2` if `k` is even. -/
theorem card_isUniform_and_isNegativelyAlternating {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | IsUniform u ∧ IsNegativelyAlternating u} =
      if Odd k then 1 else 2 := by
  have hn1 : 1 ≤ n := by omega
  have heq : #{u : DeBruijnVertex (ZMod k) n | IsUniform u ∧ IsNegativelyAlternating u} =
      #{u : DeBruijnVertex (ZMod k) n |
        IsUniform u ∧ (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; exact hn1)) = 0} := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hu, hua⟩ ↦ ⟨hu, (isUniform_of_isNegativelyAlternating_iff hn hua).mp hu⟩,
      fun ⟨hu, h2⟩ ↦ ⟨hu, fun i hi ↦ ?_⟩⟩
    rw [hu (i + 1) 0 hi hn1, hu i 0 (by omega) hn1]
    exact (neg_eq_self_of_two_mul_eq_zero h2).symm
  rw [heq, ← Fintype.card_subtype, Fintype.card_congr (uniformTwoMulEquiv k n hn1),
    card_two_mul_eq_zero]

/-- For `1 ≤ n` and `0 < k`, a uniform $n$-tuple is negasymmetric if and only if its constant
entry is `0` or `k / 2` (when `k` is even). -/
theorem isNegasymmetric_of_isUniform_iff_zero_or_half {k n : ℕ} (hk : 0 < k) (hn : 1 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} (hu : IsUniform u) :
    IsNegasymmetric u ↔
      u.val[0]'(by rw [u.length_val]; exact hn) = 0 ∨
        (Even k ∧ u.val[0]'(by rw [u.length_val]; exact hn) = ((k / 2 : ℕ) : ZMod k)) :=
  (isNegasymmetric_of_isUniform_iff hn hu).trans (two_mul_eq_zero_iff_zmod hk _)

/-- For `1 ≤ n` and even `k`, a uniform $n$-tuple with constant entry `k / 2` is
negasymmetric. -/
theorem isNegasymmetric_of_isUniform_of_even_half {k n : ℕ} (hk : Even k) (hn : 1 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} (hu : IsUniform u)
    (h0 : u.val[0]'(by rw [u.length_val]; exact hn) = ((k / 2 : ℕ) : ZMod k)) :
    IsNegasymmetric u := by
  rw [isNegasymmetric_of_isUniform_iff hn hu, h0]; exact two_mul_half_eq_zero_of_even hk

/-- **Lemma 2.2(v)**: For `1 ≤ n`, the number of uniform negasymmetric $k$-ary $n$-tuples is `1`
if `k` is odd and `2` if `k` is even. -/
theorem card_isUniform_and_isNegasymmetric {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | IsUniform u ∧ IsNegasymmetric u} =
      if Odd k then 1 else 2 := by
  have heq : #{u : DeBruijnVertex (ZMod k) n | IsUniform u ∧ IsNegasymmetric u} =
      #{u : DeBruijnVertex (ZMod k) n |
        IsUniform u ∧ (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; exact hn)) = 0} := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hu, hneg⟩ ↦ ⟨hu, (isNegasymmetric_of_isUniform_iff hn hu).mp hneg⟩,
      fun ⟨hu, h2⟩ ↦ ⟨hu, (isNegasymmetric_of_isUniform_iff hn hu).mpr h2⟩⟩
  rw [heq, ← Fintype.card_subtype, Fintype.card_congr (uniformTwoMulEquiv k n hn),
    card_two_mul_eq_zero]

/-- If `n` is even, every negatively-alternating $n$-tuple is negasymmetric. -/
theorem isNegasymmetric_of_isNegativelyAlternating_of_even {k n : ℕ} (hn : Even n)
    {u : DeBruijnVertex (ZMod k) n} (hua : IsNegativelyAlternating u) : IsNegasymmetric u := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [isNegasymmetric_iff_forall_getElem]; intro i hi; omega
  · rw [isNegasymmetric_iff_forall_getElem]; intro i hi
    have hall := (isNegativelyAlternating_iff_even_odd hpos).mp hua
    rw [hall i hi, hall (n - 1 - i) (by omega)]
    obtain ⟨r, rfl⟩ := hn
    split_ifs <;> first | exact (neg_neg _).symm | rfl | (exfalso; omega)

private theorem isNegativelyAlternating_and_isNegasymmetric_iff_of_odd {k n : ℕ} (hn : Odd n)
    {u : DeBruijnVertex (ZMod k) n} :
    (IsNegativelyAlternating u ∧ IsNegasymmetric u) ↔ (IsUniform u ∧ IsNegasymmetric u) := by
  obtain ⟨r, rfl⟩ := hn
  have hpos : 1 ≤ 2 * r + 1 := by omega
  constructor
  · rintro ⟨hua, hneg⟩; refine ⟨?_, hneg⟩
    have hmid := (isNegasymmetric_iff_forall_getElem.mp hneg) r (by omega)
    have hcongr : u.val[2 * r + 1 - 1 - r]'(by rw [u.length_val]; omega) =
        u.val[r]'(by rw [u.length_val]; omega) := by congr 1; omega
    rw [hcongr] at hmid
    have h2r := two_mul_eq_zero_of_neg_eq_self hmid.symm
    rw [(isNegativelyAlternating_iff_even_odd hpos).mp hua r (by omega)] at h2r
    have h20 : (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; exact hpos)) = 0 := by
      split_ifs at h2r <;> [exact h2r; simpa using two_mul_neg_eq_zero h2r]
    rw [isUniform_iff_eq_zero hpos]; intro i hi
    rw [(isNegativelyAlternating_iff_even_odd hpos).mp hua i hi]
    split_ifs <;> [rfl; exact neg_eq_self_of_two_mul_eq_zero h20]
  · rintro ⟨hu, hneg⟩; refine ⟨fun i hi ↦ ?_, hneg⟩
    have hneg0 :=
      neg_eq_self_of_two_mul_eq_zero ((isNegasymmetric_of_isUniform_iff hpos hu).mp hneg)
    rw [hu (i + 1) 0 hi hpos, hu i 0 (by omega) hpos]; exact hneg0.symm

/-- **Lemma 2.2(vi)**: For `1 ≤ n`, the number of negatively-alternating negasymmetric $k$-ary
$n$-tuples is `k` if `n` is even, `1` if `n` and `k` are odd, and `2` if `n` is odd and `k` is
even. -/
theorem card_isNegativelyAlternating_and_isNegasymmetric {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | IsNegativelyAlternating u ∧ IsNegasymmetric u} =
      if Even n then k else if Odd k then 1 else 2 := by
  by_cases he : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
    trans #{u : DeBruijnVertex (ZMod k) n | IsNegativelyAlternating u}
    · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.left, fun hua ↦ ⟨hua, isNegasymmetric_of_isNegativelyAlternating_of_even he hua⟩⟩
    · exact card_isNegativelyAlternating hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
    trans #{u : DeBruijnVertex (ZMod k) n | IsUniform u ∧ IsNegasymmetric u}
    · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isNegativelyAlternating_and_isNegasymmetric_iff_of_odd (Nat.not_even_iff_odd.mp he)
    · exact card_isUniform_and_isNegasymmetric hn

/-- Even-`n` clause of **Lemma 2.2(vii)**: when `n` is even, every alternating negasymmetric
$n$-tuple is negatively-alternating. -/
theorem isNegativelyAlternating_of_isAlternating_of_isNegasymmetric_of_even {k n : ℕ}
    (hn : Even n) {u : DeBruijnVertex (ZMod k) n} (ha : IsAlternating u)
    (hneg : IsNegasymmetric u) : IsNegativelyAlternating u := by
  rcases ha with ⟨hn2, c₀, c₁, _, hall⟩
  have h0 := (isNegasymmetric_iff_forall_getElem.mp hneg) 0 (by omega)
  rw [hall 0 (by omega), hall (n - 1 - 0) (by omega)] at h0
  obtain ⟨r, rfl⟩ := hn
  simp only [Nat.zero_mod, ↓reduceIte, show (r + r - 1 - 0) % 2 ≠ 0 by omega] at h0
  intro i hi; rw [hall (i + 1) hi, hall i (by omega)]
  split_ifs <;> first | (exfalso; omega) | (rw [h0, neg_neg]) | (rw [h0])

/-- Odd-`n` clause of **Lemma 2.2(vii)**: when `n` is odd, no alternating negasymmetric
$n$-tuple is negatively-alternating (which occurs only when `k` is even). -/
theorem not_isNegativelyAlternating_of_isAlternating_of_isNegasymmetric_of_odd {k n : ℕ}
    (hn : Odd n) {u : DeBruijnVertex (ZMod k) n} (ha : IsAlternating u)
    (hneg : IsNegasymmetric u) : ¬ IsNegativelyAlternating u := by
  intro hna
  rcases ha with ⟨hn2, c₀, c₁, hne, hall⟩
  obtain ⟨r, rfl⟩ := hn
  have h0 := (isNegasymmetric_iff_forall_getElem.mp hneg) 0 (by omega)
  rw [hall 0 (by omega), hall (2 * r + 1 - 1 - 0) (by omega)] at h0
  simp only [Nat.zero_mod, ↓reduceIte, show (2 * r + 1 - 1 - 0) % 2 = 0 by omega] at h0
  have h01 := hna 0 (by omega)
  simp only [Nat.zero_add] at h01
  rw [hall 1 (by omega), hall 0 (by omega)] at h01
  simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, Nat.zero_mod] at h01
  exact hne (h0.trans h01.symm)

/-- When `n` is odd, every entry of an alternating negasymmetric $n$-tuple satisfies
`2 * u_i = 0`, so all entries lie in `{0, k / 2}`. -/
theorem two_mul_getElem_eq_zero_of_isAlternating_of_isNegasymmetric_of_odd {k n : ℕ}
    (hn : Odd n) {u : DeBruijnVertex (ZMod k) n} (ha : IsAlternating u)
    (hneg : IsNegasymmetric u) :
    ∀ (i : ℕ) (hi : i < n),
      (2 : ZMod k) * (u.val[i]'(by rw [u.length_val]; exact hi)) = 0 := by
  rcases ha with ⟨hn2, c₀, c₁, _, hall⟩; obtain ⟨r, rfl⟩ := hn
  have h0 := (isNegasymmetric_iff_forall_getElem.mp hneg) 0 (by omega)
  rw [hall 0 (by omega), hall (2 * r + 1 - 1 - 0) (by omega)] at h0
  simp only [Nat.zero_mod, ↓reduceIte, show (2 * r + 1 - 1 - 0) % 2 = 0 by omega] at h0
  have h2c0 : (2 : ZMod k) * c₀ = 0 := two_mul_eq_zero_of_neg_eq_self h0.symm
  have h1 := (isNegasymmetric_iff_forall_getElem.mp hneg) 1 (by omega)
  rw [hall 1 (by omega), hall (2 * r + 1 - 1 - 1) (by omega)] at h1
  simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte,
    show (2 * r + 1 - 1 - 1) % 2 ≠ 0 by omega] at h1
  have h2c1 : (2 : ZMod k) * c₁ = 0 := two_mul_eq_zero_of_neg_eq_self h1.symm
  intro i hi; rw [hall i hi]; split_ifs <;> [exact h2c0; exact h2c1]

private def altEvenHalf (k n : ℕ) (c₀ c₁ : ZMod k) : DeBruijnVertex (ZMod k) n :=
  DeBruijnVertex.mk (List.ofFn fun i : Fin n ↦ if i.1 % 2 = 0 then c₀ else c₁) List.length_ofFn

private theorem altEvenHalf_spec {k n : ℕ} (hn2 : 2 ≤ n) (hodd : Odd n) {c₀ c₁ : ZMod k}
    (hne : c₀ ≠ c₁) (hc0 : (2 : ZMod k) * c₀ = 0) (hc1 : (2 : ZMod k) * c₁ = 0) :
    IsAlternating (altEvenHalf k n c₀ c₁) ∧ IsNegasymmetric (altEvenHalf k n c₀ c₁) := by
  refine ⟨⟨hn2, c₀, c₁, hne, fun i hi ↦ by simp [altEvenHalf, List.getElem_ofFn]⟩, ?_⟩
  rw [isNegasymmetric_iff_forall_getElem]; intro i hi
  simp only [altEvenHalf, DeBruijnVertex.val_mk, List.getElem_ofFn]
  obtain ⟨r, rfl⟩ := hodd
  split_ifs <;> first
    | (exfalso; omega)
    | exact (neg_eq_self_of_two_mul_eq_zero hc0).symm
    | exact (neg_eq_self_of_two_mul_eq_zero hc1).symm

private theorem eq_altEvenHalf_of_isAlternating {k n : ℕ} {u : DeBruijnVertex (ZMod k) n}
    (ha : IsAlternating u) {c₀ c₁ : ZMod k}
    (h0 : u.val[0]'(by have := ha.1; rw [u.length_val]; omega) = c₀)
    (h1 : u.val[1]'(by have := ha.1; rw [u.length_val]; omega) = c₁) :
    u = altEvenHalf k n c₀ c₁ := by
  obtain ⟨_, _, hall⟩ := isAlternating_iff_getElem.mp ha; ext1
  refine List.ext_getElem (by simp [u.length_val]) fun i hi _ ↦ ?_
  rw [u.length_val] at hi; simp only [altEvenHalf, DeBruijnVertex.val_mk, List.getElem_ofFn]
  rw [hall i hi, h0, h1]

/-- **Lemma 2.2(vii)**: For `2 ≤ n`, the number of alternating negasymmetric $k$-ary $n$-tuples
is `k - 1` if `n` is even and `k` is odd, `k - 2` if `n` and `k` are both even, `0` if `n` and
`k` are both odd, and `2` if `n` is odd and `k` is even. -/
theorem card_isAlternating_and_isNegasymmetric {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | IsAlternating u ∧ IsNegasymmetric u} =
      if Even n then (if Odd k then k - 1 else k - 2) else if Odd k then 0 else 2 := by
  by_cases he : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
    have heq : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        IsAlternating u ∧ IsNegasymmetric u) =
        (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
          IsNegativelyAlternating u ∧ ¬ IsUniform u) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ha, hneg⟩ ↦
          ⟨isNegativelyAlternating_of_isAlternating_of_isNegasymmetric_of_even he ha hneg,
            ha.not_isUniform⟩,
        fun ⟨hua, hnu⟩ ↦ ⟨IsAlternating.of_isNegativelyAlternating hn hua hnu,
          isNegasymmetric_of_isNegativelyAlternating_of_even he hua⟩⟩
    rw [heq]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦ IsNegativelyAlternating u)
      (p := fun u ↦ IsUniform u)
    simp only [Finset.filter_filter] at hsplit
    have hcomm : #{u : DeBruijnVertex (ZMod k) n | IsUniform u ∧ IsNegativelyAlternating u} =
        #{u : DeBruijnVertex (ZMod k) n | IsNegativelyAlternating u ∧ IsUniform u} := by
      congr 1; ext u; simp [and_comm]
    have hsum : #{u : DeBruijnVertex (ZMod k) n | IsUniform u ∧ IsNegativelyAlternating u} +
        #{u : DeBruijnVertex (ZMod k) n | IsNegativelyAlternating u ∧ ¬ IsUniform u} = k := by
      rw [hcomm, hsplit, card_isNegativelyAlternating (by omega)]
    rw [card_isUniform_and_isNegativelyAlternating hn] at hsum; split_ifs at hsum ⊢ <;> omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
    have hodd_n : Odd n := Nat.not_even_iff_odd.mp he
    by_cases hodd_k : Odd k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd_k h, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro u _ ⟨ha, hneg⟩
      have h2 := two_mul_getElem_eq_zero_of_isAlternating_of_isNegasymmetric_of_odd hodd_n ha hneg
      obtain ⟨_, hne, _⟩ := isAlternating_iff_getElem.mp ha
      exact hne ((eq_zero_of_two_mul_eq_zero_of_odd hodd_k (h2 0 (by omega))).trans
        (eq_zero_of_two_mul_eq_zero_of_odd hodd_k (h2 1 (by omega))).symm)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd_k]
      have heven_k : Even k := Nat.not_odd_iff_even.mp hodd_k
      have hhalf_ne : ((k / 2 : ℕ) : ZMod k) ≠ 0 := half_ne_zero_of_even heven_k
      have h2half : (2 : ZMod k) * ((k / 2 : ℕ) : ZMod k) = 0 :=
        two_mul_half_eq_zero_of_even heven_k
      let u0 := altEvenHalf k n (0 : ZMod k) ((k / 2 : ℕ) : ZMod k)
      let u1 := altEvenHalf k n ((k / 2 : ℕ) : ZMod k) (0 : ZMod k)
      have hne_u : u0 ≠ u1 := fun h ↦ hhalf_ne (by
        have hget := congrArg (fun x : DeBruijnVertex (ZMod k) n ↦
          x.val[0]'(by rw [x.length_val]; omega)) h
        simpa [u0, u1, altEvenHalf, List.getElem_ofFn] using hget.symm)
      have hset : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
          IsAlternating u ∧ IsNegasymmetric u) = {u0, u1} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hneg⟩
          have h2 :=
            two_mul_getElem_eq_zero_of_isAlternating_of_isNegasymmetric_of_odd hodd_n ha hneg
          obtain ⟨_, h01, _⟩ := isAlternating_iff_getElem.mp ha
          rcases (two_mul_eq_zero_iff_zmod (NeZero.pos k) _).mp (h2 0 (by omega)) with
            hu0 | ⟨_, hu0⟩ <;>
            rcases (two_mul_eq_zero_iff_zmod (NeZero.pos k) _).mp (h2 1 (by omega)) with
              hu1 | ⟨_, hu1⟩
          · exact absurd (hu0.trans hu1.symm) h01
          · exact Or.inl (eq_altEvenHalf_of_isAlternating ha hu0 hu1)
          · exact Or.inr (eq_altEvenHalf_of_isAlternating ha hu0 hu1)
          · exact absurd (hu0.trans hu1.symm) h01
        · rintro (rfl | rfl)
          · exact altEvenHalf_spec hn hodd_n hhalf_ne.symm (by simp) h2half
          · exact altEvenHalf_spec hn hodd_n hhalf_ne h2half (by simp)
      rw [hset, Finset.card_pair hne_u]

/-- For `1 ≤ n`, the number of non-uniform negasymmetric $k$-ary $n$-tuples. -/
theorem card_isNegasymmetric_and_not_isUniform {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | IsNegasymmetric u ∧ ¬ IsUniform u} =
      if Even n then (if Odd k then k ^ (n / 2) - 1 else k ^ (n / 2) - 2)
      else if Odd k then k ^ ((n - 1) / 2) - 1 else 2 * k ^ ((n - 1) / 2) - 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦ IsNegasymmetric u)
    (p := fun u ↦ IsUniform u)
  simp only [Finset.filter_filter] at hsplit
  have hcomm : #{u : DeBruijnVertex (ZMod k) n | IsNegasymmetric u ∧ IsUniform u} =
      #{u : DeBruijnVertex (ZMod k) n | IsUniform u ∧ IsNegasymmetric u} := by
    congr 1; ext u; simp [and_comm]
  rw [hcomm, card_isUniform_and_isNegasymmetric hn, card_isNegasymmetric] at hsplit
  have hsub : #{u : DeBruijnVertex (ZMod k) n | IsNegasymmetric u ∧ ¬ IsUniform u} =
      (if Even n then k ^ (n / 2)
        else if Odd k then k ^ ((n - 1) / 2) else 2 * k ^ ((n - 1) / 2)) -
        (if Odd k then 1 else 2) := by omega
  rw [hsub]; split_ifs <;> rfl

/-- For `2 ≤ n`, the number of $k$-ary negasymmetric $n$-tuples that are either uniform or
alternating is `k` if `n` is even, `1` if `n` and `k` are odd, and `4` if `n` is odd and `k` is
even. -/
theorem card_isUniform_or_isAlternating_and_isNegasymmetric {k n : ℕ} [NeZero k]
    (hn : 2 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | (IsUniform u ∨ IsAlternating u) ∧ IsNegasymmetric u} =
      if Even n then k else if Odd k then 1 else 4 := by
  let s₁ := Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦ IsUniform u ∧ IsNegasymmetric u
  let s₂ :=
    Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦ IsAlternating u ∧ IsNegasymmetric u
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_filter]; rintro u _ ⟨hu, _⟩ ⟨ha, _⟩; exact ha.not_isUniform hu
  have hunion : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      (IsUniform u ∨ IsAlternating u) ∧ IsNegasymmetric u) = s₁ ∪ s₂ := by
    ext u; simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  change #s₁ + #s₂ = _
  rw [card_isUniform_and_isNegasymmetric (by omega), card_isAlternating_and_isNegasymmetric hn]
  have hk_pos : 0 < k := NeZero.pos k
  by_cases hodd_k : Odd k
  · split_ifs <;> omega
  · obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hodd_k; split_ifs <;> omega

end UniformAndAlternatingCounting

end Papers.arxiv_2602_04433
