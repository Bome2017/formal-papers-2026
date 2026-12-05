module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
P. M. Catarino and P. M. Higgins, "The Monoid of Orientation-preserving Mappings on a Chain",
arXiv:2611.20987 (v1), https://arxiv.org/abs/2611.20987. Original paper copyright (c) 1999, 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2611_20987.MonoidOP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Finite.Sum

/-!
# Idempotent Count in the Orientation-Preserving Monoid $\mathrm{OP}_n$

Formalization of Lemma 2.9(ii) and Theorem 2.10 of P. M. Catarino and P. M. Higgins,
*The Monoid of Orientation-preserving Mappings on a Chain*
(`main.tex`, `arXiv:2611.20987v1`).

## Main declarations

- `Papers.arxiv_2611_20987.natCard_idempotents_orientationPreservingMonoid`,
  `Papers.arxiv_2611_20987.card_idempotents_orientationPreservingMonoid`: Lemma 2.9(ii),
  establishing $|E(\mathrm{OP}_n)| = n + \sum_{k=1}^{n-1} k^2 F_{2(n-k)}$ for all $n \ge 1$.
- `Papers.arxiv_2611_20987.sum_Ico_mul_fib_two_mul_sub`: Fibonacci weighted sum identity
  $\sum_{k=1}^{n-1} k F_{2(n-k)} = F_{2n} - n$.
- `Papers.arxiv_2611_20987.natCard_idempotents_orientationPreservingMonoid_succ_add`,
  `Papers.arxiv_2611_20987.natCard_idempotents_orientationPreservingMonoid_succ_sub`: difference
  identity $|E(\mathrm{OP}_{n+1})| - |E(\mathrm{OP}_n)| = F_{2n} + F_{2n+2} - 2n$.
- `Papers.arxiv_2611_20987.natCard_idempotents_orientationPreservingMonoid_add_eq_fib`,
  `Papers.arxiv_2611_20987.natCard_idempotents_orientationPreservingMonoid_eq_fib`,
  `Papers.arxiv_2611_20987.card_idempotents_orientationPreservingMonoid_eq_fib`: Theorem 2.10,
  establishing $|E(\mathrm{OP}_n)| = F_{2n-1} + F_{2n+1} - (n^2 - n + 2)$ for all $n \ge 1$.

## Source correspondence

- `main.tex` (`arXiv:2611.20987v1`):
  - Section 2 (`lines 390–396`, `419–434`, `\label{lem:2.9}` part (ii)):
    `Papers.arxiv_2611_20987.natCard_idempotents_orientationPreservingMonoid`,
    `Papers.arxiv_2611_20987.card_idempotents_orientationPreservingMonoid`.
  - Section 2 (`lines 436–475`, Theorem 2.10):
    `Papers.arxiv_2611_20987.sum_Ico_mul_fib_two_mul_sub`,
    `Papers.arxiv_2611_20987.natCard_idempotents_orientationPreservingMonoid_succ_add`,
    `Papers.arxiv_2611_20987.natCard_idempotents_orientationPreservingMonoid_succ_sub`,
    `Papers.arxiv_2611_20987.natCard_idempotents_orientationPreservingMonoid_add_eq_fib`,
    `Papers.arxiv_2611_20987.natCard_idempotents_orientationPreservingMonoid_eq_fib`,
    `Papers.arxiv_2611_20987.card_idempotents_orientationPreservingMonoid_eq_fib`.
-/

@[expose] public section

namespace Papers.arxiv_2611_20987

section IdempotentsLemma29

private abbrev IdemOP (n : ℕ) : Type :=
  {e : orientationPreservingMonoid n // IsIdempotentElem e}

private abbrev IdemO (n : ℕ) : Type :=
  {e : orderPreservingMonoid n // IsIdempotentElem e}

private lemma idemOP_apply_apply {n : ℕ} (e : IdemOP n) (x : Fin n) :
    e.1.1.unop (e.1.1.unop x) = e.1.1.unop x :=
  congrFun (congrArg (fun γ : orientationPreservingMonoid n ↦ γ.1.unop) e.2.eq) x

private lemma idemOP_ext {n : ℕ} {e₁ e₂ : IdemOP n}
    (h : ∀ x : Fin n, e₁.1.1.unop x = e₂.1.1.unop x) : e₁ = e₂ :=
  Subtype.ext (Subtype.ext (MulOpposite.unop_injective (funext h)))

private def mkIdemOP {n : ℕ} (f : Fin n → Fin n) (hf_cyc : IsCyclicSeq f)
    (hf_idem : ∀ x, f (f x) = f x) : IdemOP n :=
  ⟨⟨MulOpposite.op f, hf_cyc⟩, Subtype.ext (MulOpposite.unop_injective (funext hf_idem))⟩

private lemma idemO_apply_apply {n : ℕ} (e : IdemO n) (x : Fin n) :
    e.1.1.unop (e.1.1.unop x) = e.1.1.unop x :=
  congrFun (congrArg (fun γ : orderPreservingMonoid n ↦ γ.1.unop) e.2.eq) x

private lemma idemO_ext {n : ℕ} {e₁ e₂ : IdemO n}
    (h : ∀ x : Fin n, e₁.1.1.unop x = e₂.1.1.unop x) : e₁ = e₂ :=
  Subtype.ext (Subtype.ext (MulOpposite.unop_injective (funext h)))

private def mkIdemO {n : ℕ} (f : Fin n → Fin n) (hf_mono : Monotone f)
    (hf_idem : ∀ x, f (f x) = f x) : IdemO n :=
  ⟨⟨MulOpposite.op f, hf_mono⟩, Subtype.ext (MulOpposite.unop_injective (funext hf_idem))⟩

private lemma fin_val_sub_of_le' {n : ℕ} {x j : Fin n} (h : j ≤ x) :
    (x - j : Fin n).val = x.val - j.val :=
  Fin.coe_sub_iff_le.mpr h

private lemma fin_val_sub_of_lt' {n : ℕ} {x j : Fin n} (h : x < j) :
    (x - j : Fin n).val = n - j.val + x.val := by
  rw [Fin.val_sub]
  have hlt : n - j.val + x.val < n := by
    have := Fin.lt_def.mp h
    have := j.isLt
    omega
  exact Nat.mod_eq_of_lt hlt

private lemma fin_val_add_one_of_lt' {n : ℕ} [NeZero n] {i : Fin n} (h : (i : ℕ) + 1 < n) :
    (i + 1 : Fin n).val = (i : ℕ) + 1 := by
  rw [Fin.val_add, Fin.val_one']
  have hn : 1 ≤ n := NeZero.pos n
  rcases eq_or_lt_of_le hn with rfl | hn1
  · omega
  · simp [Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt h]

private def zeroKer (n : ℕ) [NeZero n] (e : IdemOP n) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ (e.1.1.unop x).1 = (e.1.1.unop 0).1

private lemma mem_zeroKer_iff {n : ℕ} [NeZero n] {e : IdemOP n} {x : Fin n} :
    x ∈ zeroKer n e ↔ e.1.1.unop x = e.1.1.unop 0 := by
  simp [zeroKer, Fin.ext_iff]

private lemma zero_mem_zeroKer {n : ℕ} [NeZero n] (e : IdemOP n) : (0 : Fin n) ∈ zeroKer n e :=
  mem_zeroKer_iff.mpr rfl

private lemma one_le_card_zeroKer {n : ℕ} [NeZero n] (e : IdemOP n) : 1 ≤ (zeroKer n e).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_zeroKer e⟩

private lemma card_zeroKer_le {n : ℕ} [NeZero n] (e : IdemOP n) : (zeroKer n e).card ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private lemma card_zeroKer_eq_iff {n : ℕ} [NeZero n] (e : IdemOP n) :
    (zeroKer n e).card = n ↔ ∀ x : Fin n, e.1.1.unop x = e.1.1.unop 0 := by
  have hcard : (zeroKer n e).card = n ↔ (zeroKer n e).card = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
  rw [hcard, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  simp [mem_zeroKer_iff]

private def constIdemOPEquivFin (n : ℕ) [NeZero n] :
    {e : IdemOP n // (zeroKer n e).card = n} ≃ Fin n where
  toFun e := e.1.1.1.unop 0
  invFun c :=
    ⟨mkIdemOP (fun _ ↦ c) (IsCyclicSeq.const c) (fun _ ↦ rfl),
      (card_zeroKer_eq_iff _).mpr fun _ ↦ rfl⟩
  left_inv e := Subtype.ext (idemOP_ext fun x ↦ ((card_zeroKer_eq_iff e.1).mp e.2 x).symm)
  right_inv _ := rfl

private abbrev IdemOPWithCard (n k : ℕ) [NeZero n] : Type :=
  {e : IdemOP n // (zeroKer n e).card = k}

private def idemOPPartitionEquiv (n : ℕ) [NeZero n] :
    IdemOP n ≃ Fin n ⊕ Σ r : Fin (n - 1), IdemOPWithCard n (r.1 + 1) where
  toFun e :=
    if h : (zeroKer n e).card = n then
      Sum.inl ((constIdemOPEquivFin n) ⟨e, h⟩)
    else
      have h1 := one_le_card_zeroKer e
      have h2 := card_zeroKer_le e
      have hlt : (zeroKer n e).card < n := lt_of_le_of_ne h2 h
      Sum.inr ⟨⟨(zeroKer n e).card - 1, by omega⟩,
        ⟨e, by change (zeroKer n e).card = (zeroKer n e).card - 1 + 1; omega⟩⟩
  invFun
    | Sum.inl c => ((constIdemOPEquivFin n).symm c).1
    | Sum.inr ⟨_, e⟩ => e.1
  left_inv e := by
    dsimp only
    split_ifs with h
    · exact congrArg Subtype.val ((constIdemOPEquivFin n).left_inv ⟨e, h⟩)
    · rfl
  right_inv
    | Sum.inl c => by
      dsimp only
      have hc : (zeroKer n ((constIdemOPEquivFin n).symm c).1).card = n :=
        ((constIdemOPEquivFin n).symm c).2
      simp only [hc, ↓reduceDIte]
      exact congrArg Sum.inl ((constIdemOPEquivFin n).right_inv c)
    | Sum.inr ⟨r, e⟩ => by
      dsimp only
      have hne : (zeroKer n e.1).card ≠ n := by
        rw [e.2]
        have := r.isLt
        omega
      simp only [hne, ↓reduceDIte]
      congr 1
      have hr : (⟨(zeroKer n e.1).card - 1, by
          have := one_le_card_zeroKer e.1
          have := card_zeroKer_le e.1
          omega⟩ : Fin (n - 1)) = r := Fin.ext (by
        change (zeroKer n e.1).card - 1 = r.1
        rw [e.2]
        omega)
      refine Sigma.ext hr ?_
      have hheq :
          ∀ {k₁ k₂ : ℕ} {e₁ : IdemOPWithCard n k₁} {e₂ : IdemOPWithCard n k₂},
            k₁ = k₂ → e₁.1 = e₂.1 → HEq e₁ e₂ := by
        intro k₁ k₂ e₁ e₂ hk he
        subst hk
        exact heq_of_eq (Subtype.ext he)
      exact hheq (by change (zeroKer n e.1).card - 1 + 1 = r.1 + 1; rw [e.2]; omega) rfl

private def convexBlock (n k : ℕ) [NeZero n] (hkn : k < n) (s : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ n - k ≤ (x - (⟨s.1, by omega⟩ + 1)).val

private lemma mem_convexBlock_iff {n k : ℕ} [NeZero n] (hkn : k < n) {s : Fin k} {x : Fin n} :
    x ∈ convexBlock n k hkn s ↔ n - k ≤ (x - (⟨s.1, by omega⟩ + 1)).val := by
  simp [convexBlock]

private lemma card_convexBlock {n k : ℕ} [NeZero n] (hkn : k < n) (s : Fin k) :
    (convexBlock n k hkn s).card = k := by
  let a₀ : Fin n := ⟨s.1, by omega⟩ + 1
  have e : {x : Fin n // x ∈ convexBlock n k hkn s} ≃ Fin k :=
    { toFun := fun x ↦ ⟨(x.1 - a₀).val - (n - k), by
        have hx := (mem_convexBlock_iff hkn).mp x.2
        have hlt := (x.1 - a₀).isLt
        omega⟩
      invFun := fun j ↦
        have hlt : n - k + j.1 < n := by have := j.isLt; omega
        ⟨a₀ + ⟨n - k + j.1, hlt⟩,
          (mem_convexBlock_iff hkn).mpr (by
            change n - k ≤ (a₀ + ⟨n - k + j.1, hlt⟩ - a₀).val
            rw [add_sub_cancel_left]
            change n - k ≤ n - k + j.1
            omega)⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only
        have hx : n - k ≤ (x.1 - a₀).val := (mem_convexBlock_iff hkn).mp x.2
        have hsub : (⟨n - k + ((x.1 - a₀).val - (n - k)), by
            have := (x.1 - a₀).isLt; omega⟩ : Fin n) = x.1 - a₀ :=
          Fin.ext (by change n - k + ((x.1 - a₀).val - (n - k)) = (x.1 - a₀).val; omega)
        rw [hsub, add_sub_cancel])
      right_inv := fun j ↦ Fin.ext (by
        dsimp only
        rw [add_sub_cancel_left]
        change (n - k + j.1) - (n - k) = j.1
        omega) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]

private lemma zero_mem_convexBlock {n k : ℕ} [NeZero n] (hkn : k < n) (s : Fin k) :
    (0 : Fin n) ∈ convexBlock n k hkn s := by
  rw [mem_convexBlock_iff hkn]
  let s' : Fin n := ⟨s.1, by omega⟩
  have hs'_val : s'.1 = s.1 := rfl
  have hs1 : s'.1 + 1 < n := by have := s.isLt; omega
  have ha0 : (s' + 1 : Fin n).val = s'.1 + 1 := fin_val_add_one_of_lt' hs1
  have h0lt : (0 : Fin n) < s' + 1 := Fin.lt_def.mpr (by rw [Fin.val_zero, ha0]; omega)
  rw [fin_val_sub_of_lt' h0lt, ha0, Fin.val_zero]
  have := s.isLt
  omega

private lemma eq_of_convexBlock_eq {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k < n)
    {s₁ s₂ : Fin k} (h : convexBlock n k hkn s₁ = convexBlock n k hkn s₂) :
    s₁ = s₂ := by
  let s₁' : Fin n := ⟨s₁.1, by omega⟩
  let s₂' : Fin n := ⟨s₂.1, by omega⟩
  have h1_in : s₁' ∈ convexBlock n k hkn s₁ := by
    rw [mem_convexBlock_iff hkn]
    have hs1 : s₁' - (s₁' + 1) = -1 := by
      simp [sub_eq_add_neg, add_comm]
    rw [hs1]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    have hneg : (-1 : Fin n).val = n - 1 := by subst hm; simp
    rw [hneg]
    omega
  have h1_out : s₁' + 1 ∉ convexBlock n k hkn s₁ := by
    rw [mem_convexBlock_iff hkn, sub_self, Fin.val_zero]
    omega
  rw [h] at h1_in h1_out
  rw [mem_convexBlock_iff hkn] at h1_in h1_out
  have hs12 : n - k ≤ ((s₁' - s₂') - 1 : Fin n).val := by
    have heq : s₁' - (s₂' + 1) = (s₁' - s₂') - 1 := sub_add_eq_sub_sub _ _ _
    rwa [← heq]
  have hlt12 : (s₁' - s₂').val < n - k := by
    have heq : (s₁' + 1) - (s₂' + 1) = s₁' - s₂' := add_sub_add_right_eq_sub _ _ _
    rw [← heq]
    exact lt_of_not_ge h1_out
  have hzero : s₁' - s₂' = 0 := by
    by_contra hne
    have hpos : (0 : Fin n) < s₁' - s₂' := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hne)
    have h1le : (1 : Fin n) ≤ s₁' - s₂' := by
      rw [Fin.le_def, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      exact Fin.lt_def.mp hpos
    rw [fin_val_sub_of_le' h1le, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hs12
    omega
  have hs_eq : s₁' = s₂' := sub_eq_zero.mp hzero
  exact Fin.ext (by simpa [s₁', s₂'] using congrArg Fin.val hs_eq)

private lemma existsUnique_convexBlock_of_isCyclicConvex {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (hkn : k < n) {K : Finset (Fin n)} (hconv : IsCyclicConvex (K : Set (Fin n)))
    (hcard : K.card = k) (h0 : (0 : Fin n) ∈ K) :
    ∃! s : Fin k, K = convexBlock n k hkn s := by
  obtain ⟨i, j, hij⟩ := hconv
  have hj1 : j + 1 ≠ i := by
    intro heq
    have hj : j = i - 1 := by
      have := congrArg (· - 1) heq
      simpa using this
    subst hj
    have huniv : (K : Set (Fin n)) = Set.univ := by rw [hij, finCyclicInterval_sub_one]
    have hKu : K = Finset.univ := Finset.coe_injective (by simpa using huniv)
    rw [hKu, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hcard_ji : K.card = (j - i).val + 1 := by
    have e : {x : Fin n // x ∈ K} ≃ Fin ((j - i).val + 1) :=
      { toFun := fun x ↦ ⟨(x.1 - i).val, by
          have hx : x.1 ∈ finCyclicInterval i j := by rw [← hij]; exact x.2
          rw [mem_finCyclicInterval_iff] at hx
          exact Nat.lt_succ_of_le hx⟩
        invFun := fun r ↦
          have hr_lt : r.1 < n := by have := (j - i).isLt; have := r.isLt; omega
          ⟨i + ⟨r.1, hr_lt⟩, by
            have hr : (⟨r.1, hr_lt⟩ : Fin n) ≤ j - i :=
              Fin.mk_le_mk.mpr (Nat.le_of_lt_succ r.isLt)
            have hx : i + ⟨r.1, hr_lt⟩ ∈ finCyclicInterval i j := by
              rw [mem_finCyclicInterval_iff, add_sub_cancel_left]
              exact hr
            rwa [← hij] at hx⟩
        left_inv := fun x ↦ Subtype.ext (by
          dsimp only
          have hsub : (⟨(x.1 - i).val, (x.1 - i).isLt⟩ : Fin n) = x.1 - i := Fin.ext rfl
          rw [hsub, add_sub_cancel])
        right_inv := fun r ↦ Fin.ext (by
          dsimp only
          rw [add_sub_cancel_left]) }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  have hji_val : (j - i).val = k - 1 := by omega
  have h0_mem : 0 - i ≤ j - i := by
    have h0set : (0 : Fin n) ∈ (K : Set (Fin n)) := h0
    rwa [hij, mem_finCyclicInterval_iff] at h0set
  have hji_eq : j - i = ⟨k - 1, by omega⟩ := Fin.ext hji_val
  have hi_eq : i = j - ⟨k - 1, by omega⟩ := by
    rw [← hji_eq, sub_sub_cancel]
  have hj_lt : j.val < k := by
    by_contra hnot
    rw [not_lt] at hnot
    have hk1_le : (⟨k - 1, by omega⟩ : Fin n) ≤ j :=
      Fin.le_def.mpr (by change k - 1 ≤ j.val; omega)
    have hi_val : i.val = j.val - (k - 1) := by
      rw [hi_eq, fin_val_sub_of_le' hk1_le]
    have hi_pos : (0 : Fin n) < i := Fin.lt_def.mpr (by rw [Fin.val_zero, hi_val]; omega)
    have h0i_val : (0 - i : Fin n).val = n - i.val := by
      rw [fin_val_sub_of_lt' hi_pos, Fin.val_zero, add_zero]
    have h0le : (0 - i : Fin n).val ≤ (j - i).val := h0_mem
    rw [h0i_val, hi_val, hji_val] at h0le
    have := j.isLt
    omega
  have hK_eq : K = convexBlock n k hkn ⟨j.val, hj_lt⟩ := by
    ext x
    have hxK : x ∈ K ↔ x - i ≤ j - i := by
      change x ∈ (K : Set (Fin n)) ↔ _
      rw [hij, mem_finCyclicInterval_iff]
    rw [hxK, mem_convexBlock_iff hkn]
    have hs_eq : (⟨(⟨j.val, hj_lt⟩ : Fin k).1, by omega⟩ : Fin n) = j := Fin.ext rfl
    rw [hs_eq]
    have hsub_u : x - (j + 1) = (x - i) - ((j - i) + 1) := by
      rw [sub_add_eq_sub_sub, ← sub_sub_sub_cancel_right x j i, ← sub_add_eq_sub_sub]
    have hji1_lt : (j - i).val + 1 < n := by rw [hji_val]; omega
    have hji1_val : ((j - i) + 1 : Fin n).val = k := by
      rw [fin_val_add_one_of_lt' hji1_lt, hji_val]
      omega
    rw [hsub_u]
    set u := x - i
    have hle_iff : u ≤ j - i ↔ u.val < k := by
      rw [Fin.le_def, hji_val]
      omega
    rw [hle_iff]
    by_cases hu : u.val < k
    · have hlt : u < (j - i) + 1 := Fin.lt_def.mpr (by rw [hji1_val]; exact hu)
      rw [fin_val_sub_of_lt' hlt, hji1_val]
      simp only [hu, true_iff]
      omega
    · have hle : (j - i) + 1 ≤ u := Fin.le_def.mpr (by rw [hji1_val]; omega)
      rw [fin_val_sub_of_le' hle, hji1_val]
      simp only [hu, false_iff, not_le]
      have := u.isLt
      omega
  exact ⟨⟨j.val, hj_lt⟩, hK_eq,
    fun s hs ↦ eq_of_convexBlock_eq hk1 hkn (hs.symm.trans hK_eq)⟩

private lemma isCyclicSeq_add_const_iff {n t : ℕ} [NeZero n] (a₀ : Fin n)
    (g : Fin t → Fin n) :
    IsCyclicSeq (fun z ↦ a₀ + g z) ↔ IsCyclicSeq g := by
  have h1 := isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq a₀ (fun z ↦ a₀ + g z)
  rw [isCyclicSeq_shiftedLinearOrder_iff] at h1
  simpa [add_sub_cancel_left] using h1.symm

private noncomputable def chooseBlock (n k : ℕ) [NeZero n] (hk1 : 1 ≤ k) (hkn : k < n)
    (e : IdemOPWithCard n k) : Fin k :=
  have hconv : IsCyclicConvex ((zeroKer n e.1 : Finset (Fin n)) : Set (Fin n)) := by
    have hset : ((zeroKer n e.1 : Finset (Fin n)) : Set (Fin n)) =
        e.1.1.1.unop ⁻¹' {e.1.1.1.unop 0} := by
      ext x
      exact mem_zeroKer_iff
    rw [hset]
    exact isCyclicConvex_preimage_singleton e.1.1.2 ⟨0, rfl⟩
  Classical.choose (existsUnique_convexBlock_of_isCyclicConvex hk1 hkn hconv e.2
    (zero_mem_zeroKer e.1)).exists

private lemma zeroKer_eq_convexBlock_chooseBlock (n k : ℕ) [NeZero n] (hk1 : 1 ≤ k)
    (hkn : k < n) (e : IdemOPWithCard n k) :
    zeroKer n e.1 = convexBlock n k hkn (chooseBlock n k hk1 hkn e) := by
  have hconv : IsCyclicConvex ((zeroKer n e.1 : Finset (Fin n)) : Set (Fin n)) := by
    have hset : ((zeroKer n e.1 : Finset (Fin n)) : Set (Fin n)) =
        e.1.1.1.unop ⁻¹' {e.1.1.1.unop 0} := by
      ext x
      exact mem_zeroKer_iff
    rw [hset]
    exact isCyclicConvex_preimage_singleton e.1.1.2 ⟨0, rfl⟩
  exact Classical.choose_spec (existsUnique_convexBlock_of_isCyclicConvex hk1 hkn hconv e.2
    (zero_mem_zeroKer e.1)).exists

private lemma chooseBlock_eq_of_zeroKer_eq (n k : ℕ) [NeZero n] (hk1 : 1 ≤ k) (hkn : k < n)
    (e : IdemOPWithCard n k) {s : Fin k} (hs : zeroKer n e.1 = convexBlock n k hkn s) :
    chooseBlock n k hk1 hkn e = s :=
  eq_of_convexBlock_eq hk1 hkn ((zeroKer_eq_convexBlock_chooseBlock n k hk1 hkn e).symm.trans hs)

private noncomputable def idemOPWithCardToFun (n k : ℕ) [NeZero n] (hk1 : 1 ≤ k) (hkn : k < n) :
    IdemOPWithCard n k → Fin k × Fin k × IdemO (n - k) := fun e ↦
  let K : Finset (Fin n) := zeroKer n e.1
  let s : Fin k := chooseBlock n k hk1 hkn e
  have hs : K = convexBlock n k hkn s := zeroKer_eq_convexBlock_chooseBlock n k hk1 hkn e
  let a₀ : Fin n := ⟨s.1, by omega⟩ + 1
  let h : Fin n → Fin n := fun z ↦ e.1.1.1.unop (a₀ + z) - a₀
  have h_ge : ∀ {z : Fin n}, n - k ≤ z.val → h z = e.1.1.1.unop 0 - a₀ := fun {z} hz ↦ by
    have haz : a₀ + z ∈ K := by
      rw [hs, mem_convexBlock_iff hkn, add_sub_cancel_left]
      exact hz
    rw [mem_zeroKer_iff] at haz
    simp [h, haz]
  have h_lt : ∀ {z : Fin n}, z.val < n - k → (h z).val < n - k := fun {z} hz ↦ by
    have haz : a₀ + z ∉ K := by
      rw [hs, mem_convexBlock_iff hkn, add_sub_cancel_left]
      omega
    rw [mem_zeroKer_iff] at haz
    have hfa : e.1.1.1.unop (a₀ + z) ∉ K := by
      rw [mem_zeroKer_iff, idemOP_apply_apply]
      exact haz
    rw [hs, mem_convexBlock_iff hkn] at hfa
    exact lt_of_not_ge hfa
  have hj_ge : n - k ≤ (e.1.1.1.unop 0 - a₀).val := by
    have h0K : e.1.1.1.unop 0 ∈ K := by
      rw [mem_zeroKer_iff, idemOP_apply_apply]
    rw [hs, mem_convexBlock_iff hkn] at h0K
    exact h0K
  let j : Fin k := ⟨(e.1.1.1.unop 0 - a₀).val - (n - k), by
    have := (e.1.1.1.unop 0 - a₀).isLt; omega⟩
  have h_cyc : IsCyclicSeq h := by
    have hrot : IsCyclicSeq (fun z : Fin n ↦ e.1.1.1.unop (z + a₀)) :=
      (IsCyclicSeq.rotate e.1.1.1.unop a₀).mpr e.1.1.2
    have hrot' : IsCyclicSeq (fun z : Fin n ↦ e.1.1.1.unop (a₀ + z)) := by
      simpa only [add_comm] using hrot
    exact (isCyclicSeq_shiftedLinearOrder_iff a₀ _).mp
      ((isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq a₀ _).mpr hrot')
  have h_neg1 : h (-1) = e.1.1.1.unop 0 - a₀ := by
    apply h_ge
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    have hval : (-1 : Fin n).val = n - 1 := by subst hm; simp
    rw [hval]
    omega
  have h_drop : h 0 < h (-1) := by
    have h0_lt : (h 0).val < n - k := h_lt (by rw [Fin.val_zero]; omega)
    rw [h_neg1]
    exact Fin.lt_def.mpr (by omega)
  have h_nc : ¬ (Set.range h).Subsingleton := fun hsub ↦
    h_drop.ne (hsub ⟨0, rfl⟩ ⟨-1, rfl⟩)
  have h_mono : Monotone h :=
    (mem_orderPreservingMonoid_iff_apply_zero_lt_neg_one (α := MulOpposite.op h) h_cyc h_nc).mpr
      h_drop
  let g_fun : Fin (n - k) → Fin (n - k) := fun y ↦
    ⟨(h ⟨y.1, by omega⟩).1, h_lt y.isLt⟩
  have hg_mono : Monotone g_fun := fun y₁ y₂ hy ↦
    h_mono (Fin.mk_le_mk.mpr hy)
  have hg_idem : ∀ y : Fin (n - k), g_fun (g_fun y) = g_fun y := fun y ↦ Fin.ext <| by
    let z : Fin n := ⟨y.1, by omega⟩
    have hz_eq : (⟨(g_fun y).1, by omega⟩ : Fin n) = h z := Fin.ext rfl
    change (h ⟨(g_fun y).1, by omega⟩).1 = (h z).1
    rw [hz_eq]
    have hhh : h (h z) = h z := by
      dsimp only [h]
      rw [add_sub_cancel, idemOP_apply_apply]
    exact congrArg Fin.val hhh
  (s, j, mkIdemO g_fun hg_mono hg_idem)

private def idemOPWithCardInvFun (n k : ℕ) [NeZero n] (hk1 : 1 ≤ k) (hkn : k < n) :
    Fin k × Fin k × IdemO (n - k) → IdemOPWithCard n k := fun ⟨s, j, g⟩ ↦
  let a₀ : Fin n := ⟨s.1, by omega⟩ + 1
  let h : Fin n → Fin n := fun z ↦
    if hz : z.val < n - k then ⟨(g.1.1.unop ⟨z.1, hz⟩).1, by omega⟩
    else ⟨n - k + j.1, by have := j.isLt; omega⟩
  let f : Fin n → Fin n := fun x ↦ a₀ + h (x - a₀)
  have h_mono : Monotone h := fun z₁ z₂ hz ↦ by
    change h z₁ ≤ h z₂
    dsimp only [h]
    by_cases h₁ : z₁.val < n - k <;> by_cases h₂ : z₂.val < n - k
    · simp only [h₁, ↓reduceDIte, h₂]
      exact g.1.2 (Fin.mk_le_mk.mpr hz)
    · simp only [h₁, ↓reduceDIte, h₂]
      exact Fin.mk_le_mk.mpr (by have := (g.1.1.unop ⟨z₁.1, h₁⟩).isLt; omega)
    · exfalso; have := Fin.le_def.mp hz; omega
    · simp only [h₁, ↓reduceDIte, h₂, le_rfl]
  have f_cyc : IsCyclicSeq f := by
    have h_cyc : IsCyclicSeq h := IsCyclicSeq.of_monotone h_mono
    have ha_cyc : IsCyclicSeq (fun z ↦ a₀ + h z) := (isCyclicSeq_add_const_iff a₀ h).mpr h_cyc
    have hrot := (IsCyclicSeq.rotate (fun z ↦ a₀ + h z) (-a₀)).mpr ha_cyc
    simpa only [f, sub_eq_add_neg] using hrot
  have h_idem : ∀ z : Fin n, h (h z) = h z := fun z ↦ by
    dsimp only [h]
    by_cases hz : z.val < n - k
    · have hlt : (⟨(g.1.1.unop ⟨z.1, hz⟩).1, by omega⟩ : Fin n).val < n - k :=
        (g.1.1.unop ⟨z.1, hz⟩).isLt
      simp only [hz, ↓reduceDIte, hlt]
      apply Fin.ext
      have h1 := idemO_apply_apply g ⟨z.1, hz⟩
      have hcast :
          (⟨(⟨(g.1.1.unop ⟨z.1, hz⟩).1, by omega⟩ : Fin n).val, hlt⟩ : Fin (n - k)) =
            g.1.1.unop ⟨z.1, hz⟩ := Fin.ext rfl
      change (g.1.1.unop ⟨(⟨(g.1.1.unop ⟨z.1, hz⟩).1, by omega⟩ : Fin n).val, hlt⟩).1 =
        (g.1.1.unop ⟨z.1, hz⟩).1
      rw [hcast]
      exact congrArg Fin.val h1
    · have hnot : ¬ (⟨n - k + j.1, by have := j.isLt; omega⟩ : Fin n).val < n - k := by
        change ¬ n - k + j.1 < n - k
        omega
      simp only [hz, ↓reduceDIte, hnot]
  have f_idem : ∀ x : Fin n, f (f x) = f x := fun x ↦ by
    change a₀ + h ((a₀ + h (x - a₀)) - a₀) = a₀ + h (x - a₀)
    rw [add_sub_cancel_left, h_idem]
  let e : IdemOP n := mkIdemOP f f_cyc f_idem
  have hker : zeroKer n e = convexBlock n k hkn s := by
    have h0not : ¬ (0 - a₀).val < n - k := by
      have h0mem := zero_mem_convexBlock hkn s
      rw [mem_convexBlock_iff hkn] at h0mem
      exact not_lt_of_ge h0mem
    have hf0 : f 0 = a₀ + ⟨n - k + j.1, by have := j.isLt; omega⟩ := by
      change a₀ + h (0 - a₀) = _
      simp only [h, h0not, ↓reduceDIte]
    ext x
    rw [mem_zeroKer_iff, mem_convexBlock_iff hkn]
    change f x = f 0 ↔ _
    rw [hf0]
    change a₀ + h (x - a₀) = a₀ + ⟨n - k + j.1, by have := j.isLt; omega⟩ ↔ _
    rw [add_right_inj]
    by_cases hx : (x - a₀).val < n - k
    · simp only [h, hx, ↓reduceDIte]
      constructor
      · intro heq
        have hval := congrArg Fin.val heq
        change (g.1.1.unop ⟨(x - a₀).val, hx⟩).1 = n - k + j.1 at hval
        have hlt := (g.1.1.unop ⟨(x - a₀).val, hx⟩).isLt
        omega
      · intro hge
        change n - k ≤ (x - a₀).val at hge
        omega
    · simp only [h, hx, ↓reduceDIte, true_iff]
      exact le_of_not_gt hx
  ⟨e, by rw [hker, card_convexBlock hkn s]⟩

private lemma idemOPWithCardInvFun_apply (n k : ℕ) [NeZero n] (hk1 : 1 ≤ k) (hkn : k < n)
    (s j : Fin k) (g : IdemO (n - k)) (x : Fin n) :
    (idemOPWithCardInvFun n k hk1 hkn (s, j, g)).1.1.1.unop x =
      (⟨s.1, by omega⟩ + 1 : Fin n) +
        (if hz : (x - (⟨s.1, by omega⟩ + 1 : Fin n)).val < n - k then
          ⟨(g.1.1.unop ⟨(x - (⟨s.1, by omega⟩ + 1 : Fin n)).val, hz⟩).1, by omega⟩
        else ⟨n - k + j.1, by have := j.isLt; omega⟩) :=
  rfl

private noncomputable def idemOPWithCardEquiv (n k : ℕ) [NeZero n] (hk1 : 1 ≤ k) (hkn : k < n) :
    IdemOPWithCard n k ≃ Fin k × Fin k × IdemO (n - k) where
  toFun := idemOPWithCardToFun n k hk1 hkn
  invFun := idemOPWithCardInvFun n k hk1 hkn
  left_inv e := by
    apply Subtype.ext
    apply idemOP_ext
    intro x
    dsimp only [idemOPWithCardToFun, idemOPWithCardInvFun]
    set s : Fin k := chooseBlock n k hk1 hkn e
    have hs : zeroKer n e.1 = convexBlock n k hkn s :=
      zeroKer_eq_convexBlock_chooseBlock n k hk1 hkn e
    set a₀ : Fin n := ⟨s.1, by omega⟩ + 1
    change a₀ + _ = e.1.1.1.unop x
    split_ifs with hz
    · have hz' : (x - a₀).val < n - k := hz
      have hsub_x :
          (⟨(⟨(x - a₀).val, hz'⟩ : Fin (n - k)).1, by omega⟩ : Fin n) = x - a₀ :=
        Fin.ext rfl
      have heq :
          (⟨(e.1.1.1.unop (a₀ + ⟨(⟨(x - a₀).val, hz'⟩ : Fin (n - k)).1, by omega⟩) -
            a₀).val, by
            have := (e.1.1.1.unop
              (a₀ + ⟨(⟨(x - a₀).val, hz'⟩ : Fin (n - k)).1, by omega⟩) - a₀).isLt
            omega⟩ : Fin n) = e.1.1.1.unop x - a₀ := by
        apply Fin.ext
        change (e.1.1.1.unop (a₀ + ⟨(⟨(x - a₀).val, hz'⟩ : Fin (n - k)).1, by omega⟩) -
          a₀).val = (e.1.1.1.unop x - a₀).val
        rw [hsub_x, add_sub_cancel]
      exact (congrArg (a₀ + ·) heq).trans (add_sub_cancel a₀ _)
    · have hmem : x ∈ zeroKer n e.1 := by
        rw [hs, mem_convexBlock_iff hkn]
        exact le_of_not_gt hz
      rw [mem_zeroKer_iff] at hmem
      have hj_ge : n - k ≤ (e.1.1.1.unop 0 - a₀).val := by
        have h0K : e.1.1.1.unop 0 ∈ zeroKer n e.1 := by
          rw [mem_zeroKer_iff, idemOP_apply_apply]
        rw [hs, mem_convexBlock_iff hkn] at h0K
        exact h0K
      have heq : (⟨n - k + ((e.1.1.1.unop 0 - a₀).val - (n - k)), by
          have := (e.1.1.1.unop 0 - a₀).isLt; omega⟩ : Fin n) = e.1.1.1.unop 0 - a₀ :=
        Fin.ext (by change n - k + ((e.1.1.1.unop 0 - a₀).val - (n - k)) = _; omega)
      rw [heq, add_sub_cancel, hmem]
  right_inv := fun ⟨s, j, g⟩ ↦ by
    set e' : IdemOPWithCard n k := idemOPWithCardInvFun n k hk1 hkn (s, j, g)
    have hker : zeroKer n e'.1 = convexBlock n k hkn s := by
      let a₀ : Fin n := ⟨s.1, by omega⟩ + 1
      have h0not : ¬ (0 - a₀).val < n - k := by
        have h0mem := zero_mem_convexBlock hkn s
        rw [mem_convexBlock_iff hkn] at h0mem
        exact not_lt_of_ge h0mem
      ext x
      rw [mem_zeroKer_iff, mem_convexBlock_iff hkn]
      dsimp only [e']
      rw [idemOPWithCardInvFun_apply, idemOPWithCardInvFun_apply]
      change a₀ + _ = a₀ + _ ↔ _
      rw [add_right_inj]
      have h0not' : ¬ (0 - (⟨s.1, by omega⟩ + 1 : Fin n)).val < n - k := h0not
      simp only [h0not', ↓reduceDIte]
      by_cases hx : (x - a₀).val < n - k
      · have hx' : (x - (⟨s.1, by omega⟩ + 1 : Fin n)).val < n - k := hx
        simp only [hx', ↓reduceDIte]
        constructor
        · intro heq
          have hval := congrArg Fin.val heq
          have hlt := (g.1.1.unop ⟨(x - (⟨s.1, by omega⟩ + 1 : Fin n)).val, hx'⟩).isLt
          change (g.1.1.unop ⟨(x - (⟨s.1, by omega⟩ + 1 : Fin n)).val, hx'⟩).1 =
            n - k + j.1 at hval
          omega
        · intro hge
          change n - k ≤ (x - a₀).val at hge
          omega
      · have hx' : ¬ (x - (⟨s.1, by omega⟩ + 1 : Fin n)).val < n - k := hx
        simp only [hx', ↓reduceDIte, true_iff]
        exact le_of_not_gt hx
    have hs_eq : chooseBlock n k hk1 hkn e' = s :=
      chooseBlock_eq_of_zeroKer_eq n k hk1 hkn e' hker
    dsimp only [idemOPWithCardToFun]
    refine Prod.ext hs_eq (Prod.ext ?_ ?_)
    · apply Fin.ext
      let a₀ : Fin n := ⟨s.1, by omega⟩ + 1
      have ha₀_eq : (⟨(chooseBlock n k hk1 hkn e').1, by
          have := (chooseBlock n k hk1 hkn e').isLt; omega⟩ + 1 : Fin n) = a₀ :=
        congrArg (· + 1) (Fin.ext (congrArg (Fin.val : Fin k → ℕ) hs_eq))
      have h0not : ¬ (0 - a₀).val < n - k := by
        have h0mem := zero_mem_convexBlock hkn s
        rw [mem_convexBlock_iff hkn] at h0mem
        exact not_lt_of_ge h0mem
      have hf0 : e'.1.1.1.unop 0 - a₀ = ⟨n - k + j.1, by have := j.isLt; omega⟩ := by
        dsimp only [e']
        rw [idemOPWithCardInvFun_apply]
        change (a₀ + _) - a₀ = _
        rw [add_sub_cancel_left]
        have h0not' : ¬ (0 - (⟨s.1, by omega⟩ + 1 : Fin n)).val < n - k := h0not
        simp only [h0not', ↓reduceDIte]
      change (e'.1.1.1.unop 0 - (⟨(chooseBlock n k hk1 hkn e').1, _⟩ + 1)).val - (n - k) = j.1
      rw [ha₀_eq, hf0]
      change n - k + j.1 - (n - k) = j.1
      omega
    · apply idemO_ext
      intro y
      apply Fin.ext
      let a₀ : Fin n := ⟨s.1, by omega⟩ + 1
      have hlt_cb : (chooseBlock n k hk1 hkn e').1 < n := by
        have := (chooseBlock n k hk1 hkn e').isLt
        omega
      have ha₀_eq : (⟨(chooseBlock n k hk1 hkn e').1, hlt_cb⟩ + 1 : Fin n) = a₀ :=
        congrArg (· + 1) (Fin.ext (congrArg (Fin.val : Fin k → ℕ) hs_eq))
      change (e'.1.1.1.unop (⟨(chooseBlock n k hk1 hkn e').1, hlt_cb⟩ + 1 +
          ⟨y.1, by omega⟩) -
        (⟨(chooseBlock n k hk1 hkn e').1, hlt_cb⟩ + 1)).val = (g.1.1.unop y).1
      rw [ha₀_eq]
      dsimp only [e']
      rw [idemOPWithCardInvFun_apply]
      change ((a₀ + _) - a₀).val = (g.1.1.unop y).1
      rw [add_sub_cancel_left]
      simp only [a₀, add_sub_cancel_left]
      have hy_lt : (⟨y.1, by omega⟩ : Fin n).val < n - k := y.isLt
      simp only [hy_lt, ↓reduceDIte]

private instance instFiniteIdemOP (n : ℕ) : Finite (IdemOP n) :=
  Finite.of_injective (fun e (x : Fin n) ↦ e.1.1.unop x) fun _ _ h ↦ idemOP_ext (congrFun h)

private instance instFiniteIdemOPWithCard (n k : ℕ) [NeZero n] :
    Finite (IdemOPWithCard n k) :=
  Subtype.finite

private instance instFiniteIdemO (n : ℕ) : Finite (IdemO n) :=
  Finite.of_injective (fun e (x : Fin n) ↦ e.1.1.unop x) fun _ _ h ↦ idemO_ext (congrFun h)

/-- The number of idempotents (`Nat.card`) in $\mathrm{OP}_n$ equals
$n + \sum_{k=1}^{n-1} k^2 F_{2(n-k)}$ for all $n \ge 1$. -/
theorem natCard_idempotents_orientationPreservingMonoid (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {e : orientationPreservingMonoid n // IsIdempotentElem e} =
      n + ∑ k ∈ Finset.Ico 1 n, k ^ 2 * Nat.fib (2 * (n - k)) := by
  have : NeZero n := ⟨by omega⟩
  have hpart := Nat.card_congr (idemOPPartitionEquiv n)
  rw [Nat.card_sum, Nat.card_fin, Nat.card_sigma] at hpart
  have hterm : ∀ r : Fin (n - 1),
      Nat.card (IdemOPWithCard n (r.1 + 1)) = (r.1 + 1) ^ 2 * Nat.fib (2 * (n - (r.1 + 1))) := by
    intro r
    have hr1 : 1 ≤ r.1 + 1 := by omega
    have hrn : r.1 + 1 < n := by have := r.isLt; omega
    have he := Nat.card_congr (idemOPWithCardEquiv n (r.1 + 1) hr1 hrn)
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin,
      natCard_idempotents_orderPreservingMonoid (n - (r.1 + 1)) (by omega)] at he
    rw [he, sq, mul_assoc]
  rw [hpart, Finset.sum_congr rfl fun r _ ↦ hterm r,
    Fin.sum_univ_eq_sum_range fun k ↦ (k + 1) ^ 2 * Nat.fib (2 * (n - (k + 1))),
    Finset.sum_Ico_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm 1 k]

/-- The number of idempotents (`Fintype.card`) in $\mathrm{OP}_n$ equals
$n + \sum_{k=1}^{n-1} k^2 F_{2(n-k)}$ for all $n \ge 1$. -/
theorem card_idempotents_orientationPreservingMonoid (n : ℕ) (hn : 1 ≤ n)
    [Fintype {e : orientationPreservingMonoid n // IsIdempotentElem e}] :
    Fintype.card {e : orientationPreservingMonoid n // IsIdempotentElem e} =
      n + ∑ k ∈ Finset.Ico 1 n, k ^ 2 * Nat.fib (2 * (n - k)) := by
  rw [← Nat.card_eq_fintype_card, natCard_idempotents_orientationPreservingMonoid n hn]

end IdempotentsLemma29

section Theorem210

private lemma sum_range_fib_two_mul_sub (n : ℕ) :
    ∑ k ∈ Finset.range n, Nat.fib (2 * (n - k)) = Nat.fib (2 * n + 1) - 1 := by
  have hrev : ∑ k ∈ Finset.range n, Nat.fib (2 * (n - k)) =
      ∑ k ∈ Finset.range n, Nat.fib (2 * (k + 1)) := by
    have h := Finset.sum_range_reflect (fun k ↦ Nat.fib (2 * (k + 1))) n
    rw [← h]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    congr 2
    omega
  rw [hrev]
  have heven := sum_fib_even n
  rw [Finset.sum_range_succ'] at heven
  simp only [mul_zero, Nat.fib_zero, add_zero] at heven
  exact heven

private lemma sum_range_eq_sum_Ico {f : ℕ → ℕ} (hf0 : f 0 = 0) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.Ico 1 n, f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ', hf0, add_zero, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (congrArg Finset.range (by omega)) fun k _ ↦ ?_
  rw [add_comm 1 k]

private lemma sum_Ico_mul_fib_two_mul_sub_add (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, k * Nat.fib (2 * (n - k)) + n = Nat.fib (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
    have hsplit : ∑ k ∈ Finset.range n, (1 + k) * Nat.fib (2 * (n + 1 - (1 + k))) =
        ∑ k ∈ Finset.range n, Nat.fib (2 * (n - k)) +
          ∑ k ∈ Finset.range n, k * Nat.fib (2 * (n - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show n + 1 - (1 + k) = n - k by omega]
      ring
    have hzero : ∑ k ∈ Finset.range n, k * Nat.fib (2 * (n - k)) =
        ∑ k ∈ Finset.Ico 1 n, k * Nat.fib (2 * (n - k)) :=
      sum_range_eq_sum_Ico (by simp) n hn
    rw [hsplit, hzero, sum_range_fib_two_mul_sub]
    have hpos : 1 ≤ Nat.fib (2 * n + 1) := Nat.fib_pos.mpr (by omega)
    have hfib : Nat.fib (2 * (n + 1)) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.fib_add_two]
    omega

/-- Weighted Fibonacci sum identity:
$\sum_{k=1}^{n-1} k F_{2(n-k)} = F_{2n} - n$ for all $n \ge 1$. -/
theorem sum_Ico_mul_fib_two_mul_sub (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, k * Nat.fib (2 * (n - k)) = Nat.fib (2 * n) - n := by
  have h := sum_Ico_mul_fib_two_mul_sub_add n hn
  omega

/-- Difference recurrence (additive form) for $|E(\mathrm{OP}_n)|$:
$|E(\mathrm{OP}_{n+1})| + 2n = |E(\mathrm{OP}_n)| + F_{2n} + F_{2n+2}$ for all $n \ge 1$. -/
theorem natCard_idempotents_orientationPreservingMonoid_succ_add (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {e : orientationPreservingMonoid (n + 1) // IsIdempotentElem e} + 2 * n =
      Nat.card {e : orientationPreservingMonoid n // IsIdempotentElem e} +
        Nat.fib (2 * n) + Nat.fib (2 * n + 2) := by
  rw [natCard_idempotents_orientationPreservingMonoid (n + 1) (by omega),
    natCard_idempotents_orientationPreservingMonoid n hn,
    Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
  have hsplit : ∑ k ∈ Finset.range n, (1 + k) ^ 2 * Nat.fib (2 * (n + 1 - (1 + k))) =
      ∑ k ∈ Finset.range n, k ^ 2 * Nat.fib (2 * (n - k)) +
        2 * ∑ k ∈ Finset.range n, k * Nat.fib (2 * (n - k)) +
        ∑ k ∈ Finset.range n, Nat.fib (2 * (n - k)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 1 - (1 + k) = n - k by omega]
    ring
  have hsq : ∑ k ∈ Finset.range n, k ^ 2 * Nat.fib (2 * (n - k)) =
      ∑ k ∈ Finset.Ico 1 n, k ^ 2 * Nat.fib (2 * (n - k)) :=
    sum_range_eq_sum_Ico (by simp) n hn
  have hlin : ∑ k ∈ Finset.range n, k * Nat.fib (2 * (n - k)) =
      ∑ k ∈ Finset.Ico 1 n, k * Nat.fib (2 * (n - k)) :=
    sum_range_eq_sum_Ico (by simp) n hn
  rw [hsplit, hsq, hlin, sum_range_fib_two_mul_sub]
  have hsum_lin := sum_Ico_mul_fib_two_mul_sub_add n hn
  have hpos : 1 ≤ Nat.fib (2 * n + 1) := Nat.fib_pos.mpr (by omega)
  have hfib : Nat.fib (2 * n + 2) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) :=
    Nat.fib_add_two
  omega

/-- Difference recurrence for $|E(\mathrm{OP}_n)|$:
$|E(\mathrm{OP}_{n+1})| - |E(\mathrm{OP}_n)| = F_{2n} + F_{2n+2} - 2n$ for all $n \ge 1$. -/
theorem natCard_idempotents_orientationPreservingMonoid_succ_sub (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {e : orientationPreservingMonoid (n + 1) // IsIdempotentElem e} -
        Nat.card {e : orientationPreservingMonoid n // IsIdempotentElem e} =
      Nat.fib (2 * n) + Nat.fib (2 * n + 2) - 2 * n := by
  have h := natCard_idempotents_orientationPreservingMonoid_succ_add n hn
  omega

/-- Additive form of the closed-form Fibonacci identity for $|E(\mathrm{OP}_n)|$:
$|E(\mathrm{OP}_n)| + (n^2 - n + 2) = F_{2n-1} + F_{2n+1}$ for all $n \ge 1$. -/
theorem natCard_idempotents_orientationPreservingMonoid_add_eq_fib (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {e : orientationPreservingMonoid n // IsIdempotentElem e} + (n ^ 2 - n + 2) =
      Nat.fib (2 * n - 1) + Nat.fib (2 * n + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [natCard_idempotents_orientationPreservingMonoid 1 le_rfl]
    decide
  | succ n hn ih =>
    have hstep := natCard_idempotents_orientationPreservingMonoid_succ_add n hn
    have hn_sq : n ≤ n ^ 2 := calc
      n = n * 1 := (mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n hn
      _ = n ^ 2 := (sq n).symm
    have hsq1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    have hquad : (n + 1) ^ 2 - (n + 1) + 2 = (n ^ 2 - n + 2) + 2 * n := by omega
    have hfib1 : Nat.fib (2 * (n + 1) - 1) = Nat.fib (2 * n - 1) + Nat.fib (2 * n) := by
      rw [show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega, Nat.fib_add_two,
        show (2 * n - 1) + 1 = 2 * n by omega]
    have hfib2 : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.fib_add_two]
    rw [hquad, hfib1, hfib2]
    omega

/-- The number of idempotents (`Nat.card`) in $\mathrm{OP}_n$ equals
$F_{2n-1} + F_{2n+1} - (n^2 - n + 2)$ for all $n \ge 1$. -/
theorem natCard_idempotents_orientationPreservingMonoid_eq_fib (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {e : orientationPreservingMonoid n // IsIdempotentElem e} =
      Nat.fib (2 * n - 1) + Nat.fib (2 * n + 1) - (n ^ 2 - n + 2) := by
  have h := natCard_idempotents_orientationPreservingMonoid_add_eq_fib n hn
  omega

/-- The number of idempotents (`Fintype.card`) in $\mathrm{OP}_n$ equals
$F_{2n-1} + F_{2n+1} - (n^2 - n + 2)$ for all $n \ge 1$. -/
theorem card_idempotents_orientationPreservingMonoid_eq_fib (n : ℕ) (hn : 1 ≤ n)
    [Fintype {e : orientationPreservingMonoid n // IsIdempotentElem e}] :
    Fintype.card {e : orientationPreservingMonoid n // IsIdempotentElem e} =
      Nat.fib (2 * n - 1) + Nat.fib (2 * n + 1) - (n ^ 2 - n + 2) := by
  rw [← Nat.card_eq_fintype_card, natCard_idempotents_orientationPreservingMonoid_eq_fib n hn]

end Theorem210

end Papers.arxiv_2611_20987
