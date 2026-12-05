module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Chetan Patil, Vinayak Joshi,
   "On $S$-prime and $S$-primary elements in multiplicative lattices", arXiv:2606.11932,
   https://arxiv.org/abs/2606.11932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Chetan Patil, and Vinayak Joshi,
"On S-prime and S-primary elements in multiplicative lattices", arXiv:2606.11932 (v1),
https://arxiv.org/abs/2606.11932. Original paper copyright (c) 2026 Sachin Sarode, Chetan Patil,
and Vinayak Joshi, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_11932/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_11932.Defs
public import Papers.arxiv_2606_11932.MulClosed
public import Papers.arxiv_2606_11932.SPrime

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.Basic

/-!
# $S$-Primary Elements in Multiplicative Lattices

Section 3 of `arXiv:2606.11932v1` (*On $S$-prime and $S$-primary elements in multiplicative
lattices* by Sachin Sarode, Chetan Patil, and Vinayak Joshi) in `Papers.arxiv_2606_11932`.

## Main declarations

- `IsPrimary.isSPrimary_mul_of_mem`, `IsSPrimary.isSPrime_radical`,
  `isSPrimary_iff_exists_isPrimary_residual`, `IsSPrimary.exists_isPrimary_residual`,
  `isSPrimary_iff_isPrimary_of_disjoint_zeroDivisors`, `isSPrimary_iff_quotient`
- `isSPrimary_iff_forall_finProd_le`, `IsSPrimary.exists_mul_le_or_mul_le_radical_finProd`,
  `not_isSPrimary_of_forall_finProd_le_counterexample`
- `monotone_residual_mul_pow`, `monotone_residual_pow`,
  `isSStationaryChain_residual_pow_of_isStationaryChain`,
  `isStationaryChain_residual_mul_pow_of_isPrimary_residual`,
  `IsSPrimary.exists_isStationaryChain_and_isSStationaryChain_of_isCompactElement`,
  `TruncatedPowSeqRing`, `not_isStationaryChain_residual_of_noncompact_counterexample`
- `isSPrimary_prod_top_iff`, `isSPrimary_top_prod_iff`,
  `isSPrimary_span_twelve_int_powers_three`, `not_isPrimary_span_twelve_int`,
  `not_isSPrime_span_twelve_int_powers_three`

## Formalization Notes

- **Finite-product converse (lines 344–349)**: refuted by
  `not_isSPrimary_of_forall_finProd_le_counterexample`; repaired by
  `isSPrimary_iff_forall_finProd_le`.
- **Residual chains without compactness of `l` (lines 361–380)**: refuted by
  `not_isStationaryChain_residual_of_noncompact_counterexample` on `TruncatedPowSeqRing`.
- **Typo in `\label{P3.10.2}` (line 386)**: "$L_1$" for "$L_2$"; `isSPrimary_top_prod_iff`
  uses `L₂`.
-/

public section

namespace Papers.arxiv_2606_11932

open MultiplicativeLattice
open scoped MultiplicativeLattice

section Helpers

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c; exacts [Or.inl rfl, Or.inr rfl]

private lemma residual_eq_self_of_disjoint_zeroDivisors {L : Type*} [CommMonoid L]
    [CompleteLattice L] [IsQuantale L] [IsIntegral L] {S : Set L} {q : L}
    (hdisj : ∀ t ∈ S, ¬ t ≤ q)
    (hZ : Disjoint {x : Quotient q | x ≠ ⊥ ∧ IsZeroDivisor x} (quotientImageSet q S))
    {s : L} (hs : s ∈ S) : residual q s = q := by
  refine le_antisymm ?_ (le_residual_iff.mpr (mul_le_left q s))
  by_contra hnot
  have hlt_s : q < s ⊔ q :=
    lt_of_le_of_ne le_sup_right fun heq ↦ hdisj s hs (le_sup_left.trans_eq heq.symm)
  have hlt_r : q < residual q s ⊔ q :=
    lt_of_le_of_ne le_sup_right fun heq ↦ hnot (le_sup_left.trans_eq heq.symm)
  have hmul : (s ⊔ q) * (residual q s ⊔ q) ≤ q := by
    rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
    exact sup_le (sup_le (mul_residual_le q s) (mul_le_right s q))
      (sup_le (mul_le_left q (residual q s)) (mul_le_left q q))
  exact Set.disjoint_left.mp hZ
    (Quotient.ne_bot_and_isZeroDivisor_iff.mpr ⟨hlt_s, residual q s ⊔ q, hlt_r, hmul⟩)
    (mk_sup_mem_quotientImageSet hs)

private lemma isSPrimary_swap_of {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁]
    [IsVLattice L₁] [CommMonoid L₂] [CompleteLattice L₂] [IsVLattice L₂]
    {S₁ : Set L₁} {S₂ : Set L₂} {x : L₁ × L₂} (hx : IsSPrimary (S₁ ×ˢ S₂) x) :
    IsSPrimary (S₂ ×ˢ S₁) x.swap := by
  rw [isSPrimary_iff] at hx ⊢
  obtain ⟨hx_lt, hdisj, s, hs, hmul⟩ := hx
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hx_lt.ne
      (Prod.ext (congrArg Prod.snd htop) (congrArg Prod.fst htop)),
    fun t ht hle ↦ hdisj t.swap ⟨ht.2, ht.1⟩ ⟨hle.2, hle.1⟩,
    s.swap, ⟨hs.2, hs.1⟩, fun c d hcd ↦ ?_⟩
  rcases hmul c.swap d.swap ⟨hcd.2, hcd.1⟩ with hsc | hsd
  · exact Or.inl ⟨hsc.2, hsc.1⟩
  · rw [radical_prod] at hsd ⊢; exact Or.inr ⟨hsd.2, hsd.1⟩

private lemma isSPrimary_swap_iff {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁]
    [IsVLattice L₁] [CommMonoid L₂] [CompleteLattice L₂] [IsVLattice L₂]
    {S₁ : Set L₁} {S₂ : Set L₂} {x : L₁ × L₂} :
    IsSPrimary (S₁ ×ˢ S₂) x ↔ IsSPrimary (S₂ ×ˢ S₁) x.swap :=
  ⟨isSPrimary_swap_of, fun h ↦ by simpa using isSPrimary_swap_of h⟩

private lemma residual_radical_eq_radical_residual_of_witness {L : Type*} [CommMonoid L]
    [CompleteLattice L] [IsQuantale L] [IsIntegral L] [IsCompactlyGeneratedMul L]
    {S : Set L} (hS : IsMulClosed S) {q : L} (hdisj : ∀ t ∈ S, ¬ t ≤ q) {s : L} (hs : s ∈ S)
    (hmul : ∀ c d : L, c * d ≤ q → s * c ≤ q ∨ s * d ≤ radical q) :
    residual (radical q) s = radical (residual q s) := by
  refine le_antisymm ?_ (le_residual_iff.mpr ?_)
  · rw [le_iff_forall_isCompactElement]
    intro z hz hzs
    obtain ⟨n, hn, hpow⟩ := (compact_le_radical_iff
      (IsCompactlyGeneratedMul.isCompactElement_mul (hS.isCompactElement hs) hz)).mp
      (mul_comm s z ▸ le_residual_iff.mp hzs)
    have hszn : s * z ^ n ≤ q := (hmul (z ^ n) (s ^ n)
      (by rw [← mul_pow, mul_comm z s]; exact hpow)).resolve_right
      (hS.not_le_radical_of_forall_not_le hdisj (hS.mul_mem hs (hS.pow_mem hs n)))
    exact (compact_le_radical_iff hz).mpr ⟨n, hn, le_residual_iff.mpr (by rwa [mul_comm])⟩
  · rw [mul_comm]
    exact (mul_radical_le_radical_mul s (residual q s)).trans (radical_mono (mul_residual_le q s))

private lemma isPrimary_residual_of_witness {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsQuantale L] [IsIntegral L] [IsCompactlyGeneratedMul L] {S : Set L} (hS : IsMulClosed S)
    {q : L} (hdisj : ∀ t ∈ S, ¬ t ≤ q) {s : L} (hs : s ∈ S)
    (hmul : ∀ c d : L, c * d ≤ q → s * c ≤ q ∨ s * d ≤ radical q) :
    IsPrimary (residual q s) := by
  rw [isPrimary_iff]
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_, fun a b hab ↦ ?_⟩
  · have hle : ⊤ * s ≤ q := htop ▸ residual_mul_le q s; rw [top_mul] at hle; exact hdisj s hs hle
  · have hsab : (s * a) * b ≤ q := by
      rw [mul_comm s a, mul_assoc, mul_comm s b, ← mul_assoc]; exact le_residual_iff.mp hab
    rcases hmul (s * a) b hsab with hssa | hsb
    · have hsa : s * a ≤ q :=
        (hmul a (s * s) (by rwa [mul_comm a (s * s), mul_assoc])).resolve_right
          (hS.not_le_radical_of_forall_not_le hdisj (hS.mul_mem hs (hS.mul_mem hs hs)))
      exact Or.inl (le_residual_iff.mpr (by rwa [mul_comm]))
    · rw [← residual_radical_eq_radical_residual_of_witness hS hdisj hs hmul]
      exact Or.inr (le_residual_iff.mpr (by rwa [mul_comm]))

private lemma isPrimary_finProd_le {M : Type*} [CommMonoid M] [CompleteLattice M] {Q : M}
    (hQ : IsPrimary Q) :
    ∀ (n : ℕ) (f : Fin (n + 2) → M),
      (∏ k, f k) ≤ Q → f 0 ≤ Q ∨ ∃ k : Fin (n + 2), k ≠ 0 ∧ f k ≤ radical Q
  | 0, f, hf => by
    rw [Fin.prod_univ_two] at hf
    exact ((isPrimary_iff.mp hQ).2 (f 0) (f 1) hf).imp id fun h1 ↦ ⟨1, by decide, h1⟩
  | n + 1, f, hf => by
    rw [Fin.prod_univ_castSucc] at hf
    rcases (isPrimary_iff.mp hQ).2 _ (f (Fin.last (n + 2))) hf with hinit | hlast
    · rcases isPrimary_finProd_le hQ n (fun k ↦ f k.castSucc) hinit with h0 | ⟨k, hk0, hkrad⟩
      · exact Or.inl h0
      · exact Or.inr
          ⟨k.castSucc, fun h ↦ hk0 (Fin.ext (by simpa using congrArg Fin.val h)), hkrad⟩
    · exact Or.inr
        ⟨Fin.last (n + 2), fun h ↦ Nat.succ_ne_zero (n + 1) (congrArg Fin.val h), hlast⟩

end Helpers

/-! ### Stability, Residual, Zero-Divisor, Quotient, and Finite-Product Theorems -/

section SPrimaryCLattice

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
  [IsCompactlyGeneratedMul L]

/-- In a compactly generated integral multiplicative lattice, if `q` is primary with
`∀ t ∈ S, ¬ t ≤ q`, then `s * q` is `S`-primary for every `s ∈ S`. -/
theorem IsPrimary.isSPrimary_mul_of_mem {S : Set L} {q s : L} (hs : s ∈ S) (hq : IsPrimary q)
    (hdisj : ∀ t ∈ S, ¬ t ≤ q) : IsSPrimary S (s * q) := by
  rw [isPrimary_iff] at hq; rw [isSPrimary_iff]
  refine ⟨(mul_le_right s q).trans_lt hq.1,
    fun t ht hle ↦ hdisj t ht (hle.trans (mul_le_right s q)), s, hs, fun c d hcd ↦ ?_⟩
  rcases hq.2 c d (hcd.trans (mul_le_right s q)) with hc | hd
  · exact Or.inl (mul_le_mul_left' hc s)
  · exact Or.inr ((mul_le_mul_left' hd s).trans (mul_radical_le_radical_mul s q))

/-- A proper element `q` satisfying `∀ t ∈ S, ¬ t ≤ q` for a multiplicatively closed subset `S`
is `S`-primary iff `residual q s` is primary for some `s ∈ S`. -/
theorem isSPrimary_iff_exists_isPrimary_residual {S : Set L} (hS : IsMulClosed S) {q : L}
    (hq : IsProper q) (hdisj : ∀ t ∈ S, ¬ t ≤ q) :
    IsSPrimary S q ↔ ∃ s ∈ S, IsPrimary (residual q s) := by
  rw [isSPrimary_iff]
  refine ⟨fun ⟨_, _, s, hs, hmul⟩ ↦ ⟨s, hs, isPrimary_residual_of_witness hS hdisj hs hmul⟩,
    fun ⟨s, hs, hprim⟩ ↦ ⟨isProper_iff.mp hq, hdisj, s, hs, fun c d hcd ↦ ?_⟩⟩
  rcases (isPrimary_iff.mp hprim).2 c d
      (hcd.trans (le_residual_iff.mpr (mul_le_left q s))) with hc | hd
  · exact Or.inl (by rwa [mul_comm, ← le_residual_iff])
  · exact Or.inr (((mul_le_mul_left' hd s).trans
      (mul_radical_le_radical_mul s (residual q s))).trans (radical_mono (mul_residual_le q s)))

/-- If `q` is `S`-primary for a multiplicatively closed subset `S`, then `residual q s` is primary
for some `s ∈ S`. -/
theorem IsSPrimary.exists_isPrimary_residual {S : Set L} (hS : IsMulClosed S) {q : L}
    (hq : IsSPrimary S q) : ∃ s ∈ S, IsPrimary (residual q s) :=
  (isSPrimary_iff_exists_isPrimary_residual hS hq.isProper fun _ ht ↦ hq.not_le ht).mp hq

/-- The radical of an `S`-primary element for a multiplicatively closed subset `S` is `S`-prime.
-/
theorem IsSPrimary.isSPrime_radical {S : Set L} (hS : IsMulClosed S) {q : L}
    (hq : IsSPrimary S q) : IsSPrime S (radical q) := by
  have hdisj : ∀ t ∈ S, ¬ t ≤ q := fun _ ht ↦ hq.not_le ht
  have hdisj_rad : ∀ t ∈ S, ¬ t ≤ radical q :=
    fun _ ht ↦ hS.not_le_radical_of_forall_not_le hdisj ht
  obtain ⟨s, hs, hmul⟩ := hq.exists_mul_le
  rw [isSPrime_iff_exists_isPrime_residual hS (hS.isProper_of_forall_not_le hdisj_rad) hdisj_rad]
  refine ⟨s, hs, ?_⟩
  rw [residual_radical_eq_radical_residual_of_witness hS hdisj hs hmul]
  exact (isPrimary_residual_of_witness hS hdisj hs hmul).isPrime_radical

/-- If `q` is proper with `∀ t ∈ S, ¬ t ≤ q` for `S` multiplicatively closed, and
`quotientImageSet q S` is disjoint from nonzero zero divisors of `Quotient q`, then `q` is
`S`-primary iff `q` is primary. -/
theorem isSPrimary_iff_isPrimary_of_disjoint_zeroDivisors {S : Set L} (hS : IsMulClosed S) {q : L}
    (hq : IsProper q) (hdisj : ∀ t ∈ S, ¬ t ≤ q)
    (hZ : Disjoint {x : Quotient q | x ≠ ⊥ ∧ IsZeroDivisor x} (quotientImageSet q S)) :
    IsSPrimary S q ↔ IsPrimary q := by
  rw [isSPrimary_iff_exists_isPrimary_residual hS hq hdisj]
  refine ⟨fun ⟨s, hs, hprim⟩ ↦ ?_, fun hprim ↦ ⟨1, hS.one_mem, ?_⟩⟩
  · rwa [residual_eq_self_of_disjoint_zeroDivisors hdisj hZ hs] at hprim
  · rwa [one_eq_top, residual_top]

/-- Multi-factor characterization of `S`-primary elements: `q` is `S`-primary iff there exists
`s ∈ S` such that whenever `∏ k : Fin (n + 2), f k ≤ q`, either `s * f 0 ≤ q` or
`s * f k ≤ radical q` for some `k ≠ 0`. -/
theorem isSPrimary_iff_forall_finProd_le {S : Set L} (hS : IsMulClosed S) {q : L}
    (hdisj : ∀ t ∈ S, ¬ t ≤ q) :
    IsSPrimary S q ↔
      ∃ s ∈ S, ∀ (n : ℕ) (f : Fin (n + 2) → L),
        (∏ k, f k) ≤ q → s * f 0 ≤ q ∨ ∃ k : Fin (n + 2), k ≠ 0 ∧ s * f k ≤ radical q := by
  refine ⟨fun hq ↦ ?_, fun ⟨s, hs, hprod⟩ ↦ ?_⟩
  · obtain ⟨s, hs, hmul⟩ := hq.exists_mul_le
    refine ⟨s, hs, fun n f hf ↦ ?_⟩
    rcases isPrimary_finProd_le (isPrimary_residual_of_witness hS hdisj hs hmul) n f
        (hf.trans (le_residual_iff.mpr (mul_le_left q s))) with h0 | ⟨k, hk0, hkrad⟩
    · exact Or.inl (by rwa [mul_comm, ← le_residual_iff])
    · refine Or.inr ⟨k, hk0, ?_⟩
      rw [← residual_radical_eq_radical_residual_of_witness hS hdisj hs hmul] at hkrad
      rwa [mul_comm, ← le_residual_iff]
  · rw [isSPrimary_iff]
    refine ⟨isProper_iff.mp (hS.isProper_of_forall_not_le hdisj), hdisj, s, hs, fun c d hcd ↦ ?_⟩
    let f : Fin 2 → L := fun k ↦ if k = 0 then c else d
    rcases hprod 0 f (by simpa [Fin.prod_univ_two, f] using hcd) with h0 | ⟨k, hk0, hkrad⟩
    · exact Or.inl (by simpa [f] using h0)
    · exact Or.inr (by simpa [f, hk0] using hkrad)

/-- If `q` is `S`-primary for a multiplicatively closed subset `S`, then there exists `s ∈ S` such
that every nonempty finite product `∏ k : Fin (n + 1), f k ≤ q` satisfies `s * f j ≤ q` or
`s * f k ≤ radical q` for some indices `j, k`. -/
theorem IsSPrimary.exists_mul_le_or_mul_le_radical_finProd {S : Set L} (hS : IsMulClosed S)
    {q : L} (hq : IsSPrimary S q) :
    ∃ s ∈ S, ∀ (n : ℕ) (f : Fin (n + 1) → L),
      (∏ k, f k) ≤ q → ∃ j k : Fin (n + 1), s * f j ≤ q ∨ s * f k ≤ radical q := by
  obtain ⟨s, hs, hprod⟩ := (isSPrimary_iff_forall_finProd_le hS fun _ ht ↦ hq.not_le ht).mp hq
  refine ⟨s, hs, fun n f hf ↦ ?_⟩
  cases n with
  | zero => rw [Fin.prod_univ_one] at hf; exact ⟨0, 0, Or.inl ((mul_le_right s (f 0)).trans hf)⟩
  | succ m =>
    rcases hprod m f hf with h0 | ⟨k, _, hkrad⟩
    · exact ⟨0, 0, Or.inl h0⟩
    · exact ⟨0, k, Or.inr hkrad⟩

end SPrimaryCLattice

section SPrimaryQuotientAndChains

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- For compact `i ≤ q`, `q` is `S`-primary in `L` iff `⟨q, hiq⟩` is `(quotientImageSet i S)`-
primary in `Quotient i`. -/
theorem isSPrimary_iff_quotient {S : Set L} {i q : L} (hi : IsCompactElement i) (hiq : i ≤ q) :
    IsSPrimary S q ↔ IsSPrimary (quotientImageSet i S) (⟨q, hiq⟩ : Quotient i) := by
  have hi_rad : i ≤ radical q :=
    (compact_le_radical_iff hi).mpr ⟨1, Nat.one_pos, by simpa using hiq⟩
  rw [isSPrimary_iff, isSPrimary_iff, Quotient.lt_top_iff, forall_not_le_quotientImageSet_iff hiq]
  refine and_congr_right' (and_congr_right' ⟨fun ⟨s, hs, hmul⟩ ↦ ?_, fun ⟨s', hs', hmul⟩ ↦ ?_⟩)
  · refine ⟨⟨s ⊔ i, le_sup_right⟩, mk_sup_mem_quotientImageSet hs, fun x y hxy ↦ ?_⟩
    have hxy_val : x.val * y.val ≤ q :=
      le_sup_left.trans ((Quotient.val_mul x y).symm.trans_le (Quotient.val_le_val.mpr hxy))
    rcases hmul x.val y.val hxy_val with hsx | hsy
    · left; rw [← Quotient.val_le_val, Quotient.val_mul, Quantale.sup_mul_distrib]
      exact sup_le (sup_le hsx ((mul_le_left i x.val).trans hiq)) hiq
    · right; rw [← Quotient.val_le_val, Quotient.val_radical hi, Quotient.val_mul,
        Quantale.sup_mul_distrib]
      exact sup_le (sup_le hsy ((mul_le_left i y.val).trans hi_rad)) hi_rad
  · obtain ⟨s, hs, rfl⟩ := mem_quotientImageSet_iff.mp hs'
    refine ⟨s, hs, fun c d hcd ↦ ?_⟩
    have hcd' : (⟨c ⊔ i, le_sup_right⟩ : Quotient i) * ⟨d ⊔ i, le_sup_right⟩ ≤ ⟨q, hiq⟩ := by
      rw [quotient_mk_sup_mul_mk_sup]; exact Quotient.val_le_val.mp (sup_le hcd hiq)
    rcases hmul ⟨c ⊔ i, le_sup_right⟩ ⟨d ⊔ i, le_sup_right⟩ hcd' with hsc | hsd
    · rw [quotient_mk_sup_mul_mk_sup] at hsc
      exact Or.inl (le_sup_left.trans (Quotient.val_le_val.mpr hsc))
    · rw [← Quotient.val_le_val, Quotient.val_radical hi, quotient_mk_sup_mul_mk_sup] at hsd
      exact Or.inr (le_sup_left.trans hsd)

/-- For `q, a, l : L`, `k ↦ residual q (a * l ^ (k + 1))` is monotone. -/
theorem monotone_residual_mul_pow (q a l : L) :
    Monotone (fun k : ℕ ↦ residual q (a * l ^ (k + 1))) :=
  fun _ _ hmn ↦ residual_mono_anti le_rfl (mul_le_mul_left' (pow_anti l (Nat.succ_le_succ hmn)) a)

/-- For `q, l : L`, `k ↦ residual q (l ^ (k + 1))` is monotone. -/
theorem monotone_residual_pow (q l : L) : Monotone (fun k : ℕ ↦ residual q (l ^ (k + 1))) :=
  fun _ _ hmn ↦ residual_mono_anti le_rfl (pow_anti l (Nat.succ_le_succ hmn))

/-- If `s ∈ S` and `k ↦ residual q (s * l ^ (k + 1))` is stationary, then
`k ↦ residual q (l ^ (k + 1))` is `S`-stationary. -/
theorem isSStationaryChain_residual_pow_of_isStationaryChain {S : Set L} {q s l : L} (hs : s ∈ S)
    (hstat : IsStationaryChain (fun k : ℕ ↦ residual q (s * l ^ (k + 1)))) :
    IsSStationaryChain S (fun k : ℕ ↦ residual q (l ^ (k + 1))) := by
  obtain ⟨n, hn⟩ := isStationaryChain_iff.mp hstat
  refine isSStationaryChain_iff.mpr ⟨s, hs, n, fun m hm ↦ ?_⟩
  have hle_sm : residual q (l ^ (m + 1)) ≤ residual q (s * l ^ (m + 1)) := by
    rw [le_residual_iff, ← mul_assoc, mul_comm _ s, mul_assoc]
    exact (mul_le_right s _).trans (residual_mul_le q (l ^ (m + 1)))
  rw [le_residual_iff, mul_comm s _, mul_assoc]
  exact le_residual_iff.mp (hn m hm ▸ hle_sm)

/-- If `residual q s` is primary and `l` is compact, then `k ↦ residual q (s * l ^ (k + 1))` is
stationary. -/
theorem isStationaryChain_residual_mul_pow_of_isPrimary_residual [IsCompactlyGeneratedMul L]
    {q s : L} (hs : IsPrimary (residual q s)) {l : L} (hl : IsCompactElement l) :
    IsStationaryChain (fun k : ℕ ↦ residual q (s * l ^ (k + 1))) := by
  rw [isStationaryChain_iff]
  by_cases hrad : l ≤ radical (residual q s)
  · obtain ⟨n, hn, hpow⟩ := (compact_le_radical_iff hl).mp hrad
    obtain ⟨n₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have htop : ∀ m ≥ n₀, residual q (s * l ^ (m + 1)) = ⊤ := fun m hm ↦ top_unique <| by
      rw [le_residual_iff, top_mul, mul_comm, ← le_residual_iff]
      exact (pow_anti l (Nat.succ_le_succ hm)).trans hpow
    exact ⟨n₀, fun m hm ↦ by rw [htop m hm, htop n₀ le_rfl]⟩
  · have hconst (m : ℕ) : residual q (s * l ^ (m + 1)) = residual q s := by
      rw [← residual_residual, hs.residual_eq_self fun hle ↦
        hrad (hs.isPrime_radical.le_of_pow_le hle)]
    exact ⟨0, fun m _ ↦ by rw [hconst m, hconst 0]⟩

/-- If `q` is `S`-primary for `S` multiplicatively closed, then some `s ∈ S` makes
`k ↦ residual q (s * l ^ (k + 1))` stationary for every compact `l`, and
`k ↦ residual q (l ^ (k + 1))` is `S`-stationary for every compact `l`. -/
theorem IsSPrimary.exists_isStationaryChain_and_isSStationaryChain_of_isCompactElement
    [IsCompactlyGeneratedMul L] {S : Set L} (hS : IsMulClosed S) {q : L} (hq : IsSPrimary S q) :
    (∃ s ∈ S, ∀ l : L, IsCompactElement l →
        IsStationaryChain (fun k : ℕ ↦ residual q (s * l ^ (k + 1)))) ∧
      (∀ l : L, IsCompactElement l →
        IsSStationaryChain S (fun k : ℕ ↦ residual q (l ^ (k + 1)))) := by
  obtain ⟨s, hs, hprim⟩ := hq.exists_isPrimary_residual hS
  have hstat (l : L) (hl : IsCompactElement l) :=
    isStationaryChain_residual_mul_pow_of_isPrimary_residual hprim hl
  exact ⟨⟨s, hs, hstat⟩,
    fun l hl ↦ isSStationaryChain_residual_pow_of_isStationaryChain hs (hstat l hl)⟩

end SPrimaryQuotientAndChains

/-! ### Direct Products -/

section SPrimaryProd

/-- In `L₁ × L₂` with `S₂` multiplicatively closed, `p₁` is `S₁`-primary iff `(p₁, 1)` is
`(S₁ ×ˢ S₂)`-primary. -/
theorem isSPrimary_prod_top_iff {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁]
    [IsVLattice L₁] [CommMonoid L₂] [CompleteLattice L₂] [IsVLattice L₂]
    {S₁ : Set L₁} {S₂ : Set L₂} (hS₂ : IsMulClosed S₂) {p₁ : L₁} :
    IsSPrimary S₁ p₁ ↔ IsSPrimary (S₁ ×ˢ S₂) (p₁, (1 : L₂)) := by
  have hrad_one : radical (1 : L₂) = ⊤ := top_unique <| by
    rw [← one_eq_top, radical_def]
    exact le_sSup ⟨hS₂.isCompactElement hS₂.one_mem, 1, Nat.one_pos, (one_pow 1).le⟩
  rw [isSPrimary_iff, isSPrimary_iff]
  refine ⟨fun ⟨hp₁, hdisj₁, s₁, hs₁, hmul₁⟩ ↦ ?_, fun ⟨hp, hdisj, s, hs, hmul⟩ ↦ ?_⟩
  · refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hp₁.ne (congrArg Prod.fst htop),
      fun t ht hle ↦ hdisj₁ t.1 ht.1 hle.1, (s₁, 1), ⟨hs₁, hS₂.one_mem⟩, fun c d hcd ↦ ?_⟩
    rcases hmul₁ c.1 d.1 hcd.1 with hsc | hsd
    · exact Or.inl ⟨hsc, by rw [one_eq_top]; exact le_top⟩
    · rw [radical_prod, hrad_one]; exact Or.inr ⟨hsd, le_top⟩
  · refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hp.ne (Prod.ext htop one_eq_top),
      fun t₁ ht₁ hle ↦ hdisj (t₁, 1) ⟨ht₁, hS₂.one_mem⟩ ⟨hle, le_rfl⟩,
      s.1, hs.1, fun c d hcd ↦ ?_⟩
    rcases hmul (c, 1) (d, 1) ⟨hcd, (mul_one (1 : L₂)).le⟩ with hsc | hsd
    · exact Or.inl hsc.1
    · rw [radical_prod] at hsd; exact Or.inr hsd.1

/-- In `L₁ × L₂` with `S₁` multiplicatively closed, `p₂` is `S₂`-primary iff `(1, p₂)` is
`(S₁ ×ˢ S₂)`-primary. -/
theorem isSPrimary_top_prod_iff {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁]
    [IsVLattice L₁] [CommMonoid L₂] [CompleteLattice L₂] [IsVLattice L₂]
    {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁) {p₂ : L₂} :
    IsSPrimary S₂ p₂ ↔ IsSPrimary (S₁ ×ˢ S₂) ((1 : L₁), p₂) :=
  (isSPrimary_prod_top_iff hS₁).trans isSPrimary_swap_iff

end SPrimaryProd

/-! ### Concrete `Ideal ℤ` Separation Witnesses -/

section ConcreteWitnesses

private lemma not_two_dvd_three_pow (n : ℕ) : ¬ ((2 : ℤ) ∣ 3 ^ n) := by
  have hmod : (3 : ℤ) ^ n % 2 = 1 := by
    induction n with | zero => rfl | succ k ih => rw [pow_succ]; omega
  rintro ⟨k, hk⟩; have h := congrArg (· % 2) hk; rw [hmod] at h; omega

/-- In `Ideal ℤ` with `S = {(3 ^ n) | n ∈ ℕ}`, `(12)` is `S`-primary. -/
theorem isSPrimary_span_twelve_int_powers_three :
    IsSPrimary (RingIdeal.principalSet (Submonoid.powers (3 : ℤ) : Set ℤ))
      (Ideal.span {(12 : ℤ)}) := by
  have hdisj : ∀ t ∈ RingIdeal.principalSet (Submonoid.powers (3 : ℤ) : Set ℤ),
      ¬ t ≤ Ideal.span {(4 : ℤ)} := by
    intro t ht hle
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := RingIdeal.mem_principalSet_iff.mp ht
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp hle)
    dsimp only at hk; exact not_two_dvd_three_pow n ⟨2 * k, by rw [hk]; ring⟩
  have h3 : Ideal.span {(3 : ℤ)} ∈ RingIdeal.principalSet (Submonoid.powers (3 : ℤ) : Set ℤ) :=
    RingIdeal.span_singleton_mem_principalSet (S := (Submonoid.powers (3 : ℤ) : Set ℤ))
      ⟨1, pow_one 3⟩
  have heq : Ideal.span {(3 : ℤ)} * Ideal.span {(4 : ℤ)} = Ideal.span {(12 : ℤ)} := by
    rw [Ideal.span_singleton_mul_span_singleton]; rfl
  exact heq ▸ IsPrimary.isSPrimary_mul_of_mem h3 isPrimary_span_four_int hdisj

/-- In `Ideal ℤ`, `(12)` is not primary (`4 * 3 ∈ (12)` while `4 ∉ (12)` and `3 ^ n ∉ (12)`). -/
theorem not_isPrimary_span_twelve_int : ¬ IsPrimary (Ideal.span {(12 : ℤ)}) := by
  rw [isPrimary_ideal_iff, Ideal.isPrimary_iff]
  rintro ⟨_, hprim⟩
  rcases hprim (Ideal.mem_span_singleton.mpr ⟨1, by decide⟩ : (4 : ℤ) * 3 ∈ _) with h4 | h3
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h4; omega
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h3
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hn
    exact not_two_dvd_three_pow n ⟨6 * k, by rw [hk]; ring⟩

/-- In `Ideal ℤ` with `S = {(3 ^ n) | n ∈ ℕ}`, `(12)` is not `S`-prime. -/
theorem not_isSPrime_span_twelve_int_powers_three :
    ¬ IsSPrime (RingIdeal.principalSet (Submonoid.powers (3 : ℤ) : Set ℤ))
      (Ideal.span {(12 : ℤ)}) := by
  intro hsp
  obtain ⟨_, ht, hmul⟩ := hsp.exists_mul_le
  obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := RingIdeal.mem_principalSet_iff.mp ht
  have hle : Ideal.span {(2 : ℤ)} * Ideal.span {(6 : ℤ)} ≤ Ideal.span {(12 : ℤ)} := by
    rw [Ideal.span_singleton_mul_span_singleton, show (2 : ℤ) * 6 = 12 from rfl]
  rcases hmul (Ideal.span {(2 : ℤ)}) (Ideal.span {(6 : ℤ)}) hle with h2 | h6
  · rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem] at h2
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2
    exact not_two_dvd_three_pow n
      ⟨3 * k, mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by rw [hk]; ring)⟩
  · rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem] at h6
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h6
    exact not_two_dvd_three_pow n
      ⟨k, mul_right_cancel₀ (by decide : (6 : ℤ) ≠ 0) (by rw [hk]; ring)⟩

end ConcreteWitnesses

/-! ### Erratum Counterexample 1: Multi-Factor Converse -/

section FinProdCounterexample

private lemma finProd_le_of_isPrime {R : Type*} [CommRing R] {P : Ideal R} (hP : P.IsPrime) :
    ∀ (n : ℕ) (f : Fin (n + 1) → Ideal R), (∏ k, f k) ≤ P → ∃ k : Fin (n + 1), f k ≤ P
  | 0, f, hf => ⟨0, by simpa using hf⟩
  | n + 1, f, hf => by
    rw [Fin.prod_univ_castSucc] at hf
    rcases hP.mul_le.mp hf with hinit | hlast
    · obtain ⟨k, hk⟩ := finProd_le_of_isPrime hP n (fun i ↦ f i.castSucc) hinit
      exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last (n + 1), hlast⟩

/-- Counterexample refuting the unguarded converse of the finite-product characterization of
`S`-primary elements in `Ideal (MvPolynomial (Fin 2) (ZMod 2))` with `S = {1}` and
`q = (X₀ ^ 2, X₀ * X₁)`. -/
theorem not_isSPrimary_of_forall_finProd_le_counterexample :
    let S : Set (Ideal (MvPolynomial (Fin 2) (ZMod 2))) := {(1 : Ideal _)}
    let q : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
      Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1}
    IsMulClosed S ∧ (∀ t ∈ S, ¬ t ≤ q) ∧
      (∃ s ∈ S, ∀ (n : ℕ) (f : Fin (n + 1) → Ideal (MvPolynomial (Fin 2) (ZMod 2))),
        (∏ k, f k) ≤ q → ∃ j k, s * f j ≤ q ∨ s * f k ≤ radical q) ∧
      ¬ IsSPrimary S q := by
  intro S q
  let R := MvPolynomial (Fin 2) (ZMod 2)
  let φ : R →+* Polynomial (ZMod 2) :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i = 0 then 0 else Polynomial.X)
  let ψ : Polynomial (ZMod 2) →+* R := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
  have hφ_C (a : ZMod 2) : φ (MvPolynomial.C a) = Polynomial.C a := MvPolynomial.eval₂Hom_C _ _ a
  have hφ_0 : φ (MvPolynomial.X 0) = 0 := by rw [MvPolynomial.eval₂Hom_X']; rfl
  have hφ_1 : φ (MvPolynomial.X 1) = Polynomial.X := by rw [MvPolynomial.eval₂Hom_X']; rfl
  have hψ_C (a : ZMod 2) : ψ (Polynomial.C a) = MvPolynomial.C a := Polynomial.eval₂_C _ _
  have hψ_X : ψ Polynomial.X = MvPolynomial.X 1 := Polynomial.eval₂_X _ _
  have hsub_mem : ∀ p : R, p - ψ (φ p) ∈ Ideal.span {MvPolynomial.X 0} := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [hφ_C, hψ_C, sub_self]; exact Ideal.zero_mem _
    | add a b ha hb =>
      rw [map_add, map_add,
        show a + b - (ψ (φ a) + ψ (φ b)) = (a - ψ (φ a)) + (b - ψ (φ b)) by ring]
      exact Ideal.add_mem _ ha hb
    | mul_X p i hp =>
      fin_cases i <;> dsimp
      · rw [map_mul, hφ_0, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p (Ideal.subset_span (Set.mem_singleton _))
      · rw [map_mul, hφ_1, map_mul, hψ_X, show p * MvPolynomial.X 1 - ψ (φ p) * MvPolynomial.X 1 =
          (p - ψ (φ p)) * MvPolynomial.X 1 by ring]
        exact Ideal.mul_mem_right _ _ hp
  have hker_eq : RingHom.ker φ = Ideal.span {MvPolynomial.X 0} := by
    apply le_antisymm
    · intro p hp; have hmem := hsub_mem p; rwa [RingHom.mem_ker.mp hp, map_zero, sub_zero] at hmem
    · rw [Ideal.span_le]; rintro _ rfl; exact RingHom.mem_ker.mpr hφ_0
  have hnd : NoZeroDivisors (Polynomial (ZMod 2)) := Polynomial.noZeroDivisors_iff.mpr
    ⟨fun {a b} hab ↦ by
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp_all⟩
  have hker_prime : (Ideal.span {MvPolynomial.X 0} : Ideal R).IsPrime := by
    rw [← hker_eq, Ideal.isPrime_iff]
    refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
    · have h0 : φ 1 = 0 := RingHom.mem_ker.mp (htop ▸ Submodule.mem_top); simp at h0
    · rw [RingHom.mem_ker, map_mul] at hab; exact hnd.eq_zero_or_eq_zero_of_mul_eq_zero hab
  have hq_le_ker : q ≤ Ideal.span {MvPolynomial.X 0} := by
    rw [Ideal.span_le]; rintro _ (rfl | rfl)
    · rw [pow_two]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hrad_eq : q.radical = Ideal.span {MvPolynomial.X 0} :=
    le_antisymm ((Ideal.radical_mono hq_le_ker).trans_eq hker_prime.radical)
      (Ideal.span_le.mpr fun _ h ↦ h ▸ Ideal.mem_radical_iff.mpr
        ⟨2, Ideal.subset_span (Set.mem_insert (MvPolynomial.X 0 ^ 2) _)⟩)
  refine ⟨isMulClosed_singleton_one', ?_, ?_, ?_⟩
  · rintro _ rfl hle; rw [one_eq_top] at hle
    have h0 : φ 1 = 0 := RingHom.mem_ker.mp (hker_eq.symm ▸ hq_le_ker (hle Submodule.mem_top))
    simp at h0
  · refine ⟨1, rfl, fun n f hf ↦ ?_⟩
    obtain ⟨k, hk⟩ :=
      finProd_le_of_isPrime (hrad_eq ▸ hker_prime) n f (hf.trans Ideal.le_radical)
    exact ⟨k, k, Or.inr (by rwa [one_mul, radical_ideal_eq])⟩
  · intro hq
    obtain ⟨s, hs, hmul⟩ := hq.exists_mul_le
    rw [Set.mem_singleton_iff.mp hs] at hmul
    have hprod : Ideal.span {MvPolynomial.X 0} * Ideal.span {MvPolynomial.X 1} ≤ q := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span (by simp)
    rcases hmul (Ideal.span {MvPolynomial.X 0}) (Ideal.span {MvPolynomial.X 1}) hprod with
        h0 | h1
    · rw [one_mul, Ideal.span_singleton_le_iff_mem] at h0
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h0
      have hcoeff := congrArg (fun p : R ↦ p.coeff (Finsupp.single (0 : Fin 2) 1)) hab
      have hzero : (a * MvPolynomial.X 0 ^ 2 + b * (MvPolynomial.X 0 * MvPolynomial.X 1)).coeff
          (Finsupp.single (0 : Fin 2) 1) = 0 := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, pow_two, ← mul_assoc, ← mul_assoc,
          MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
        simp [MvPolynomial.coeff_mul_X']
      have h1' : (MvPolynomial.X 0 : R).coeff (Finsupp.single (0 : Fin 2) 1) = 1 := by
        simp [MvPolynomial.coeff_X]
      exact one_ne_zero (h1'.symm.trans (hcoeff.symm.trans hzero))
    · rw [one_mul, radical_ideal_eq, hrad_eq, Ideal.span_singleton_le_iff_mem] at h1
      have h0 : φ (MvPolynomial.X 1) = 0 := RingHom.mem_ker.mp (hker_eq.symm ▸ h1)
      rw [hφ_1] at h0; exact Polynomial.X_ne_zero h0

end FinProdCounterexample

/-! ### Erratum Counterexample 2: Non-Compact `l` in Residual Chain Stationarity -/

section TruncatedPowSeqCounterexample

/-- Ring modeling `𝔽₂[x₀, x₁, …] / ({xᵢ xⱼ | i ≠ j} ∪ {xᵢ^(i+2)})`, represented as pairs of a
constant term in `ZMod 2` and a finitely supported tail indexed by `(n, j)` for `xₙ^(j+1)` with
`j ≤ n`. -/
@[ext]
structure TruncatedPowSeqRing : Type where
  /-- Constant term in `ZMod 2`. -/
  const : ZMod 2
  /-- Tail supported on positive monomials `xₙ^(j+1)` (`j ≤ n`). -/
  nilp : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2

namespace TruncatedPowSeqRing

/-- Basis product in `TruncatedPowSeqRing`, mapping `(xₙ^(j₁+1), xₘ^(j₂+1))` to `xₙ^(j₁+j₂+2)`
when `n = m` and `j₁ + j₂ + 1 < n + 1`, and `0` otherwise. -/
@[expose] noncomputable def mulBasis (p q : Σ n : ℕ, Fin (n + 1)) :
    (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2 :=
  if h : p.1 = q.1 ∧ p.2.1 + q.2.1 + 1 < p.1 + 1 then
    Finsupp.single ⟨p.1, ⟨p.2.1 + q.2.1 + 1, h.2⟩⟩ 1
  else 0

/-- Unfolding equation for `TruncatedPowSeqRing.mulBasis`. -/
lemma mulBasis_def (p q : Σ n : ℕ, Fin (n + 1)) :
    mulBasis p q = if h : p.1 = q.1 ∧ p.2.1 + q.2.1 + 1 < p.1 + 1 then
      Finsupp.single ⟨p.1, ⟨p.2.1 + q.2.1 + 1, h.2⟩⟩ 1 else 0 := rfl

/-- Bilinear multiplication on the nilpotent tail of `TruncatedPowSeqRing`. -/
@[expose] noncomputable def mulVec (f g : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) :
    (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2 :=
  f.sum fun p a ↦ g.sum fun q b ↦ (a * b) • mulBasis p q

/-- Unfolding equation for `TruncatedPowSeqRing.mulVec`. -/
lemma mulVec_def (f g : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) :
    mulVec f g = f.sum fun p a ↦ g.sum fun q b ↦ (a * b) • mulBasis p q := rfl

end TruncatedPowSeqRing

open TruncatedPowSeqRing

private lemma mulBasis_comm (p q : Σ n : ℕ, Fin (n + 1)) : mulBasis p q = mulBasis q p := by
  rcases p with ⟨n₁, ⟨j₁, hj₁⟩⟩; rcases q with ⟨n₂, ⟨j₂, hj₂⟩⟩
  by_cases hn : n₁ = n₂
  · subst hn; simp only [mulBasis_def, true_and]
    split_ifs with h₁ h₂ h₂
    · congr 2; ext; dsimp only; omega
    · exact absurd (by omega) h₂
    · exact absurd (by omega) h₁
    · rfl
  · simp [mulBasis_def, hn, Ne.symm hn]

private lemma mulVec_zero_left (g : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) : mulVec 0 g = 0 := by
  simp [mulVec_def]

private lemma mulVec_zero_right (f : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) : mulVec f 0 = 0 := by
  simp [mulVec_def]

private lemma mulVec_add_left (f₁ f₂ g : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) :
    mulVec (f₁ + f₂) g = mulVec f₁ g + mulVec f₂ g := by
  simp only [mulVec_def]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun p _ _ ↦ ?_)
  rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun q _ ↦ by rw [add_mul, add_smul]

private lemma mulVec_add_right (f g₁ g₂ : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) :
    mulVec f (g₁ + g₂) = mulVec f g₁ + mulVec f g₂ := by
  simp only [mulVec_def]; rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun p _ ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) fun q _ _ ↦ by rw [mul_add, add_smul]

private lemma mulVec_smul_left (c : ZMod 2) (f g : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) :
    mulVec (c • f) g = c • mulVec f g := by
  rcases zmod2_cases c with rfl | rfl <;> simp [mulVec_zero_left]

private lemma mulVec_smul_right (c : ZMod 2) (f g : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) :
    mulVec f (c • g) = c • mulVec f g := by
  rcases zmod2_cases c with rfl | rfl <;> simp [mulVec_zero_right]

private lemma mulVec_single_single (p q : Σ n : ℕ, Fin (n + 1)) (a b : ZMod 2) :
    mulVec (Finsupp.single p a) (Finsupp.single q b) = (a * b) • mulBasis p q := by
  simp only [mulVec_def]; rw [Finsupp.sum_single_index (by simp)]
  exact Finsupp.sum_single_index (by simp)

private lemma mulVec_comm (f g : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) : mulVec f g = mulVec g f := by
  have hsingle (p : Σ n : ℕ, Fin (n + 1)) (a : ZMod 2) :
      mulVec (Finsupp.single p a) g = mulVec g (Finsupp.single p a) := by
    induction g using Finsupp.induction with
    | zero => rw [mulVec_zero_right, mulVec_zero_left]
    | single_add q b g' _ _ ih =>
      rw [mulVec_add_right, mulVec_add_left, ih, mulVec_single_single, mulVec_single_single,
        mul_comm a b, mulBasis_comm]
  induction f using Finsupp.induction with
  | zero => rw [mulVec_zero_left, mulVec_zero_right]
  | single_add p a f' _ _ ih => rw [mulVec_add_left, mulVec_add_right, ih, hsingle p a]

private lemma mulVec_basis_single_eq (p q r : Σ n : ℕ, Fin (n + 1)) :
    mulVec (mulBasis p q) (Finsupp.single r 1) =
      if h : p.1 = q.1 ∧ q.1 = r.1 ∧ p.2.1 + q.2.1 + r.2.1 + 2 < p.1 + 1 then
        Finsupp.single ⟨p.1, ⟨p.2.1 + q.2.1 + r.2.1 + 2, h.2.2⟩⟩ 1
      else 0 := by
  rcases p with ⟨n₁, ⟨j₁, hj₁⟩⟩; rcases q with ⟨n₂, ⟨j₂, hj₂⟩⟩; rcases r with ⟨n₃, ⟨j₃, hj₃⟩⟩
  dsimp only [mulBasis_def]
  split_ifs with h12 h123 h123'
  · rw [mulVec_single_single, one_mul, one_smul, mulBasis_def]; dsimp only
    split_ifs with hL
    · congr 2; ext; dsimp only; omega
    · exact absurd ⟨h123.1.trans h123.2.1, by omega⟩ hL
  · rw [mulVec_single_single, one_mul, one_smul, mulBasis_def]; dsimp only
    split_ifs with hL
    · exact absurd ⟨h12.1, h12.1.symm.trans hL.1, by omega⟩ h123
    · rfl
  · exact absurd ⟨h123'.1, by omega⟩ h12
  · rw [mulVec_zero_left]

private lemma mulVec_basis_assoc (p q r : Σ n : ℕ, Fin (n + 1)) :
    mulVec (mulBasis p q) (Finsupp.single r 1) = mulVec (Finsupp.single p 1) (mulBasis q r) := by
  rcases p with ⟨n₁, ⟨j₁, hj₁⟩⟩; rcases q with ⟨n₂, ⟨j₂, hj₂⟩⟩; rcases r with ⟨n₃, ⟨j₃, hj₃⟩⟩
  rw [mulVec_comm (Finsupp.single ⟨n₁, ⟨j₁, hj₁⟩⟩ 1), mulVec_basis_single_eq,
    mulVec_basis_single_eq]
  dsimp only
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, rfl, _⟩ := h1; congr 2; ext; dsimp only; omega
  · exact absurd ⟨h1.2.1, (h1.1.trans h1.2.1).symm, by omega⟩ h2
  · exact absurd ⟨(h2.1.trans h2.2.1).symm, h2.1, by omega⟩ h1
  · rfl

private lemma mulVec_assoc (f g h : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) :
    mulVec (mulVec f g) h = mulVec f (mulVec g h) := by
  have hsingle2 (p q r : Σ n : ℕ, Fin (n + 1)) (a b c : ZMod 2) :
      mulVec (mulVec (Finsupp.single p a) (Finsupp.single q b)) (Finsupp.single r c) =
        mulVec (Finsupp.single p a) (mulVec (Finsupp.single q b) (Finsupp.single r c)) := by
    have hs (k : Σ n : ℕ, Fin (n + 1)) (t : ZMod 2) :
        Finsupp.single k t = t • Finsupp.single k 1 := by simp [Finsupp.smul_single]
    rw [hs p a, hs q b, hs r c]
    simp only [mulVec_smul_left, mulVec_smul_right, mulVec_single_single, one_mul, one_smul,
      mulVec_basis_assoc, smul_smul, mul_assoc]
  have hsingle12 (p q : Σ n : ℕ, Fin (n + 1)) (a b : ZMod 2) :
      mulVec (mulVec (Finsupp.single p a) (Finsupp.single q b)) h =
        mulVec (Finsupp.single p a) (mulVec (Finsupp.single q b) h) := by
    induction h using Finsupp.induction with
    | zero => simp [mulVec_zero_right]
    | single_add _ _ _ _ _ ih =>
      rw [mulVec_add_right, mulVec_add_right, mulVec_add_right, ih,
        add_right_cancel_iff, hsingle2]
  have hsingle1 (p : Σ n : ℕ, Fin (n + 1)) (a : ZMod 2) :
      mulVec (mulVec (Finsupp.single p a) g) h = mulVec (Finsupp.single p a) (mulVec g h) := by
    induction g using Finsupp.induction with
    | zero => simp [mulVec_zero_left, mulVec_zero_right]
    | single_add _ _ _ _ _ ih =>
      rw [mulVec_add_right, mulVec_add_left, mulVec_add_left, mulVec_add_right, ih,
        add_right_cancel_iff, hsingle12]
  induction f using Finsupp.induction with
  | zero => simp [mulVec_zero_left]
  | single_add _ _ _ _ _ ih =>
    rw [mulVec_add_left, mulVec_add_left, mulVec_add_left, ih, add_right_cancel_iff, hsingle1]

/-- Commutative ring structure on `TruncatedPowSeqRing`. -/
noncomputable instance instCommRingTruncatedPowSeqRing : CommRing TruncatedPowSeqRing where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.const + y.const, x.nilp + y.nilp⟩
  neg x := ⟨-x.const, -x.nilp⟩
  mul x y := ⟨x.const * y.const, x.const • y.nilp + y.const • x.nilp + mulVec x.nilp y.nilp⟩
  nsmul n x := ⟨n • x.const, n • x.nilp⟩
  zsmul n x := ⟨n • x.const, n • x.nilp⟩
  nsmul_zero _ := TruncatedPowSeqRing.ext (AddMonoid.nsmul_zero _) (AddMonoid.nsmul_zero _)
  nsmul_succ _ _ := TruncatedPowSeqRing.ext (AddMonoid.nsmul_succ _ _) (AddMonoid.nsmul_succ _ _)
  zsmul_zero' _ := TruncatedPowSeqRing.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := TruncatedPowSeqRing.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TruncatedPowSeqRing.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _)
  add_assoc _ _ _ := TruncatedPowSeqRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := TruncatedPowSeqRing.ext (zero_add _) (zero_add _)
  add_zero _ := TruncatedPowSeqRing.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := TruncatedPowSeqRing.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := TruncatedPowSeqRing.ext (add_comm _ _) (add_comm _ _)
  left_distrib x y z := TruncatedPowSeqRing.ext (mul_add _ _ _) (by
    change x.const • (y.nilp + z.nilp) + (y.const + z.const) • x.nilp +
        mulVec x.nilp (y.nilp + z.nilp) = (x.const • y.nilp + y.const • x.nilp +
        mulVec x.nilp y.nilp) + (x.const • z.nilp + z.const • x.nilp + mulVec x.nilp z.nilp)
    rw [mulVec_add_right, smul_add, add_smul]; abel)
  right_distrib x y z := TruncatedPowSeqRing.ext (add_mul _ _ _) (by
    change (x.const + y.const) • z.nilp + z.const • (x.nilp + y.nilp) +
        mulVec (x.nilp + y.nilp) z.nilp = (x.const • z.nilp + z.const • x.nilp +
        mulVec x.nilp z.nilp) + (y.const • z.nilp + z.const • y.nilp + mulVec y.nilp z.nilp)
    rw [mulVec_add_left, smul_add, add_smul]; abel)
  zero_mul x := TruncatedPowSeqRing.ext (zero_mul _) (by
    change (0 : ZMod 2) • x.nilp + x.const • 0 + mulVec 0 x.nilp = 0; simp [mulVec_zero_left])
  mul_zero x := TruncatedPowSeqRing.ext (mul_zero _) (by
    change x.const • 0 + (0 : ZMod 2) • x.nilp + mulVec x.nilp 0 = 0; simp [mulVec_zero_right])
  mul_assoc x y z := TruncatedPowSeqRing.ext (mul_assoc _ _ _) (by
    change (x.const * y.const) • z.nilp + z.const • (x.const • y.nilp + y.const • x.nilp +
        mulVec x.nilp y.nilp) + mulVec (x.const • y.nilp + y.const • x.nilp +
        mulVec x.nilp y.nilp) z.nilp = x.const • (y.const • z.nilp + z.const • y.nilp +
        mulVec y.nilp z.nilp) + (y.const * z.const) • x.nilp + mulVec x.nilp (y.const • z.nilp +
        z.const • y.nilp + mulVec y.nilp z.nilp)
    simp only [mulVec_add_left, mulVec_add_right, mulVec_smul_left, mulVec_smul_right,
      smul_add, ← mul_smul, mulVec_assoc]
    rw [mul_comm z.const x.const, mul_comm z.const y.const]; abel)
  one_mul x := TruncatedPowSeqRing.ext (one_mul _) (by
    change (1 : ZMod 2) • x.nilp + x.const • 0 + mulVec 0 x.nilp = x.nilp
    simp [mulVec_zero_left])
  mul_one x := TruncatedPowSeqRing.ext (mul_one _) (by
    change x.const • 0 + (1 : ZMod 2) • x.nilp + mulVec x.nilp 0 = x.nilp
    simp [mulVec_zero_right])
  mul_comm x y := TruncatedPowSeqRing.ext (mul_comm _ _) (by
    change x.const • y.nilp + y.const • x.nilp + mulVec x.nilp y.nilp =
      y.const • x.nilp + x.const • y.nilp + mulVec y.nilp x.nilp; rw [mulVec_comm]; abel)

private lemma mem_support_mulVec {f g : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2}
    {p : Σ n : ℕ, Fin (n + 1)} (hp : p ∈ (mulVec f g).support) :
    ∃ p₁ ∈ f.support, ∃ p₂ ∈ g.support,
      p.1 = p₁.1 ∧ p₁.1 = p₂.1 ∧ p.2.1 = p₁.2.1 + p₂.2.1 + 1 := by
  rw [Finsupp.mem_support_iff] at hp
  have hsum : (∑ p₁ ∈ f.support, ∑ p₂ ∈ g.support, ((f p₁ * g p₂) • mulBasis p₁ p₂) p) ≠ 0 := by
    simpa [mulVec_def, Finsupp.sum] using hp
  obtain ⟨p₁, hp₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨p₂, hp₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have hmb : p ∈ (mulBasis p₁ p₂).support :=
    Finsupp.mem_support_iff.mpr fun hz ↦ h2 (by simp [hz])
  rw [mulBasis_def] at hmb; split_ifs at hmb with hc
  · obtain rfl := ((Finsupp.mem_support_single _ _ _).mp hmb).1
    exact ⟨p₁, hp₁, p₂, hp₂, rfl, hc.1, rfl⟩
  · simp at hmb

private lemma pow_const_eq (r : TruncatedPowSeqRing) : ∀ n : ℕ, (r ^ n).const = r.const ^ n
  | 0 => by rw [pow_zero]; rfl
  | k + 1 => by rw [pow_succ]; change (r ^ k).const * r.const = _; rw [pow_const_eq r k, pow_succ]

private lemma pow_nilp_support_bound (f : (Σ n : ℕ, Fin (n + 1)) →₀ ZMod 2) :
    ∀ (m : ℕ), 0 < m → ∀ p ∈ ((⟨0, f⟩ : TruncatedPowSeqRing) ^ m).nilp.support,
      (∃ q ∈ f.support, p.1 = q.1) ∧ m - 1 ≤ p.2.1
  | 0, hm, _, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, p, hp => by rw [pow_one] at hp; exact ⟨⟨p, hp, rfl⟩, Nat.zero_le _⟩
  | m + 2, _, p, hp => by
    have hpow0 : ((⟨0, f⟩ : TruncatedPowSeqRing) ^ (m + 1)).const = 0 := by
      rw [pow_const_eq, zero_pow (Nat.succ_ne_zero m)]
    have hnilp : ((⟨0, f⟩ : TruncatedPowSeqRing) ^ (m + 2)).nilp =
        mulVec ((⟨0, f⟩ : TruncatedPowSeqRing) ^ (m + 1)).nilp f := by
      rw [pow_succ]; change ((⟨0, f⟩ : TruncatedPowSeqRing) ^ (m + 1)).const • f +
        (0 : ZMod 2) • _ + mulVec _ _ = _
      rw [hpow0, zero_smul, zero_smul, zero_add, zero_add]
    rw [hnilp] at hp
    obtain ⟨p₁, hp₁, _, _, heq1, _, heq2⟩ := mem_support_mulVec hp
    obtain ⟨⟨q, hq, hq1⟩, _⟩ := pow_nilp_support_bound f (m + 1) (Nat.succ_pos m) p₁ hp₁
    exact ⟨⟨q, hq, heq1.trans hq1⟩, by omega⟩

private lemma isNilpotent_of_const_eq_zero {r : TruncatedPowSeqRing} (hr : r.const = 0) :
    IsNilpotent r := by
  let M : ℕ := r.nilp.support.sup Sigma.fst + 2
  refine ⟨M, ?_⟩; rw [show r = ⟨0, r.nilp⟩ from TruncatedPowSeqRing.ext hr rfl]
  apply TruncatedPowSeqRing.ext
  · rw [pow_const_eq, zero_pow (Nat.succ_ne_zero _)]; rfl
  · change ((⟨0, r.nilp⟩ : TruncatedPowSeqRing) ^ M).nilp = 0
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨⟨q, hq, hq1⟩, _⟩ := pow_nilp_support_bound r.nilp M (Nat.succ_pos _) p hp
    have hle : p.1 ≤ r.nilp.support.sup Sigma.fst := hq1 ▸ Finset.le_sup hq
    have := p.2.isLt; omega

private lemma isUnit_of_const_eq_one {r : TruncatedPowSeqRing} (hr : r.const = 1) : IsUnit r := by
  let z : TruncatedPowSeqRing := ⟨0, r.nilp⟩
  have heq : r = 1 - (-z) := by
    rw [sub_neg_eq_add]; exact TruncatedPowSeqRing.ext
      (by change r.const = 1 + 0; rw [add_zero, hr])
      (by change r.nilp = 0 + r.nilp; rw [zero_add])
  have hgeom (x : TruncatedPowSeqRing) (k : ℕ) :
      (1 - x) * ∑ i ∈ Finset.range k, x ^ i = 1 - x ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  obtain ⟨N, hN⟩ := isNilpotent_of_const_eq_zero (r := z) rfl
  refine IsUnit.of_mul_eq_one (∑ i ∈ Finset.range N, (-z) ^ i) ?_
  rw [heq, hgeom, neg_pow, hN, mul_zero, sub_zero]

private def truncIdeal (m : ℕ) : Ideal TruncatedPowSeqRing where
  carrier := {y : TruncatedPowSeqRing | y.const = 0 ∧ ∀ p ∈ y.nilp.support, m ≤ p.2.1}
  zero_mem' := ⟨rfl, fun p hp ↦ by
    change p ∈ (0 : (Σ n, Fin (n + 1)) →₀ ZMod 2).support at hp; simp at hp⟩
  add_mem' hx hy := ⟨by change _ + _ = 0; rw [hx.1, hy.1, add_zero], fun p hp ↦ by
    change p ∈ (_ + _ : (Σ n, Fin (n + 1)) →₀ ZMod 2).support at hp
    exact (Finset.mem_union.mp (Finsupp.support_add hp)).elim (hx.2 p) (hy.2 p)⟩
  smul_mem' r y hy := by
    refine ⟨by change r.const * y.const = 0; rw [hy.1, mul_zero], fun p hp ↦ ?_⟩
    change p ∈ (r.const • y.nilp + y.const • r.nilp + mulVec r.nilp y.nilp).support at hp
    rw [hy.1, zero_smul, add_zero] at hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with hsm | hmul
    · exact hy.2 p (Finsupp.support_smul hsm)
    · obtain ⟨_, _, p₂, hp₂, _, _, heq2⟩ := mem_support_mulVec hmul; have := hy.2 p₂ hp₂; omega

private lemma singleElem_pow (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n + 2),
      (⟨0, Finsupp.single ⟨n + 1, ⟨0, Nat.zero_lt_succ (n + 1)⟩⟩ 1⟩ : TruncatedPowSeqRing) ^
          (k + 1) = ⟨0, Finsupp.single ⟨n + 1, ⟨k, hk⟩⟩ 1⟩
  | 0, _ => pow_one _
  | k + 1, hk => by
    rw [pow_succ, singleElem_pow n k (by omega)]
    apply TruncatedPowSeqRing.ext
    · rfl
    · change (0 : ZMod 2) • _ + (0 : ZMod 2) • _ + mulVec _ _ = _
      rw [zero_smul, zero_smul, zero_add, zero_add, mulVec_single_single, one_mul, one_smul,
        mulBasis_def]
      split_ifs with hc
      · rfl
      · exact absurd ⟨rfl, hk⟩ hc

/-- Counterexample showing compactness of `l` is necessary for `(2) -> (3)` and `(1) -> (4)` in
Section 3: on `Ideal TruncatedPowSeqRing`, `S = {1}`, `q = ⊥`, and `l = radical ⊥` satisfy `(1)`
and `(2)` yet fail both `(3)` and `(4)`. -/
theorem not_isStationaryChain_residual_of_noncompact_counterexample :
    let S : Set (Ideal TruncatedPowSeqRing) := {(1 : Ideal TruncatedPowSeqRing)}
    let q : Ideal TruncatedPowSeqRing := ⊥
    let l : Ideal TruncatedPowSeqRing := radical ⊥
    IsMulClosed S ∧ IsSPrimary S q ∧ IsPrimary (residual q 1) ∧
      ¬ IsStationaryChain (fun k : ℕ ↦ residual q (1 * l ^ (k + 1))) ∧
      ¬ IsSStationaryChain S (fun k : ℕ ↦ residual q (l ^ (k + 1))) := by
  intro S q l
  have hnt : Nontrivial (Ideal TruncatedPowSeqRing) :=
    ⟨⟨⊥, ⊤, fun h ↦ one_ne_zero (congrArg TruncatedPowSeqRing.const
      (Ideal.mem_bot.mp (h ▸ Submodule.mem_top : (1 : TruncatedPowSeqRing) ∈ ⊥)))⟩⟩
  have hbot_prim : IsPrimary (⊥ : Ideal TruncatedPowSeqRing) := by
    rw [isPrimary_ideal_iff, Ideal.isPrimary_iff]
    refine ⟨bot_ne_top, fun {a b} hab ↦ ?_⟩
    rw [Ideal.mem_bot] at hab ⊢
    by_cases ha : a = 0; · exact Or.inl ha
    · have hb0 : b.const = 0 := (zmod2_cases b.const).resolve_right fun hb ↦
        ha ((isUnit_of_const_eq_one hb).mul_left_eq_zero.mp hab)
      obtain ⟨n, hn⟩ := isNilpotent_of_const_eq_zero hb0
      exact Or.inr (Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_bot.mpr hn⟩)
  have hl_mem_iff : ∀ r : TruncatedPowSeqRing, r ∈ l ↔ r.const = 0 := by
    intro r; change r ∈ radical (⊥ : Ideal TruncatedPowSeqRing) ↔ r.const = 0
    rw [radical_ideal_eq, Ideal.mem_radical_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hr ↦ ?_⟩
    · have hcz : r.const ^ n = 0 := pow_const_eq r n ▸ congrArg TruncatedPowSeqRing.const
        (Ideal.mem_bot.mp hn)
      exact (zmod2_cases r.const).resolve_right fun hr1 ↦ by
        rw [hr1, one_pow] at hcz; exact one_ne_zero hcz
    · obtain ⟨n, hn⟩ := isNilpotent_of_const_eq_zero hr; exact ⟨n, Ideal.mem_bot.mpr hn⟩
  have hl_pow_le : ∀ m : ℕ, l ^ (m + 1) ≤ truncIdeal m := by
    intro m; induction m with
    | zero => rw [pow_one]; exact fun r hr ↦ ⟨(hl_mem_iff r).mp hr, fun _ _ ↦ Nat.zero_le _⟩
    | succ m ih =>
      rw [pow_succ, Ideal.mul_le]; intro x hx y hy
      have hxm := ih hx; have hy0 := (hl_mem_iff y).mp hy
      refine ⟨by change x.const * y.const = 0; rw [hxm.1, hy0, mul_zero], fun p hp ↦ ?_⟩
      change p ∈ (x.const • y.nilp + y.const • x.nilp + mulVec x.nilp y.nilp).support at hp
      rw [hxm.1, hy0, zero_smul, zero_smul, zero_add, zero_add] at hp
      obtain ⟨p₁, hp₁, _, _, _, _, heq2⟩ := mem_support_mulVec hp; have := hxm.2 p₁ hp₁; omega
  let x : ℕ → TruncatedPowSeqRing :=
    fun n ↦ ⟨0, Finsupp.single ⟨n + 1, ⟨0, Nat.zero_lt_succ (n + 1)⟩⟩ 1⟩
  have hstep : ∀ n : ℕ,
      Ideal.span {x n} ≤ residual q (l ^ (n + 2)) ∧
        ¬ Ideal.span {x n} ≤ residual q (l ^ (n + 1)) := by
    intro n
    constructor
    · rw [le_residual_iff, Ideal.mul_le]; intro a ha y hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have hy_t := hl_pow_le (n + 1) hy
      change (x n * r) * y ∈ (⊥ : Ideal TruncatedPowSeqRing); rw [Ideal.mem_bot, mul_right_comm]
      suffices x n * y = 0 by rw [this, zero_mul]
      apply TruncatedPowSeqRing.ext (by change (0 : ZMod 2) * y.const = 0; rw [zero_mul])
      change (0 : ZMod 2) • y.nilp + y.const • (x n).nilp + mulVec (x n).nilp y.nilp = 0
      rw [hy_t.1, zero_smul, zero_smul, zero_add, zero_add, ← Finsupp.support_eq_empty,
        Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨p₁, hp₁, p₂, hp₂, heq1, heq12, heq2⟩ := mem_support_mulVec hp
      have hp1_eq := ((Finsupp.mem_support_single _ _ _).mp hp₁).1
      have := p₂.2.isLt; have := p.2.isLt; have := hy_t.2 p₂ hp₂
      have : p₂.1 = n + 1 := heq12.symm.trans (congrArg Sigma.fst hp1_eq)
      have : p.1 = n + 1 := heq1.trans (congrArg Sigma.fst hp1_eq); omega
    · intro hle; rw [le_residual_iff, Ideal.mul_le] at hle
      have hzero : x n * x n ^ (n + 1) = 0 := Ideal.mem_bot.mp
        (hle (x n) (Ideal.subset_span (Set.mem_singleton (x n))) (x n ^ (n + 1))
          (Ideal.pow_mem_pow ((hl_mem_iff (x n)).mpr rfl) (n + 1)))
      rw [← pow_succ', singleElem_pow n (n + 1) (by omega)] at hzero
      have hz := congrArg (fun z : TruncatedPowSeqRing ↦ z.nilp ⟨n + 1, ⟨n + 1, by omega⟩⟩) hzero
      rw [show (0 : TruncatedPowSeqRing).nilp = 0 from rfl, Finsupp.zero_apply] at hz; simp at hz
  refine ⟨isMulClosed_singleton_one', isSPrimary_singleton_one_iff.mpr hbot_prim, ?_, ?_, ?_⟩
  · simpa [q, one_eq_top, residual_top] using hbot_prim
  · intro hst; obtain ⟨n, hn⟩ := isStationaryChain_iff.mp hst
    have heq := hn (n + 1) (Nat.le_succ n); simp only [one_mul] at heq
    exact (hstep n).2 (heq ▸ (hstep n).1)
  · intro hst; obtain ⟨s, hs, n, hn⟩ := isSStationaryChain_iff.mp hst
    rw [Set.mem_singleton_iff.mp hs] at hn
    have hle := hn (n + 1) (Nat.le_succ n); rw [one_mul] at hle
    exact (hstep n).2 ((hstep n).1.trans hle)

end TruncatedPowSeqCounterexample

end Papers.arxiv_2606_11932
