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

public import Papers.arxiv_2606_11932.Defs
public import Papers.arxiv_2606_11932.MulClosed

/-!
# $S$-Prime Elements in Multiplicative Lattices

This module formalizes Section 2 of `arXiv:2606.11932v1` (*On $S$-prime and $S$-primary elements
in multiplicative lattices* by Sachin Sarode, Chetan Patil, and Vinayak Joshi) in
`namespace Papers.arxiv_2606_11932`, building on the foundational definitions and
quotient/product APIs in `Defs.lean` and `MulClosed.lean`:

1. **Residual characterization**: `isSPrime_iff_exists_isPrime_residual` and
   `IsSPrime.exists_isPrime_residual`, characterizing $S$-primeness of $p$ by primeness of
   `residual p s` for some `s ∈ S`.
2. **Zero-divisor criterion in $L / p$**: `isSPrime_iff_isPrime_of_disjoint_zeroDivisors`, showing
   that an $S$-prime element is prime when `quotientImageSet p S` is disjoint from the nonzero
   zero divisors of `Quotient p`.
3. **Quotient invariance**: `isSPrime_iff_quotient`, characterizing $S$-primeness of $p$ above $i$
   in terms of `quotientImageSet i S`-primeness in `Quotient i`.
4. **Product stability and radical absorption**: `IsSPrime.mul_of_mem`,
   `IsSPrime.exists_mul_radical_le`, and `exists_mul_radical_finset_inf_le_of_isSPrime`.
5. **Direct products**: `isSPrime_prod_top_iff` and `isSPrime_top_prod_iff`, characterizing
   `(p₁, 1)` and `(1, p₂)` as `(S₁ ×ˢ S₂)`-prime in `L₁ × L₂`.
6. **Concrete `Ideal ℤ` witnesses**: `isMulClosed_powers_three_int`,
   `isSPrime_span_six_int_powers_three`, and `not_isPrime_span_six_int`.

## Main declarations

- `Papers.arxiv_2606_11932.isSPrime_iff_exists_isPrime_residual`,
  `Papers.arxiv_2606_11932.IsSPrime.exists_isPrime_residual`
- `Papers.arxiv_2606_11932.isSPrime_iff_isPrime_of_disjoint_zeroDivisors`
- `Papers.arxiv_2606_11932.isSPrime_iff_quotient`
- `Papers.arxiv_2606_11932.IsSPrime.mul_of_mem`
- `Papers.arxiv_2606_11932.IsSPrime.exists_mul_radical_le`,
  `Papers.arxiv_2606_11932.exists_mul_radical_finset_inf_le_of_isSPrime`
- `Papers.arxiv_2606_11932.isSPrime_prod_top_iff`,
  `Papers.arxiv_2606_11932.isSPrime_top_prod_iff`
- `Papers.arxiv_2606_11932.isMulClosed_powers_three_int`,
  `Papers.arxiv_2606_11932.isSPrime_span_six_int_powers_three`,
  `Papers.arxiv_2606_11932.not_isPrime_span_six_int`

## Source correspondence

Corresponds to `On_S-prime_and_S-primary_elements_10June_2026.tex` (`arXiv:2606.11932v1`),
Section 2 (lines 151–274):
- Lines 155–159 (Definition of $S$-prime element and $Spec_s(L)$): `IsSPrime`,
  `sPrimeSpectrum`, `isSPrime_singleton_one_iff`, `sPrimeSpectrum_singleton_one_eq` in
  `Defs.lean`.
- Lines 163–166 (Remark): `MultiplicativeLattice.le_residual_iff`.
- Lines 168–170 (Lemma `\label{L2.1}`): `isSPrime_iff_exists_isPrime_residual`,
  `IsSPrime.exists_isPrime_residual`.
- Lines 173–176 (Definition of $L/a$ and $Z(L/p)$): `MultiplicativeLattice.Quotient`,
  `MultiplicativeLattice.Quotient.ne_bot_and_isZeroDivisor_iff`, `quotientImageSet` in
  `MulClosed.lean`.
- Lines 179–186 (Proposition `\label{L2.5}`): `isSPrime_iff_isPrime_of_disjoint_zeroDivisors`.
- Lines 189–199 (Proposition): `IsMulClosed.quotientImageSet` in `MulClosed.lean`, and
  `isSPrime_iff_quotient`.
- Lines 202–207 (Lemma): `IsSPrime.mul_of_mem`.
- Lines 210–214 (Lemma `\label{L2.8}`): `IsSPrime.exists_mul_radical_le`.
- Lines 217–223 (Lemma): `exists_mul_radical_finset_inf_le_of_isSPrime`.
- Lines 229–259 (Definition of finite direct product): `Prod` instances in
  `PaperLib.Order.MultiplicativeLattice.Constructions` and `IsMulClosed.prod` in
  `MulClosed.lean`.
- Lines 261–274 (Proposition, items `\label{P2.11.1}` and `\label{P2.11.2}`):
  `isSPrime_prod_top_iff`, `isSPrime_top_prod_iff`.

## Formalization Notes

- In Proposition item `\label{P2.11.2}` (line 265), the source writes "$p_2$ is an $S_2$-prime
  element of $L_1$", a typographical error for "$L_2$"; `isSPrime_top_prod_iff` states the
  intended equivalence for `p₂ : L₂`.
- Formalization notes:
  - In the lemma at lines 202–207, the source includes the hypothesis that `q` is proper
    (`q < ⊤`); `IsSPrime.mul_of_mem` omits this redundant hypothesis so that `q = 1` is also
    covered.
  - In Lemma `\label{L2.8}` (lines 210–214), properness of `q` follows automatically from
    `q ≤ p < ⊤` and is omitted in `IsSPrime.exists_mul_radical_le`.
  - In the quotient proposition (lines 189–199), multiplicative closure of `quotientImageSet i S`
    in `MulClosed.lean` (`IsMulClosed.quotientImageSet`) uses the tacit disjointness condition
    `∀ t ∈ S, ¬ t ≤ i`, while `isSPrime_iff_quotient` itself requires only `i ≤ p`.
-/

public section

namespace Papers.arxiv_2606_11932

open MultiplicativeLattice
open scoped MultiplicativeLattice

section Helpers

private lemma residual_eq_self_of_disjoint_zeroDivisors {L : Type*} [CommMonoid L]
    [CompleteLattice L] [IsQuantale L] [IsIntegral L] {S : Set L} {p : L}
    (hdisj : ∀ t ∈ S, ¬ t ≤ p)
    (hZ : Disjoint {x : Quotient p | x ≠ ⊥ ∧ IsZeroDivisor x} (quotientImageSet p S))
    {s : L} (hs : s ∈ S) :
    residual p s = p := by
  refine le_antisymm ?_ (le_residual_iff.mpr (mul_le_left p s))
  by_contra hnot
  have hlt_s : p < s ⊔ p := lt_of_le_of_ne le_sup_right fun heq ↦
    hdisj s hs (le_sup_left.trans_eq heq.symm)
  have hlt_r : p < residual p s ⊔ p := lt_of_le_of_ne le_sup_right fun heq ↦
    hnot (le_sup_left.trans_eq heq.symm)
  have hmul : (s ⊔ p) * (residual p s ⊔ p) ≤ p := by
    rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
    exact sup_le (sup_le (mul_residual_le p s) (mul_le_right s p))
      (sup_le (mul_le_left p (residual p s)) (mul_le_left p p))
  exact Set.disjoint_left.mp hZ
    (Quotient.ne_bot_and_isZeroDivisor_iff.mpr ⟨hlt_s, residual p s ⊔ p, hlt_r, hmul⟩)
    (mk_sup_mem_quotientImageSet hs)

private lemma isSPrime_swap_of {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁]
    [CommMonoid L₂] [CompleteLattice L₂] {S₁ : Set L₁} {S₂ : Set L₂} {x : L₁ × L₂}
    (hx : IsSPrime (S₁ ×ˢ S₂) x) :
    IsSPrime (S₂ ×ˢ S₁) x.swap := by
  rw [isSPrime_iff] at hx ⊢
  obtain ⟨hx_lt, hdisj, s, hs, hmul⟩ := hx
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hx_lt.ne
      (Prod.ext (congrArg Prod.snd htop) (congrArg Prod.fst htop)),
    fun t ht hle ↦ hdisj t.swap ⟨ht.2, ht.1⟩ ⟨hle.2, hle.1⟩,
    s.swap, ⟨hs.2, hs.1⟩, fun a b hab ↦ ?_⟩
  rcases hmul a.swap b.swap ⟨hab.2, hab.1⟩ with hsa | hsb
  · exact Or.inl ⟨hsa.2, hsa.1⟩
  · exact Or.inr ⟨hsb.2, hsb.1⟩

private lemma isSPrime_swap_iff {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁]
    [CommMonoid L₂] [CompleteLattice L₂] {S₁ : Set L₁} {S₂ : Set L₂} {x : L₁ × L₂} :
    IsSPrime (S₁ ×ˢ S₂) x ↔ IsSPrime (S₂ ×ˢ S₁) x.swap :=
  ⟨isSPrime_swap_of, fun h ↦ by simpa using isSPrime_swap_of h⟩

end Helpers

/-! ### Residual, Quotient, and Zero-Divisor Characterizations -/

section SPrimeQuantale

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- In a commutative integral multiplicative lattice, a proper element `p` satisfying
`∀ t ∈ S, ¬ t ≤ p` for a multiplicatively closed subset `S` is `S`-prime if and only if
`residual p s` is prime for some `s ∈ S`. -/
theorem isSPrime_iff_exists_isPrime_residual {S : Set L} (hS : IsMulClosed S) {p : L}
    (hp : IsProper p) (hdisj : ∀ t ∈ S, ¬ t ≤ p) :
    IsSPrime S p ↔ ∃ s ∈ S, IsPrime (residual p s) := by
  rw [isSPrime_iff]
  refine ⟨fun ⟨_, _, s, hs, hmul⟩ ↦ ⟨s, hs, ?_⟩, fun ⟨s, hs, hprime⟩ ↦
    ⟨isProper_iff.mp hp, hdisj, s, hs, fun a b hab ↦ ?_⟩⟩
  · rw [isPrime_iff]
    refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_, fun a b hab ↦ ?_⟩
    · have hle : ⊤ * s ≤ p := htop ▸ residual_mul_le p s
      rw [top_mul] at hle
      exact hdisj s hs hle
    · have hsab : (s * a) * b ≤ p := by
        calc (s * a) * b = (a * b) * s := by
              rw [mul_comm s a, mul_assoc, mul_comm s b, ← mul_assoc]
          _ ≤ p := le_residual_iff.mp hab
      rcases hmul (s * a) b hsab with hssa | hsb
      · have hass : (s * s) * a ≤ p := by rwa [mul_assoc]
        have hsa : s * a ≤ p :=
          (hmul (s * s) a hass).resolve_left
            (hdisj (s * (s * s)) (hS.mul_mem hs (hS.mul_mem hs hs)))
        exact Or.inl (le_residual_iff.mpr (by rwa [mul_comm]))
      · exact Or.inr (le_residual_iff.mpr (by rwa [mul_comm]))
  · have hab' : a * b ≤ residual p s := hab.trans (le_residual_iff.mpr (mul_le_left p s))
    rcases (isPrime_iff.mp hprime).2 a b hab' with ha | hb
    · exact Or.inl (by rwa [mul_comm, ← le_residual_iff])
    · exact Or.inr (by rwa [mul_comm, ← le_residual_iff])

/-- If `p` is an `S`-prime element for a multiplicatively closed subset `S`, then
`residual p s` is prime for some `s ∈ S`. -/
theorem IsSPrime.exists_isPrime_residual {S : Set L} (hS : IsMulClosed S) {p : L}
    (hp : IsSPrime S p) :
    ∃ s ∈ S, IsPrime (residual p s) :=
  (isSPrime_iff_exists_isPrime_residual hS hp.isProper fun _ ht ↦ hp.not_le ht).mp hp

/-- If `p` is a proper element satisfying `∀ t ∈ S, ¬ t ≤ p` for a multiplicatively closed subset
`S`, and `quotientImageSet p S` is disjoint from the nonzero zero divisors of `Quotient p`, then
`p` is `S`-prime if and only if `p` is prime. -/
theorem isSPrime_iff_isPrime_of_disjoint_zeroDivisors {S : Set L} (hS : IsMulClosed S) {p : L}
    (hp : IsProper p) (hdisj : ∀ t ∈ S, ¬ t ≤ p)
    (hZ : Disjoint {x : Quotient p | x ≠ ⊥ ∧ IsZeroDivisor x} (quotientImageSet p S)) :
    IsSPrime S p ↔ IsPrime p := by
  rw [isSPrime_iff_exists_isPrime_residual hS hp hdisj]
  refine ⟨fun ⟨s, hs, hprime⟩ ↦ ?_, fun hprime ↦ ⟨1, hS.one_mem, ?_⟩⟩
  · rwa [residual_eq_self_of_disjoint_zeroDivisors hdisj hZ hs] at hprime
  · rwa [one_eq_top, residual_top]

/-- For any elements `i ≤ p` in a commutative integral multiplicative lattice and any subset
`S ⊆ L`, `p` is `S`-prime in `L` if and only if `⟨p, hip⟩` is `(quotientImageSet i S)`-prime in
`Quotient i`. -/
theorem isSPrime_iff_quotient {S : Set L} {i p : L} (hip : i ≤ p) :
    IsSPrime S p ↔ IsSPrime (quotientImageSet i S) (⟨p, hip⟩ : Quotient i) := by
  rw [isSPrime_iff, isSPrime_iff, Quotient.lt_top_iff, forall_not_le_quotientImageSet_iff hip]
  refine and_congr_right' (and_congr_right' ⟨fun ⟨s, hs, hmul⟩ ↦ ?_, fun ⟨s', hs', hmul⟩ ↦ ?_⟩)
  · refine ⟨⟨s ⊔ i, le_sup_right⟩, mk_sup_mem_quotientImageSet hs, fun x y hxy ↦ ?_⟩
    have hxy' : x.val * y.val ≤ p :=
      le_sup_left.trans ((Quotient.val_mul x y).symm.trans_le (Quotient.val_le_val.mpr hxy))
    rcases hmul x.val y.val hxy' with hsx | hsy
    · left
      rw [← Quotient.val_le_val, Quotient.val_mul, Quantale.sup_mul_distrib]
      exact sup_le (sup_le hsx ((mul_le_left i x.val).trans hip)) hip
    · right
      rw [← Quotient.val_le_val, Quotient.val_mul, Quantale.sup_mul_distrib]
      exact sup_le (sup_le hsy ((mul_le_left i y.val).trans hip)) hip
  · obtain ⟨s, hs, rfl⟩ := mem_quotientImageSet_iff.mp hs'
    refine ⟨s, hs, fun c d hcd ↦ ?_⟩
    have hcd' : (⟨c ⊔ i, le_sup_right⟩ : Quotient i) * ⟨d ⊔ i, le_sup_right⟩ ≤ ⟨p, hip⟩ := by
      rw [quotient_mk_sup_mul_mk_sup]
      exact Quotient.val_le_val.mp (sup_le hcd hip)
    rcases hmul ⟨c ⊔ i, le_sup_right⟩ ⟨d ⊔ i, le_sup_right⟩ hcd' with hsc | hsd
    · rw [quotient_mk_sup_mul_mk_sup] at hsc
      exact Or.inl (le_sup_left.trans (Quotient.val_le_val.mpr hsc))
    · rw [quotient_mk_sup_mul_mk_sup] at hsd
      exact Or.inr (le_sup_left.trans (Quotient.val_le_val.mpr hsd))

/-- If `p` is an `S`-prime element for a multiplicatively closed subset `S` and `q ≤ p`, then
`s * radical q ≤ p` for some `s ∈ S`. -/
theorem IsSPrime.exists_mul_radical_le {S : Set L} (hS : IsMulClosed S) {p q : L}
    (hp : IsSPrime S p) (hqp : q ≤ p) :
    ∃ s ∈ S, s * radical q ≤ p := by
  obtain ⟨s, hs, hprime⟩ := hp.exists_isPrime_residual hS
  have hq_res : q ≤ residual p s := hqp.trans (le_residual_iff.mpr (mul_le_left p s))
  refine ⟨s, hs, ?_⟩
  rw [mul_comm, ← le_residual_iff]
  exact radical_le_of_isPrime hprime hq_res

/-- For any finite family of `S`-prime elements indexed by `I : Finset ι` with `S`
multiplicatively closed, there exists `s ∈ S` such that `s * radical (I.inf p) ≤ I.inf p`. -/
theorem exists_mul_radical_finset_inf_le_of_isSPrime {ι : Type*} {S : Set L} (hS : IsMulClosed S)
    {I : Finset ι} {p : ι → L} (hp : ∀ i ∈ I, IsSPrime S (p i)) :
    ∃ s ∈ S, s * radical (I.inf p) ≤ I.inf p := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, hS.one_mem, by simp⟩
  | insert i J hi ih =>
    obtain ⟨s₁, hs₁, h₁⟩ :=
      (hp i (Finset.mem_insert_self i J)).exists_mul_radical_le hS le_rfl
    obtain ⟨s₂, hs₂, h₂⟩ := ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)
    refine ⟨s₁ * s₂, hS.mul_mem hs₁ hs₂, ?_⟩
    rw [Finset.inf_insert]
    refine le_inf ?_ ?_
    · calc (s₁ * s₂) * radical (p i ⊓ J.inf p)
        _ ≤ (s₁ * s₂) * radical (p i) := mul_le_mul_left' (radical_mono inf_le_left) (s₁ * s₂)
        _ = s₂ * (s₁ * radical (p i)) := by rw [mul_comm s₁ s₂, mul_assoc]
        _ ≤ s₁ * radical (p i) := mul_le_right s₂ _
        _ ≤ p i := h₁
    · calc (s₁ * s₂) * radical (p i ⊓ J.inf p)
        _ ≤ (s₁ * s₂) * radical (J.inf p) :=
          mul_le_mul_left' (radical_mono inf_le_right) (s₁ * s₂)
        _ = s₁ * (s₂ * radical (J.inf p)) := mul_assoc s₁ s₂ _
        _ ≤ s₂ * radical (J.inf p) := mul_le_right s₁ _
        _ ≤ J.inf p := h₂

end SPrimeQuantale

/-! ### Stability Under Multiplication by Elements of `S` -/

section SPrimeVLattice

/-- In a `V`-lattice, if `S` is multiplicatively closed, `q ∈ S`, and `p` is `S`-prime, then
`p * q` is `S`-prime (omitting the redundant hypothesis `IsProper q`). -/
theorem IsSPrime.mul_of_mem {L : Type*} [CommMonoid L] [CompleteLattice L] [IsVLattice L]
    {S : Set L} (hS : IsMulClosed S) {p q : L} (hq_mem : q ∈ S) (hp : IsSPrime S p) :
    IsSPrime S (p * q) := by
  rw [isSPrime_iff] at hp ⊢
  obtain ⟨hp_lt, hdisj, s, hs, hmul⟩ := hp
  refine ⟨(vMul_le_left p q).trans_lt hp_lt,
    fun t ht hle ↦ hdisj t ht (hle.trans (vMul_le_left p q)),
    q * s, hS.mul_mem hq_mem hs, fun a b hab ↦ ?_⟩
  rcases hmul a b (hab.trans (vMul_le_left p q)) with hsa | hsb
  · left
    calc (q * s) * a = (s * a) * q := by rw [mul_assoc, mul_comm q (s * a)]
      _ ≤ p * q := mul_le_mul_left hsa q
  · right
    calc (q * s) * b = (s * b) * q := by rw [mul_assoc, mul_comm q (s * b)]
      _ ≤ p * q := mul_le_mul_left hsb q

end SPrimeVLattice

/-! ### Direct Products -/

section SPrimeProd

/-- For commutative monoid complete lattices `L₁` and `L₂` with `L₂` integral (`1 = ⊤`) and `S₂`
multiplicatively closed in `L₂`, an element `p₁ : L₁` is `S₁`-prime if and only if `(p₁, 1)` is
`(S₁ ×ˢ S₂)`-prime in `L₁ × L₂`. -/
theorem isSPrime_prod_top_iff {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁]
    [CommMonoid L₂] [CompleteLattice L₂] [IsIntegral L₂] {S₁ : Set L₁} {S₂ : Set L₂}
    (hS₂ : IsMulClosed S₂) {p₁ : L₁} :
    IsSPrime S₁ p₁ ↔ IsSPrime (S₁ ×ˢ S₂) (p₁, (1 : L₂)) := by
  rw [isSPrime_iff, isSPrime_iff]
  refine ⟨fun ⟨hp₁, hdisj₁, s₁, hs₁, hmul₁⟩ ↦ ?_, fun ⟨hp, hdisj, s, hs, hmul⟩ ↦ ?_⟩
  · refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hp₁.ne (congrArg Prod.fst htop),
      fun t ht hle ↦ hdisj₁ t.1 ht.1 hle.1,
      (s₁, 1), ⟨hs₁, hS₂.one_mem⟩, fun a b hab ↦ ?_⟩
    rcases hmul₁ a.1 b.1 hab.1 with hsa | hsb
    · exact Or.inl ⟨hsa, by rw [one_eq_top]; exact le_top⟩
    · exact Or.inr ⟨hsb, by rw [one_eq_top]; exact le_top⟩
  · refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hp.ne (Prod.ext htop one_eq_top),
      fun t₁ ht₁ hle ↦ hdisj (t₁, 1) ⟨ht₁, hS₂.one_mem⟩ ⟨hle, le_rfl⟩,
      s.1, hs.1, fun a b hab ↦ ?_⟩
    have hab' : ((a, (1 : L₂)) : L₁ × L₂) * (b, 1) ≤ (p₁, 1) :=
      ⟨hab, (mul_one (1 : L₂)).le⟩
    rcases hmul (a, 1) (b, 1) hab' with hsa | hsb
    · exact Or.inl hsa.1
    · exact Or.inr hsb.1

/-- For commutative monoid complete lattices `L₁` and `L₂` with `L₁` integral (`1 = ⊤`) and `S₁`
multiplicatively closed in `L₁`, an element `p₂ : L₂` is `S₂`-prime if and only if `(1, p₂)` is
`(S₁ ×ˢ S₂)`-prime in `L₁ × L₂`. -/
theorem isSPrime_top_prod_iff {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁] [IsIntegral L₁]
    [CommMonoid L₂] [CompleteLattice L₂] {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁)
    {p₂ : L₂} :
    IsSPrime S₂ p₂ ↔ IsSPrime (S₁ ×ˢ S₂) ((1 : L₁), p₂) :=
  (isSPrime_prod_top_iff hS₁).trans isSPrime_swap_iff

end SPrimeProd

/-! ### Concrete Separation and Non-Vacuity Witnesses in `Ideal ℤ` -/

section ConcreteWitnesses

private lemma not_two_dvd_three_pow (n : ℕ) : ¬ ((2 : ℤ) ∣ 3 ^ n) := by
  have hmod : (3 : ℤ) ^ n % 2 = 1 := by
    induction n with | zero => rfl | succ k ih => rw [pow_succ]; omega
  rintro ⟨k, hk⟩
  have h := congrArg (· % 2) hk
  rw [hmod] at h
  omega

private lemma isPrime_span_two_int : IsPrime (Ideal.span {(2 : ℤ)}) := by
  rw [isPrime_ideal_iff, Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  · by_cases hx : (2 : ℤ) ∣ x
    · exact Or.inl (Ideal.mem_span_singleton.mpr hx)
    · have hcop : IsCoprime (2 : ℤ) x := ⟨-(x / 2), 1, by omega⟩
      exact Or.inr (Ideal.mem_span_singleton.mpr
        (hcop.dvd_of_dvd_mul_left (Ideal.mem_span_singleton.mp hxy)))

/-- In `Ideal ℤ`, the principal ideals generated by powers of `3` form a multiplicatively closed
subset. -/
theorem isMulClosed_powers_three_int :
    IsMulClosed (RingIdeal.principalSet (Submonoid.powers (3 : ℤ) : Set ℤ)) :=
  RingIdeal.isMulClosed_principalSet (Submonoid.powers (3 : ℤ)) fun ⟨n, hn⟩ ↦
    pow_ne_zero n (by decide) hn

/-- In `Ideal ℤ` with `S = {(3 ^ n) | n ∈ ℕ}`, the principal ideal `(6)` is `S`-prime. -/
theorem isSPrime_span_six_int_powers_three :
    IsSPrime (RingIdeal.principalSet (Submonoid.powers (3 : ℤ) : Set ℤ))
      (Ideal.span {(6 : ℤ)}) := by
  have hdisj : ∀ t ∈ RingIdeal.principalSet (Submonoid.powers (3 : ℤ) : Set ℤ),
      ¬ t ≤ Ideal.span {(2 : ℤ)} := by
    intro t ht hle
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := RingIdeal.mem_principalSet_iff.mp ht
    exact not_two_dvd_three_pow n (Ideal.mem_span_singleton.mp
      ((Ideal.span_singleton_le_iff_mem _).mp hle))
  have hp2 : IsSPrime (RingIdeal.principalSet (Submonoid.powers (3 : ℤ) : Set ℤ))
      (Ideal.span {(2 : ℤ)}) :=
    isSPrime_of_isPrime isMulClosed_powers_three_int.one_mem isPrime_span_two_int hdisj
  have h3 : Ideal.span {(3 : ℤ)} ∈
      RingIdeal.principalSet (Submonoid.powers (3 : ℤ) : Set ℤ) :=
    RingIdeal.span_singleton_mem_principalSet (S := (Submonoid.powers (3 : ℤ) : Set ℤ))
      ⟨1, pow_one 3⟩
  have heq : Ideal.span {(2 : ℤ)} * Ideal.span {(3 : ℤ)} = Ideal.span {(6 : ℤ)} := by
    rw [Ideal.span_singleton_mul_span_singleton]
    rfl
  exact heq ▸ hp2.mul_of_mem isMulClosed_powers_three_int h3

/-- In `Ideal ℤ`, the principal ideal `(6)` is not prime (`2 * 3 ∈ (6)` with `2, 3 ∉ (6)`). -/
theorem not_isPrime_span_six_int : ¬ IsPrime (Ideal.span {(6 : ℤ)}) := by
  rw [isPrime_ideal_iff]
  intro hp
  rcases hp.mem_or_mem (Ideal.mem_span_singleton.mpr ⟨1, by decide⟩ : (2 : ℤ) * 3 ∈ _) with
      h | h
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h
    omega
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h
    omega

end ConcreteWitnesses

end Papers.arxiv_2606_11932
