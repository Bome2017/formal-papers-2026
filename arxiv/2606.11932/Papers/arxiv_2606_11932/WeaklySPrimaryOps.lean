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

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_11932.Defs
public import Papers.arxiv_2606_11932.MulClosed
public import Papers.arxiv_2606_11932.WeaklySPrimaryCore
public import Papers.arxiv_2606_11932.WeaklySPrimeOps

/-!
# Weakly $S$-Primary Elements: Subset Change, Saturation, Quotients, and Direct Products

Formalizes the second half of Section 5 (lines 868–987) of `arXiv:2606.11932v1` (*On $S$-prime
and $S$-primary elements in multiplicative lattices* by Sachin Sarode, Chetan Patil, and Vinayak
Joshi) in `namespace Papers.arxiv_2606_11932` under standard Lean axioms:

1. **Subset descent, monotonicity, and `ZMod 12` benchmark**:
   `IsWeaklySPrimary.of_subset_exists_mul_mem`, `IsWeaklySPrimary.mono_of_forall_not_le`,
   `not_mono_isWeaklySPrimary_without_disjoint`, `isWeaklySPrimary_span_six_zmod12`,
   `not_isWeaklyPrimary_span_six_zmod12`, `not_isWeaklySPrimary_singleton_one_span_six_zmod12`.
2. **Saturation and radical `S`-primeness**:
   `isWeaklySPrimary_iff_saturation`, `IsWeaklySPrimary.isSPrime_radical_of_isSPrimary_bot`.
3. **Multiplication, binary/finite meets, and quotient lattices**:
   `IsWeaklySPrimary.mul_of_exists_le`, `IsWeaklySPrimary.inf_of_exists_le`,
   `isWeaklySPrimary_finset_inf_of_radical_eq`, `isWeaklySPrimary_finset_inf_of_not_isSPrimary`,
   `IsWeaklySPrimary.quotient`, `isSPrimary_of_quotient_isWeaklySPrimary`,
   `isWeaklySPrimary_of_quotient_isWeaklySPrimary`.
4. **Binary and finite direct products**:
   `isWeaklySPrimary_span_nine_int`, `isWeaklySPrimary_span_four_int`,
   `not_isWeaklySPrimary_prod_nine_four_int`, `isWeaklySPrimary_prod_iff`,
   `isWeaklySPrimary_prod_iff_isSPrimary`, `isWeaklySPrimary_prod_tfae`,
   `isWeaklySPrimary_pi_iff`, `isWeaklySPrimary_pi_bot_and_not_exists_le`,
   `not_isWeaklySPrimary_pi_iff_of_card_one_ne_bot`.

## Source correspondence

Corresponds to `On_S-prime_and_S-primary_elements_10June_2026.tex` (`arXiv:2606.11932v1`),
Section 5 (lines 868–987):
- Proposition (lines 868–873): `IsWeaklySPrimary.of_subset_exists_mul_mem`.
- Proposition `\label{imply}` (lines 877–879) and Remark (lines 885–887):
  `IsWeaklySPrimary.mono_of_forall_not_le`, `not_mono_isWeaklySPrimary_without_disjoint`,
  `isWeaklySPrimary_span_six_zmod12`, `not_isWeaklyPrimary_span_six_zmod12`,
  `not_isWeaklySPrimary_singleton_one_span_six_zmod12`.
- Propositions (lines 892–907): `isWeaklySPrimary_iff_saturation`,
  `IsWeaklySPrimary.isSPrime_radical_of_isSPrimary_bot`.
- Propositions (lines 912–952): `IsWeaklySPrimary.mul_of_exists_le`,
  `IsWeaklySPrimary.inf_of_exists_le`, `isWeaklySPrimary_finset_inf_of_radical_eq`,
  `isWeaklySPrimary_finset_inf_of_not_isSPrimary`, `IsWeaklySPrimary.quotient`,
  `isSPrimary_of_quotient_isWeaklySPrimary`, `isWeaklySPrimary_of_quotient_isWeaklySPrimary`.
- Remark (lines 958–960), Theorem (lines 962–976), and Corollary (lines 979–987):
  `isWeaklySPrimary_span_nine_int`, `isWeaklySPrimary_span_four_int`,
  `not_isWeaklySPrimary_prod_nine_four_int`, `isWeaklySPrimary_prod_iff`,
  `isWeaklySPrimary_prod_iff_isSPrimary`, `isWeaklySPrimary_prod_tfae`,
  `isWeaklySPrimary_pi_iff`, `isWeaklySPrimary_pi_bot_and_not_exists_le`,
  `not_isWeaklySPrimary_pi_iff_of_card_one_ne_bot`.

## Formalization Notes

- **Proposition `\label{imply}` (lines 877–879)**: asserts monotonicity for any `S ⊆ S'` without
  requiring `∀ t ∈ S', ¬ t ≤ q`; refuted on `Ideal ℤ` by
  `not_mono_isWeaklySPrimary_without_disjoint` and sharply repaired by
  `IsWeaklySPrimary.mono_of_forall_not_le`.
- **Quotient proposition proof typos (lines 945–951)**: line 949 omits "weakly" before
  "$\bar{S}$-primary element of $L/i$" and writes $cd \leq i$ in place of $cd \vee i = i$.
- **Corollary 5.22 (lines 979–987)**: omits both `2 ≤ Fintype.card ι` and `q ≠ ⊥`, refuted by
  `isWeaklySPrimary_pi_bot_and_not_exists_le` (`ι = Fin 2`, `q = ⊥`) and
  `not_isWeaklySPrimary_pi_iff_of_card_one_ne_bot` (`ι = Fin 1`, `q _ = sBranchIdeal ≠ ⊥`), and
  sharply repaired by `isWeaklySPrimary_pi_iff`.
-/

public section

namespace Papers.arxiv_2606_11932

open MultiplicativeLattice
open scoped MultiplicativeLattice

/-! ### Subset Descent, Monotonicity, and `ZMod 12` Benchmark -/

/-- If `S ⊆ S'` in a `V`-lattice `L` and every `s ∈ S'` admits `t ∈ S'` with `s * t ∈ S`, then any
weakly `S'`-primary element is weakly `S`-primary. -/
theorem IsWeaklySPrimary.of_subset_exists_mul_mem {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsVLattice L] {S S' : Set L} {q : L} (hq : IsWeaklySPrimary S' q) (hsub : S ⊆ S')
    (hmul_mem : ∀ s ∈ S', ∃ t ∈ S', s * t ∈ S) : IsWeaklySPrimary S q := by
  rw [isWeaklySPrimary_iff] at hq ⊢
  obtain ⟨hq_prop, hdisj, s, hs, hmul⟩ := hq
  obtain ⟨t, _, hst⟩ := hmul_mem s hs
  have hle (x : L) : (s * t) * x ≤ s * x := by
    rw [mul_comm s t, mul_assoc]
    exact vMul_le_right t (s * x)
  exact ⟨hq_prop, fun u hu ↦ hdisj u (hsub hu), s * t, hst, fun c d hne hcd ↦
    (hmul c d hne hcd).imp (hle c).trans (hle d).trans⟩

/-- If `q` is weakly `S`-primary, `S ⊆ S'`, and `∀ t ∈ S', ¬ t ≤ q`, then `q` is weakly
`S'`-primary. -/
theorem IsWeaklySPrimary.mono_of_forall_not_le {L : Type*} [CommMonoid L] [CompleteLattice L]
    {S S' : Set L} {q : L} (hq : IsWeaklySPrimary S q) (hsub : S ⊆ S')
    (hdisj : ∀ t ∈ S', ¬ t ≤ q) : IsWeaklySPrimary S' q := by
  rw [isWeaklySPrimary_iff] at hq ⊢
  obtain ⟨hq_prop, _, s, hs, hmul⟩ := hq
  exact ⟨hq_prop, hdisj, s, hsub hs, hmul⟩

/-- Counterexample refuting monotonicity without disjointness from `S'`: in `Ideal ℤ` with
`S = {(1)}`, `S' = RingIdeal.principalSet (Submonoid.powers (4 : ℤ) : Set ℤ)`, and
`q = Ideal.span {(4 : ℤ)}`, `S` and `S'` are multiplicatively closed with `S ⊆ S'`, and `q` is
weakly `S`-primary yet not weakly `S'`-primary. -/
theorem not_mono_isWeaklySPrimary_without_disjoint :
    let S : Set (Ideal ℤ) := {(1 : Ideal ℤ)}
    let S' : Set (Ideal ℤ) := RingIdeal.principalSet (Submonoid.powers (4 : ℤ) : Set ℤ)
    let q : Ideal ℤ := Ideal.span {(4 : ℤ)}
    IsMulClosed S ∧ IsMulClosed S' ∧ S ⊆ S' ∧ IsWeaklySPrimary S q ∧ ¬ IsWeaklySPrimary S' q := by
  intro S S' q
  have : Nontrivial (Ideal ℤ) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
  have hzero : (0 : ℤ) ∉ (Submonoid.powers (4 : ℤ) : Set ℤ) := by
    rintro ⟨n, hn⟩
    simp at hn
  have hsub : S ⊆ S' := by
    rintro _ rfl
    exact RingIdeal.mem_principalSet_iff.mpr ⟨1, Submonoid.one_mem _, by simp⟩
  refine ⟨isMulClosed_singleton_one', RingIdeal.isMulClosed_principalSet _ hzero, hsub,
    isWeaklySPrimary_singleton_one_iff.mpr isPrimary_span_four_int.isWeaklyPrimary,
    fun h ↦ h.not_le (RingIdeal.span_singleton_mem_principalSet (Submonoid.mem_powers 4)) le_rfl⟩

private lemma two_mul_eq_zero_of_mem_span_six_zmod12 {x : ZMod 12}
    (hx : x ∈ Ideal.span {(6 : ZMod 12)}) : (2 : ZMod 12) * x = 0 := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have h12 : (12 : ZMod 12) = 0 := by decide
  calc (2 : ZMod 12) * (6 * k) = (12 : ZMod 12) * k := by ring
    _ = 0 := by rw [h12, zero_mul]

/-- In `Ideal (ZMod 12)` with `S' = {(1), (2), (4)}`, the principal ideal `(6)` is weakly
`S'`-primary. -/
theorem isWeaklySPrimary_span_six_zmod12 :
    IsWeaklySPrimary
      ({Ideal.span {(1 : ZMod 12)}, Ideal.span {2}, Ideal.span {4}} : Set (Ideal (ZMod 12)))
      (Ideal.span {(6 : ZMod 12)}) :=
  isWeaklySPrime_span_six_zmod12.isWeaklySPrimary

/-- In `Ideal (ZMod 12)`, `(6)` is not weakly primary (`(2) * (3) = (6) ≠ ⊥`). -/
theorem not_isWeaklyPrimary_span_six_zmod12 : ¬ IsWeaklyPrimary (Ideal.span {(6 : ZMod 12)}) := by
  rw [isWeaklyPrimary_iff]
  rintro ⟨_, hmul⟩
  let q : Ideal (ZMod 12) := Ideal.span {(6 : ZMod 12)}
  have hprod : Ideal.span {(2 : ZMod 12)} * Ideal.span {(3 : ZMod 12)} = q := by
    rw [Ideal.span_singleton_mul_span_singleton]
    rfl
  have hne : Ideal.span {(2 : ZMod 12)} * Ideal.span {(3 : ZMod 12)} ≠ ⊥ :=
    hprod.symm ▸ fun hbot ↦ absurd (Ideal.span_singleton_eq_bot.mp hbot) (by decide)
  rcases hmul _ _ hne hprod.le with h2 | h3
  · exact absurd (two_mul_eq_zero_of_mem_span_six_zmod12
      ((Ideal.span_singleton_le_iff_mem q).mp h2)) (by decide)
  · rw [radical_ideal_eq, Ideal.span_singleton_le_iff_mem] at h3
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h3
    have h2 := two_mul_eq_zero_of_mem_span_six_zmod12 hn
    have hpow : ∀ m : ℕ, (2 : ZMod 12) * (3 : ZMod 12) ^ (m + 1) = 6 := fun m ↦ by
      induction m with
      | zero => decide
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih]
        decide
    cases n with
    | zero => exact absurd h2 (by decide)
    | succ m =>
      rw [hpow m] at h2
      exact absurd h2 (by decide)

/-- In `Ideal (ZMod 12)`, `(6)` is not weakly `{(1)}`-primary. -/
theorem not_isWeaklySPrimary_singleton_one_span_six_zmod12 :
    ¬ IsWeaklySPrimary ({(1 : Ideal (ZMod 12))} : Set (Ideal (ZMod 12)))
      (Ideal.span {(6 : ZMod 12)}) := by
  rw [isWeaklySPrimary_singleton_one_iff]
  exact not_isWeaklyPrimary_span_six_zmod12

/-! ### Saturation and Radical `S`-Primeness -/

/-- In a `V`-lattice, for any multiplicatively closed subset `S`, an element `q` is weakly
`S`-primary if and only if `q` is weakly `(saturation S)`-primary. -/
theorem isWeaklySPrimary_iff_saturation {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsVLattice L] {S : Set L} (hS : IsMulClosed S) {q : L} :
    IsWeaklySPrimary S q ↔ IsWeaklySPrimary (saturation S) q := by
  refine ⟨fun hq ↦ hq.mono_of_forall_not_le (subset_saturation hS)
    ((forall_not_le_saturation_iff hS).mpr fun _ ht ↦ hq.not_le ht), fun hq ↦ ?_⟩
  rw [isWeaklySPrimary_iff] at hq ⊢
  obtain ⟨hq_prop, hdisj_sat, s', hs', hmul⟩ := hq
  obtain ⟨_, y, _, hsy⟩ := mem_saturation_iff.mp hs'
  have hle (x : L) : (s' * y) * x ≤ s' * x := by
    rw [mul_comm s' y, mul_assoc]
    exact vMul_le_right y (s' * x)
  exact ⟨hq_prop, (forall_not_le_saturation_iff hS).mp hdisj_sat, s' * y, hsy,
    fun a b hne hab ↦ (hmul a b hne hab).imp (hle a).trans (hle b).trans⟩

private lemma isSPrimary_of_isWeaklySPrimary_of_isSPrimary_bot {L : Type*} [CommMonoid L]
    [CompleteLattice L] [IsVLattice L] {S : Set L} (hS : IsMulClosed S) {q : L}
    (hq : IsWeaklySPrimary S q) (hbot : IsSPrimary S (⊥ : L)) : IsSPrimary S q := by
  rw [isWeaklySPrimary_iff] at hq
  rw [isSPrimary_iff] at hbot ⊢
  obtain ⟨hq_prop, hdisj, s₁, hs₁, hmul₁⟩ := hq
  obtain ⟨_, _, s₂, hs₂, hmul₂⟩ := hbot
  have hle₁ (x : L) : (s₁ * s₂) * x ≤ s₂ * x := (mul_assoc s₁ s₂ x).trans_le (vMul_le_right _ _)
  have hle₂ (x : L) : (s₁ * s₂) * x ≤ s₁ * x := by
    rw [mul_comm s₁ s₂, mul_assoc]
    exact vMul_le_right _ _
  refine ⟨hq_prop, hdisj, s₁ * s₂, hS.mul_mem hs₁ hs₂, fun c d hcd ↦ ?_⟩
  by_cases hne : c * d = ⊥
  · exact (hmul₂ c d hne.le).imp (fun hc ↦ (hle₁ c).trans (hc.trans bot_le))
      fun hd ↦ (hle₁ d).trans (hd.trans (radical_mono bot_le))
  · exact (hmul₁ c d hne hcd).imp (hle₂ c).trans (hle₂ d).trans

private lemma isSPrime_radical_of_isSPrimary {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsQuantale L] [IsIntegral L] [IsCompactlyGeneratedMul L] {S : Set L} (hS : IsMulClosed S)
    {q : L} (hq : IsSPrimary S q) : IsSPrime S (radical q) := by
  rw [isSPrimary_iff_symm] at hq
  obtain ⟨_, hdisj, s, hs, hmul⟩ := hq
  have hdisj_rad : ∀ t ∈ S, ¬ t ≤ radical q := fun t ht ↦
    hS.not_le_radical_of_forall_not_le hdisj ht
  rw [isSPrime_iff, ← isProper_iff]
  refine ⟨hS.isProper_of_forall_not_le hdisj_rad, hdisj_rad, s, hs, fun a b hab ↦ ?_⟩
  rw [or_iff_not_imp_left]
  intro hsa
  have hs_comp : IsCompactElement s := hS.isCompactElement hs
  have hex_c : ∃ c : L, IsCompactElement c ∧ c ≤ a ∧ ¬ s * c ≤ radical q := by
    by_contra hall
    push Not at hall
    apply hsa
    rw [← sSup_compact_le_eq a, IsQuantale.mul_sSup_distrib]
    exact iSup₂_le fun c ⟨hc, hca⟩ ↦ hall c hc hca
  obtain ⟨c, hc, hca, hsc_not⟩ := hex_c
  rw [← sSup_compact_le_eq b, IsQuantale.mul_sSup_distrib]
  refine iSup₂_le fun d ⟨hd, hdb⟩ ↦ ?_
  have hcd : IsCompactElement (c * d) := IsCompactlyGeneratedMul.isCompactElement_mul hc hd
  obtain ⟨n, hn, hcdn⟩ := (compact_le_radical_iff hcd).mp ((mul_le_mul hca hdb).trans hab)
  rw [mul_pow] at hcdn
  rcases hmul (c ^ n) (d ^ n) hcdn with hcn | hdn
  · have hsc_comp := IsCompactlyGeneratedMul.isCompactElement_mul hs_comp hc
    have hsc_pow : (s * c) ^ n ≤ radical q :=
      (mul_pow s c n).le.trans ((mul_le_mul_right' (pow_le_self s hn) (c ^ n)).trans hcn)
    exact absurd (radical_idem q ▸
      (compact_le_radical_iff hsc_comp).mpr ⟨n, hn, hsc_pow⟩) hsc_not
  · have hsd_comp := IsCompactlyGeneratedMul.isCompactElement_mul hs_comp hd
    have hsd_pow : (s * d) ^ n ≤ q :=
      (mul_pow s d n).le.trans ((mul_le_mul_right' (pow_le_self s hn) (d ^ n)).trans hdn)
    exact (compact_le_radical_iff hsd_comp).mpr ⟨n, hn, hsd_pow⟩

/-- If `q` is weakly `S`-primary and `⊥` is `S`-primary, then `radical q` is `S`-prime. -/
theorem IsWeaklySPrimary.isSPrime_radical_of_isSPrimary_bot {L : Type*} [CommMonoid L]
    [CompleteLattice L] [IsQuantale L] [IsIntegral L] [IsCompactlyGeneratedMul L] {S : Set L}
    (hS : IsMulClosed S) {q : L} (hq : IsWeaklySPrimary S q) (hbot : IsSPrimary S (⊥ : L)) :
    IsSPrime S (radical q) :=
  isSPrime_radical_of_isSPrimary hS (isSPrimary_of_isWeaklySPrimary_of_isSPrimary_bot hS hq hbot)

/-! ### Products, Meets, Nonempty Finite Meets, and Quotient Lattices -/

section OperationsAndQuotients

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

section Operations

variable [IsCompactlyGeneratedMul L]

/-- If `q` is weakly `S`-primary and `t ≤ p` for some `t ∈ S`, then `p * q` is weakly
`S`-primary. -/
theorem IsWeaklySPrimary.mul_of_exists_le {S : Set L} (hS : IsMulClosed S) {q p : L}
    (hq : IsWeaklySPrimary S q) (hp : ∃ t ∈ S, t ≤ p) : IsWeaklySPrimary S (p * q) := by
  rw [isWeaklySPrimary_iff] at hq ⊢
  obtain ⟨hq_prop, hdisj, s, hs, hmul⟩ := hq
  obtain ⟨t, ht, htp⟩ := hp
  refine ⟨(mul_le_right p q).trans_lt hq_prop,
    fun u hu hle ↦ hdisj u hu (hle.trans (mul_le_right p q)),
    t * s, hS.mul_mem ht hs, fun c d hne hcd ↦ ?_⟩
  exact (hmul c d hne (hcd.trans (mul_le_right p q))).imp
    (fun hsc ↦ (mul_assoc t s c).le.trans (mul_le_mul htp hsc)) fun hsd ↦
      (mul_assoc t s d).le.trans ((mul_le_mul htp hsd).trans (mul_radical_le_radical_mul p q))

/-- If `q` is weakly `S`-primary and `t ≤ p` for some `t ∈ S`, then `p ⊓ q` is weakly
`S`-primary. -/
theorem IsWeaklySPrimary.inf_of_exists_le {S : Set L} (hS : IsMulClosed S) {q p : L}
    (hq : IsWeaklySPrimary S q) (hp : ∃ t ∈ S, t ≤ p) : IsWeaklySPrimary S (p ⊓ q) := by
  rw [isWeaklySPrimary_iff] at hq ⊢
  obtain ⟨hq_prop, hdisj, s, hs, hmul⟩ := hq
  obtain ⟨t, ht, htp⟩ := hp
  refine ⟨inf_le_right.trans_lt hq_prop, fun u hu hle ↦ hdisj u hu (hle.trans inf_le_right),
    t * s, hS.mul_mem ht hs, fun c d hne hcd ↦ ?_⟩
  rcases hmul c d hne (hcd.trans inf_le_right) with hsc | hsd
  · exact Or.inl ((mul_assoc t s c).le.trans ((mul_le_mul htp hsc).trans (mul_le_inf p q)))
  · rw [radical_inf]
    exact Or.inr ((mul_assoc t s d).le.trans (((mul_le_mul htp hsd).trans
      (mul_le_inf p (radical q))).trans (inf_le_inf_right (radical q) (le_radical p))))

/-- A nonempty `Finset.inf` of weakly `S`-primary elements having pairwise equal radicals is
weakly `S`-primary. -/
theorem isWeaklySPrimary_finset_inf_of_radical_eq {ι : Type*} {S : Set L} (hS : IsMulClosed S)
    {I : Finset ι} (hI : I.Nonempty) {q : ι → L} (hq : ∀ i ∈ I, IsWeaklySPrimary S (q i))
    (hrad : ∀ i ∈ I, ∀ j ∈ I, radical (q i) = radical (q j)) :
    IsWeaklySPrimary S (I.inf q) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  let sFn : ι → L := fun i ↦ if hi : i ∈ I then (hq i hi).exists_mul_le.choose else 1
  have hsFn_mem : ∀ i ∈ I, sFn i ∈ S := fun i hi ↦ by
    simpa [sFn, hi] using (hq i hi).exists_mul_le.choose_spec.1
  have hsFn_mul : ∀ i (hi : i ∈ I) (c d : L),
      c * d ≠ ⊥ → c * d ≤ q i → sFn i * c ≤ q i ∨ sFn i * d ≤ radical (q i) := fun i hi c d ↦ by
    simpa [sFn, hi] using (hq i hi).exists_mul_le.choose_spec.2 c d
  let s : L := ∏ i ∈ I, sFn i
  rw [isWeaklySPrimary_iff]
  refine ⟨(Finset.inf_le hi₀).trans_lt (isProper_iff.mp (hq i₀ hi₀).isProper),
    fun t ht hle ↦ (hq i₀ hi₀).not_le ht (hle.trans (Finset.inf_le hi₀)),
    s, hS.finset_prod_mem hsFn_mem, fun a b hne hab ↦ ?_⟩
  rw [or_iff_not_imp_left]
  intro hsa
  have hex_j : ∃ j ∈ I, ¬ s * a ≤ q j := by
    by_contra hall
    push Not at hall
    exact hsa (Finset.le_inf hall)
  obtain ⟨j, hj, hsaj⟩ := hex_j
  have h_not_sj : ¬ sFn j * a ≤ q j := fun hle ↦
    hsaj ((mul_le_mul_right' (finset_prod_le_of_mem hj) a).trans hle)
  have hsjb : sFn j * b ≤ radical (q j) :=
    (hsFn_mul j hj a b hne (hab.trans (Finset.inf_le hj))).resolve_left h_not_sj
  have hrad_eq : radical (q j) = radical (I.inf q) := by
    rw [radical_finset_inf]
    exact le_antisymm (Finset.le_inf fun i hi ↦ (hrad j hj i hi).le) (Finset.inf_le hj)
  exact (mul_le_mul_right' (finset_prod_le_of_mem hj) b).trans (hrad_eq ▸ hsjb)

/-- A nonempty `Finset.inf` of weakly `S`-primary elements none of which is `S`-primary is weakly
`S`-primary. -/
theorem isWeaklySPrimary_finset_inf_of_not_isSPrimary {ι : Type*} {S : Set L} (hS : IsMulClosed S)
    {I : Finset ι} (hI : I.Nonempty) {q : ι → L} (hq : ∀ i ∈ I, IsWeaklySPrimary S (q i))
    (hnot : ∀ i ∈ I, ¬ IsSPrimary S (q i)) :
    IsWeaklySPrimary S (I.inf q) :=
  isWeaklySPrimary_finset_inf_of_radical_eq hS hI hq fun i hi j hj ↦
    ((hq i hi).radical_eq_radical_bot_of_not_isSPrimary (hnot i hi)).trans
      ((hq j hj).radical_eq_radical_bot_of_not_isSPrimary (hnot j hj)).symm

end Operations

/-- If `q` is weakly `S`-primary in `L` and `i ≤ q` is compact, then `⟨q, hiq⟩` is weakly
`quotientImageSet i S`-primary in `Quotient i`. -/
theorem IsWeaklySPrimary.quotient {S : Set L} {i q : L} (hq : IsWeaklySPrimary S q)
    (hi : IsCompactElement i) (hiq : i ≤ q) :
    IsWeaklySPrimary (quotientImageSet i S) (⟨q, hiq⟩ : Quotient i) := by
  rw [isWeaklySPrimary_iff] at hq ⊢
  obtain ⟨hq_prop, hdisj, s, hs, hmul⟩ := hq
  refine ⟨isProper_iff.mp (isProper_quotient_iff.mpr (isProper_iff.mpr hq_prop)),
    (forall_not_le_quotientImageSet_iff hiq).mpr hdisj,
    ⟨s ⊔ i, le_sup_right⟩, mk_sup_mem_quotientImageSet hs, fun c d hne hcd ↦ ?_⟩
  have hcd_val_ne : c.val * d.val ≠ ⊥ := fun hbot ↦ hne (Quotient.ext <| by
    rw [Quotient.val_mul, hbot, bot_sup_eq, Quotient.val_bot])
  rcases hmul c.val d.val hcd_val_ne (le_sup_left.trans hcd) with hsc | hsd
  · refine Or.inl ?_
    change (s ⊔ i) * c.val ⊔ i ≤ q
    rw [Quantale.sup_mul_distrib]
    exact sup_le (sup_le hsc ((mul_le_left i c.val).trans hiq)) hiq
  · refine Or.inr ?_
    change (s ⊔ i) * d.val ⊔ i ≤ (radical (⟨q, hiq⟩ : Quotient i)).val
    rw [Quotient.val_radical hi, Quantale.sup_mul_distrib]
    have hi_rad : i ≤ radical q :=
      (compact_le_radical_iff hi).mpr ⟨1, Nat.one_pos, by simpa using hiq⟩
    exact sup_le (sup_le hsd ((mul_le_left i d.val).trans hi_rad)) hi_rad

private lemma quotient_not_le_mul_case {i q s s' c d : L} (hi : IsCompactElement i) (hiq : i ≤ q)
    (hmul_q : ∀ cQ dQ : Quotient i, cQ * dQ ≠ ⊥ → cQ * dQ ≤ ⟨q, hiq⟩ →
      ⟨s ⊔ i, le_sup_right⟩ * cQ ≤ ⟨q, hiq⟩ ∨ ⟨s ⊔ i, le_sup_right⟩ * dQ ≤ radical ⟨q, hiq⟩)
    (hcd : c * d ≤ q) (hcd_not_i : ¬ c * d ≤ i) :
    (s * s') * c ≤ q ∨ (s * s') * d ≤ radical q := by
  let cQ : Quotient i := ⟨c ⊔ i, le_sup_right⟩
  let dQ : Quotient i := ⟨d ⊔ i, le_sup_right⟩
  have hneQ : cQ * dQ ≠ ⊥ := fun hbot ↦
    hcd_not_i (by simpa [cQ, dQ, quotient_mk_sup_mul_mk_sup] using congrArg Quotient.val hbot)
  have hleQ : cQ * dQ ≤ ⟨q, hiq⟩ := by
    rw [quotient_mk_sup_mul_mk_sup]
    exact sup_le hcd hiq
  have hmul_ss' (x : L) : (s * s') * x ≤ s * x := by
    rw [mul_comm s s', mul_assoc]
    exact mul_le_right s' (s * x)
  rcases hmul_q cQ dQ hneQ hleQ with hcQ | hdQ
  · rw [quotient_mk_sup_mul_mk_sup] at hcQ
    exact Or.inl ((hmul_ss' c).trans (le_sup_left.trans hcQ))
  · rw [quotient_mk_sup_mul_mk_sup] at hdQ
    have hval : (⟨s * d ⊔ i, le_sup_right⟩ : Quotient i).val ≤
        (radical (⟨q, hiq⟩ : Quotient i)).val := hdQ
    rw [Quotient.val_radical hi] at hval
    exact Or.inr ((hmul_ss' d).trans (le_sup_left.trans hval))

/-- If `⟨q, hiq⟩` is weakly `quotientImageSet i S`-primary in `Quotient i` for a compact
`S`-primary element `i ≤ q`, then `q` is `S`-primary in `L`. -/
theorem isSPrimary_of_quotient_isWeaklySPrimary {S : Set L} (hS : IsMulClosed S) {i q : L}
    (hi : IsCompactElement i) (hiq : i ≤ q)
    (hq : IsWeaklySPrimary (quotientImageSet i S) (⟨q, hiq⟩ : Quotient i))
    (hi_prim : IsSPrimary S i) : IsSPrimary S q := by
  rw [isWeaklySPrimary_iff] at hq
  rw [isSPrimary_iff] at hi_prim ⊢
  obtain ⟨hq_prop, hdisj_q, _, hsbar, hmul_q⟩ := hq
  obtain ⟨s, hs, rfl⟩ := mem_quotientImageSet_iff.mp hsbar
  obtain ⟨_, _, s', hs', hmul_i⟩ := hi_prim
  refine ⟨isProper_iff.mp (isProper_quotient_iff.mp (isProper_iff.mpr hq_prop)),
    (forall_not_le_quotientImageSet_iff hiq).mp hdisj_q, s * s', hS.mul_mem hs hs',
    fun c d hcd ↦ ?_⟩
  by_cases hcd_i : c * d ≤ i
  · exact (hmul_i c d hcd_i).imp
      (fun hc ↦ (mul_assoc s s' c).le.trans ((mul_le_right s _).trans (hc.trans hiq)))
      fun hd ↦ (mul_assoc s s' d).le.trans
        ((mul_le_right s _).trans (hd.trans (radical_mono hiq)))
  · exact quotient_not_le_mul_case hi hiq hmul_q hcd hcd_i

/-- If `⟨q, hiq⟩` is weakly `quotientImageSet i S`-primary in `Quotient i` for a compact weakly
`S`-primary element `i ≤ q`, then `q` is weakly `S`-primary in `L`. -/
theorem isWeaklySPrimary_of_quotient_isWeaklySPrimary {S : Set L} (hS : IsMulClosed S) {i q : L}
    (hi : IsCompactElement i) (hiq : i ≤ q)
    (hq : IsWeaklySPrimary (quotientImageSet i S) (⟨q, hiq⟩ : Quotient i))
    (hi_wprim : IsWeaklySPrimary S i) : IsWeaklySPrimary S q := by
  rw [isWeaklySPrimary_iff] at hq hi_wprim ⊢
  obtain ⟨hq_prop, hdisj_q, _, hsbar, hmul_q⟩ := hq
  obtain ⟨s, hs, rfl⟩ := mem_quotientImageSet_iff.mp hsbar
  obtain ⟨_, _, s', hs', hmul_i⟩ := hi_wprim
  refine ⟨isProper_iff.mp (isProper_quotient_iff.mp (isProper_iff.mpr hq_prop)),
    (forall_not_le_quotientImageSet_iff hiq).mp hdisj_q, s * s', hS.mul_mem hs hs',
    fun c d hne hcd ↦ ?_⟩
  by_cases hcd_i : c * d ≤ i
  · exact (hmul_i c d hne hcd_i).imp
      (fun hc ↦ (mul_assoc s s' c).le.trans ((mul_le_right s _).trans (hc.trans hiq)))
      fun hd ↦ (mul_assoc s s' d).le.trans
        ((mul_le_right s _).trans (hd.trans (radical_mono hiq)))
  · exact quotient_not_le_mul_case hi hiq hmul_q hcd hcd_i

end OperationsAndQuotients

/-! ### Binary and Finite Indexed Direct Products -/

/-- In `Ideal ℤ` with `S₁ = {(1)}`, the principal ideal `9ℤ` is weakly `S₁`-primary. -/
theorem isWeaklySPrimary_span_nine_int :
    IsWeaklySPrimary ({(1 : Ideal ℤ)} : Set (Ideal ℤ)) (Ideal.span {(9 : ℤ)}) := by
  rw [isWeaklySPrimary_singleton_one_iff]
  refine IsPrimary.isWeaklyPrimary (isPrimary_ideal_iff.mpr (Ideal.isPrimary_iff.mpr
    ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩))
  · have h1 : (1 : ℤ) ∈ Ideal.span {(9 : ℤ)} := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
    omega
  · by_cases hy : (3 : ℤ) ∣ y
    · obtain ⟨k, rfl⟩ := hy
      exact Or.inr (Ideal.mem_radical_iff.mpr ⟨2, Ideal.mem_span_singleton.mpr ⟨k ^ 2, by ring⟩⟩)
    · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hxy
      have hcop0 : IsCoprime (3 : ℤ) y := by
        rcases (show y % 3 = 1 ∨ y % 3 = 2 by omega) with hmod | hmod
        · exact ⟨-(y / 3), 1, by omega⟩
        · exact ⟨-(2 * (y / 3) + 1), 2, by omega⟩
      have hcop : IsCoprime (9 : ℤ) y := by simpa using hcop0.mul_left hcop0
      exact Or.inl (Ideal.mem_span_singleton.mpr (hcop.dvd_of_dvd_mul_right ⟨m, hm⟩))

/-- In `Ideal ℤ` with `S₂ = {(1)}`, the principal ideal `4ℤ` is weakly `S₂`-primary. -/
theorem isWeaklySPrimary_span_four_int :
    IsWeaklySPrimary ({(1 : Ideal ℤ)} : Set (Ideal ℤ)) (Ideal.span {(4 : ℤ)}) :=
  isWeaklySPrimary_singleton_one_iff.mpr isPrimary_span_four_int.isWeaklyPrimary

/-- In `Ideal ℤ × Ideal ℤ` with `S = {(1)} ×ˢ {(1)}`, `(9ℤ, 4ℤ)` is not weakly `S`-primary despite
both coordinates being weakly `{(1)}`-primary. -/
theorem not_isWeaklySPrimary_prod_nine_four_int :
    ¬ IsWeaklySPrimary (({(1 : Ideal ℤ)} : Set (Ideal ℤ)) ×ˢ {(1 : Ideal ℤ)})
        (Ideal.span {(9 : ℤ)}, Ideal.span {(4 : ℤ)}) := by
  rw [isWeaklySPrimary_iff]
  rintro ⟨_, _, ⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, hmul⟩
  change s₁ ∈ {(1 : Ideal ℤ)} at hs₁
  change s₂ ∈ {(1 : Ideal ℤ)} at hs₂
  rw [Set.mem_singleton_iff.mp hs₁, Set.mem_singleton_iff.mp hs₂] at hmul
  let c : Ideal ℤ × Ideal ℤ := (Ideal.span {(9 : ℤ)}, 1)
  let d : Ideal ℤ × Ideal ℤ := (1, Ideal.span {(4 : ℤ)})
  have hprod : c * d = (Ideal.span {(9 : ℤ)}, Ideal.span {(4 : ℤ)}) :=
    Prod.ext (mul_one _) (one_mul _)
  have hne : c * d ≠ ⊥ := hprod.symm ▸
    fun hbot ↦ absurd (Ideal.span_singleton_eq_bot.mp (congrArg Prod.fst hbot)) (by norm_num)
  rcases hmul c d hne hprod.le with hc | hd
  · have h4 : (1 : Ideal ℤ) ≤ Ideal.span {(4 : ℤ)} := by simpa [c] using hc.2
    rw [Ideal.one_eq_top] at h4
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (h4 (Submodule.mem_top : (1 : ℤ) ∈ ⊤))
    omega
  · rw [radical_prod, radical_ideal_eq] at hd
    have h9 : (1 : Ideal ℤ) ≤ (Ideal.span {(9 : ℤ)}).radical := by simpa [d] using hd.1
    rw [Ideal.one_eq_top] at h9
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (h9 (Submodule.mem_top : (1 : ℤ) ∈ ⊤))
    rw [one_pow] at hn
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hn
    omega

section BinaryProduct

variable {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁] [IsQuantale L₁] [IsIntegral L₁]
  [IsCompactlyGeneratedMul L₁] [CommMonoid L₂] [CompleteLattice L₂] [IsQuantale L₂]
  [IsIntegral L₂] [IsCompactlyGeneratedMul L₂]

private lemma isSPrimary_prod_of_or {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁)
    (hS₂ : IsMulClosed S₂) {q₁ : L₁} {q₂ : L₂}
    (h : (IsSPrimary S₁ q₁ ∧ ∃ t₂ ∈ S₂, t₂ ≤ q₂) ∨ (IsSPrimary S₂ q₂ ∧ ∃ t₁ ∈ S₁, t₁ ≤ q₁)) :
    IsSPrimary (S₁ ×ˢ S₂) (q₁, q₂) := by
  rw [isSPrimary_iff, ← isProper_iff]
  rcases h with ⟨hq₁_prim, t₂, ht₂, ht₂q⟩ | ⟨hq₂_prim, t₁, ht₁, ht₁q⟩
  · rw [isSPrimary_iff] at hq₁_prim
    obtain ⟨_, hdisj₁, t₁, ht₁, hmul₁⟩ := hq₁_prim
    have hdisj : ∀ u ∈ S₁ ×ˢ S₂, ¬ u ≤ (q₁, q₂) := fun u hu hle ↦ hdisj₁ u.1 hu.1 hle.1
    refine ⟨(hS₁.prod hS₂).isProper_of_forall_not_le hdisj, hdisj, (t₁, t₂), ⟨ht₁, ht₂⟩,
      fun c d hcd ↦ ?_⟩
    rcases hmul₁ c.1 d.1 hcd.1 with hc₁ | hd₁
    · exact Or.inl ⟨hc₁, (mul_le_left t₂ c.2).trans ht₂q⟩
    · rw [radical_prod]
      exact Or.inr ⟨hd₁, ((mul_le_left t₂ d.2).trans ht₂q).trans (le_radical q₂)⟩
  · rw [isSPrimary_iff] at hq₂_prim
    obtain ⟨_, hdisj₂, t₂, ht₂, hmul₂⟩ := hq₂_prim
    have hdisj : ∀ u ∈ S₁ ×ˢ S₂, ¬ u ≤ (q₁, q₂) := fun u hu hle ↦ hdisj₂ u.2 hu.2 hle.2
    refine ⟨(hS₁.prod hS₂).isProper_of_forall_not_le hdisj, hdisj, (t₁, t₂), ⟨ht₁, ht₂⟩,
      fun c d hcd ↦ ?_⟩
    rcases hmul₂ c.2 d.2 hcd.2 with hc₂ | hd₂
    · exact Or.inl ⟨(mul_le_left t₁ c.1).trans ht₁q, hc₂⟩
    · rw [radical_prod]
      exact Or.inr ⟨((mul_le_left t₁ d.1).trans ht₁q).trans (le_radical q₁), hd₂⟩

/-- For nonzero elements `q₁` and `q₂` of compactly generated multiplicative lattices `L₁` and
`L₂` with multiplicatively closed subsets `S₁` and `S₂`, `(q₁, q₂)` is weakly
`(S₁ ×ˢ S₂)`-primary iff either `q₁` is `S₁`-primary and `∃ t₂ ∈ S₂, t₂ ≤ q₂`, or `q₂` is
`S₂`-primary and `∃ t₁ ∈ S₁, t₁ ≤ q₁`. -/
theorem isWeaklySPrimary_prod_iff {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁)
    (hS₂ : IsMulClosed S₂) {q₁ : L₁} {q₂ : L₂} (hq₁ : q₁ ≠ ⊥) (hq₂ : q₂ ≠ ⊥) :
    IsWeaklySPrimary (S₁ ×ˢ S₂) (q₁, q₂) ↔
      (IsSPrimary S₁ q₁ ∧ ∃ t₂ ∈ S₂, t₂ ≤ q₂) ∨ (IsSPrimary S₂ q₂ ∧ ∃ t₁ ∈ S₁, t₁ ≤ q₁) := by
  refine ⟨fun hq ↦ ?_, fun h ↦ (isSPrimary_prod_of_or hS₁ hS₂ h).isWeaklySPrimary⟩
  rw [isWeaklySPrimary_iff] at hq
  obtain ⟨_, hdisj, ⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, hmul⟩ := hq
  have hex_le : (∃ t₁ ∈ S₁, t₁ ≤ q₁) ∨ (∃ t₂ ∈ S₂, t₂ ≤ q₂) := by
    have hprod : ((q₁, (1 : L₂)) : L₁ × L₂) * (1, q₂) = (q₁, q₂) :=
      Prod.ext (mul_one q₁) (one_mul q₂)
    have hne : ((q₁, (1 : L₂)) : L₁ × L₂) * (1, q₂) ≠ ⊥ :=
      hprod.symm ▸ fun hbot ↦ hq₁ (congrArg Prod.fst hbot)
    rcases hmul (q₁, 1) (1, q₂) hne hprod.le with hc | hd
    · exact Or.inr ⟨s₂, hs₂, by simpa using hc.2⟩
    · rw [radical_prod] at hd
      obtain ⟨n, _, hpow⟩ := (compact_le_radical_iff (hS₁.isCompactElement hs₁)).mp
        (by simpa using hd.1)
      exact Or.inl ⟨s₁ ^ n, hS₁.pow_mem hs₁ n, hpow⟩
  rcases hex_le with ⟨t₁, ht₁, ht₁q⟩ | ⟨t₂, ht₂, ht₂q⟩
  · refine Or.inr ⟨?_, t₁, ht₁, ht₁q⟩
    have hdisj₂ : ∀ u₂ ∈ S₂, ¬ u₂ ≤ q₂ := fun u₂ hu₂ hle ↦
      hdisj (t₁, u₂) ⟨ht₁, hu₂⟩ ⟨ht₁q, hle⟩
    rw [isSPrimary_iff, ← isProper_iff]
    refine ⟨hS₂.isProper_of_forall_not_le hdisj₂, hdisj₂, s₂, hs₂, fun a b hab ↦ ?_⟩
    have hne : ((q₁, a) : L₁ × L₂) * (1, b) ≠ ⊥ :=
      fun hbot ↦ hq₁ (by simpa using congrArg Prod.fst hbot)
    rcases hmul (q₁, a) (1, b) hne ⟨by simp, hab⟩ with hc | hd
    · exact Or.inl hc.2
    · rw [radical_prod] at hd
      exact Or.inr hd.2
  · refine Or.inl ⟨?_, t₂, ht₂, ht₂q⟩
    have hdisj₁ : ∀ u₁ ∈ S₁, ¬ u₁ ≤ q₁ := fun u₁ hu₁ hle ↦
      hdisj (u₁, t₂) ⟨hu₁, ht₂⟩ ⟨hle, ht₂q⟩
    rw [isSPrimary_iff, ← isProper_iff]
    refine ⟨hS₁.isProper_of_forall_not_le hdisj₁, hdisj₁, s₁, hs₁, fun a b hab ↦ ?_⟩
    have hne : ((a, q₂) : L₁ × L₂) * (b, 1) ≠ ⊥ :=
      fun hbot ↦ hq₂ (by simpa using congrArg Prod.snd hbot)
    rcases hmul (a, q₂) (b, 1) hne ⟨hab, by simp⟩ with hc | hd
    · exact Or.inl hc.1
    · rw [radical_prod] at hd
      exact Or.inr hd.1

/-- For nonzero elements `q₁` and `q₂`, `(q₁, q₂)` is weakly `(S₁ ×ˢ S₂)`-primary if and only if
`(q₁, q₂)` is `(S₁ ×ˢ S₂)`-primary. -/
theorem isWeaklySPrimary_prod_iff_isSPrimary {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁)
    (hS₂ : IsMulClosed S₂) {q₁ : L₁} {q₂ : L₂} (hq₁ : q₁ ≠ ⊥) (hq₂ : q₂ ≠ ⊥) :
    IsWeaklySPrimary (S₁ ×ˢ S₂) (q₁, q₂) ↔ IsSPrimary (S₁ ×ˢ S₂) (q₁, q₂) :=
  ⟨fun hq ↦ isSPrimary_prod_of_or hS₁ hS₂ ((isWeaklySPrimary_prod_iff hS₁ hS₂ hq₁ hq₂).mp hq),
    IsSPrimary.isWeaklySPrimary⟩

/-- Three-way `List.TFAE` equivalence for `(q₁, q₂)` with `q₁ ≠ ⊥` and `q₂ ≠ ⊥`: weak
`(S₁ ×ˢ S₂)`-primarity, coordinatewise `S`-primarity on one factor with `S`-absorption on the
other, and `(S₁ ×ˢ S₂)`-primarity. -/
theorem isWeaklySPrimary_prod_tfae {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁)
    (hS₂ : IsMulClosed S₂) {q₁ : L₁} {q₂ : L₂} (hq₁ : q₁ ≠ ⊥) (hq₂ : q₂ ≠ ⊥) :
    List.TFAE
      [IsWeaklySPrimary (S₁ ×ˢ S₂) (q₁, q₂),
       (IsSPrimary S₁ q₁ ∧ ∃ t₂ ∈ S₂, t₂ ≤ q₂) ∨ (IsSPrimary S₂ q₂ ∧ ∃ t₁ ∈ S₁, t₁ ≤ q₁),
       IsSPrimary (S₁ ×ˢ S₂) (q₁, q₂)] := by
  tfae_have 1 ↔ 2 := isWeaklySPrimary_prod_iff hS₁ hS₂ hq₁ hq₂
  tfae_have 1 ↔ 3 := isWeaklySPrimary_prod_iff_isSPrimary hS₁ hS₂ hq₁ hq₂
  tfae_finish

end BinaryProduct

/-- Over a finite index type `ι` with `2 ≤ Fintype.card ι`, a nonzero element `q : ∀ i, L i` is
weakly `(Set.univ.pi S)`-primary if and only if there exists `j : ι` such that `q j` is
`(S j)`-primary and for every `i ≠ j` there exists `t ∈ S i` with `t ≤ q i`. -/
theorem isWeaklySPrimary_pi_iff {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {L : ι → Type*} [∀ i, CommMonoid (L i)] [∀ i, CompleteLattice (L i)]
    [∀ i, IsQuantale (L i)] [∀ i, IsIntegral (L i)] [∀ i, IsCompactlyGeneratedMul (L i)]
    {S : ∀ i, Set (L i)} (hS : ∀ i, IsMulClosed (S i)) {q : ∀ i, L i} (hq : q ≠ ⊥) :
    IsWeaklySPrimary (Set.univ.pi S) q ↔
      ∃ j : ι, IsSPrimary (S j) (q j) ∧ ∀ i : ι, i ≠ j → ∃ t ∈ S i, t ≤ q i := by
  classical
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hq_w
    rw [isWeaklySPrimary_iff] at hq_w
    obtain ⟨_, hdisj, s, hs, hmul⟩ := hq_w
    have hs_mem : ∀ i, s i ∈ S i := fun i ↦ hs i (Set.mem_univ i)
    have hex_le_of_rad : ∀ i : ι, s i ≤ radical (q i) → ∃ t ∈ S i, t ≤ q i := fun i hrad ↦ by
      obtain ⟨m, _, hm⟩ :=
        (compact_le_radical_iff ((hS i).isCompactElement (hs_mem i))).mp hrad
      exact ⟨(s i) ^ m, (hS i).pow_mem (hs_mem i) m, hm⟩
    have hex_not_rad : ∃ j : ι, ¬ s j ≤ radical (q j) := by
      by_contra hall
      push Not at hall
      exact hdisj (fun i ↦ (hex_le_of_rad i (hall i)).choose)
        (fun i _ ↦ (hex_le_of_rad i (hall i)).choose_spec.1)
        (fun i ↦ (hex_le_of_rad i (hall i)).choose_spec.2)
    obtain ⟨j, hj⟩ := hex_not_rad
    have hunique : ∀ i : ι, i ≠ j → s i ≤ radical (q i) := fun i hij ↦ by
      by_contra hi_not
      let c : ∀ k, L k := Function.update q j 1
      let d : ∀ k, L k := Function.update 1 j (q j)
      have hcd_eq : c * d = q := funext fun k ↦ by
        change c k * d k = q k
        by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [c, d, *]
      rcases hmul c d (hcd_eq.symm ▸ hq) hcd_eq.le with hc | hd
      · exact hj ((by simpa [c] using hc j : s j ≤ q j).trans (le_radical (q j)))
      · rw [radical_pi] at hd
        exact hi_not (by simpa [d, hij] using hd i)
    have hrest : ∀ i : ι, i ≠ j → ∃ t ∈ S i, t ≤ q i :=
      fun i hij ↦ hex_le_of_rad i (hunique i hij)
    refine ⟨j, ?_, hrest⟩
    have hdisj_j : ∀ tj ∈ S j, ¬ tj ≤ q j := fun tj htj hle_j ↦ by
      let t : ∀ i, L i := fun i ↦ if hij : i = j then hij ▸ tj else (hrest i hij).choose
      have ht_mem : t ∈ Set.univ.pi S := fun i _ ↦ by
        by_cases hij : i = j <;> [subst hij; skip]
        · simpa [t] using htj
        · simpa [t, hij] using (hrest i hij).choose_spec.1
      have ht_le : t ≤ q := fun i ↦ by
        by_cases hij : i = j <;> [subst hij; skip]
        · simpa [t] using hle_j
        · simpa [t, hij] using (hrest i hij).choose_spec.2
      exact hdisj t ht_mem ht_le
    rw [isSPrimary_iff, ← isProper_iff]
    refine ⟨(hS j).isProper_of_forall_not_le hdisj_j, hdisj_j, s j, hs_mem j, fun a b hab ↦ ?_⟩
    obtain ⟨i₀, hi₀j⟩ := exists_ne j
    let c' : ∀ i, L i := fun i ↦ if hij : i = j then hij ▸ a else (hrest i hij).choose
    let d' : ∀ i, L i := Function.update 1 j b
    have hc'd'_ne : c' * d' ≠ ⊥ := fun hbot ↦ (hS i₀).ne_bot (hrest i₀ hi₀j).choose_spec.1
      (by simpa [c', d', hi₀j] using congrFun hbot i₀)
    have hc'd'_le : c' * d' ≤ q := fun i ↦ by
      change c' i * d' i ≤ q i
      by_cases hij : i = j <;> [subst hij; skip]
      · simpa [c', d'] using hab
      · simpa [c', d', hij] using (hrest i hij).choose_spec.2
    rcases hmul c' d' hc'd'_ne hc'd'_le with hc' | hd'
    · exact Or.inl (by simpa [c'] using hc' j)
    · rw [radical_pi] at hd'
      exact Or.inr (by simpa [d'] using hd' j)
  · rintro ⟨j, hqj, hrest⟩
    refine IsSPrimary.isWeaklySPrimary ?_
    rw [isSPrimary_iff] at hqj
    obtain ⟨_, hdisj_j, sj, hsj, hmul_j⟩ := hqj
    have hne_ι : Nonempty ι := hnt.to_nonempty
    have hdisj : ∀ t ∈ Set.univ.pi S, ¬ t ≤ q :=
      fun t ht hle ↦ hdisj_j (t j) (ht j (Set.mem_univ j)) (hle j)
    let s : ∀ i, L i := fun i ↦ if hij : i = j then hij ▸ sj else (hrest i hij).choose
    have hs_mem : s ∈ Set.univ.pi S := fun i _ ↦ by
      by_cases hij : i = j <;> [subst hij; skip]
      · simpa [s] using hsj
      · simpa [s, hij] using (hrest i hij).choose_spec.1
    rw [isSPrimary_iff, ← isProper_iff]
    refine ⟨(IsMulClosed.pi hS).isProper_of_forall_not_le hdisj, hdisj, s, hs_mem,
      fun c d hcd ↦ ?_⟩
    rcases hmul_j (c j) (d j) (hcd j) with hcj | hdj
    · refine Or.inl fun i ↦ ?_
      change s i * c i ≤ q i
      by_cases hij : i = j <;> [subst hij; skip]
      · simpa [s] using hcj
      · exact (mul_le_left (s i) (c i)).trans
          (by simpa [s, hij] using (hrest i hij).choose_spec.2)
    · rw [radical_pi]
      refine Or.inr fun i ↦ ?_
      change s i * d i ≤ radical (q i)
      by_cases hij : i = j <;> [subst hij; skip]
      · simpa [s] using hdj
      · exact ((mul_le_left (s i) (d i)).trans
          (by simpa [s, hij] using (hrest i hij).choose_spec.2)).trans (le_radical (q i))

/-- Sharpness witness showing that `q ≠ ⊥` cannot be omitted in `isWeaklySPrimary_pi_iff`: on
`Fin 2 → Ideal ℤ` with `S i = {(1)}`, `⊥` is weakly `(Set.univ.pi S)`-primary while no coordinate
admits an element of `S i` below `⊥`. -/
theorem isWeaklySPrimary_pi_bot_and_not_exists_le :
    IsWeaklySPrimary (Set.univ.pi (fun _ : Fin 2 ↦ ({(1 : Ideal ℤ)} : Set (Ideal ℤ))))
        (⊥ : Fin 2 → Ideal ℤ) ∧
      ¬ ∃ j : Fin 2, IsSPrimary ({(1 : Ideal ℤ)} : Set (Ideal ℤ)) ((⊥ : Fin 2 → Ideal ℤ) j) ∧
        ∀ i : Fin 2, i ≠ j → ∃ t ∈ ({(1 : Ideal ℤ)} : Set (Ideal ℤ)),
          t ≤ (⊥ : Fin 2 → Ideal ℤ) i := by
  have : Nontrivial (Ideal ℤ) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
  have hS : ∀ _ : Fin 2, IsMulClosed ({(1 : Ideal ℤ)} : Set (Ideal ℤ)) :=
    fun _ ↦ isMulClosed_singleton_one'
  refine ⟨isWeaklySPrimary_bot (IsMulClosed.pi hS), fun ⟨j, _, hrest⟩ ↦ ?_⟩
  obtain ⟨i, hij⟩ := exists_ne j
  obtain ⟨t, ht, hle⟩ := hrest i hij
  exact (hS i).ne_bot ht (le_bot_iff.mp hle)

/-- Counterexample refuting the finite-product equivalence when `Fintype.card ι = 1` and `q ≠ ⊥`:
in `Fin 1 → Ideal SBranchRing` with `S _ = {(1)}` and `q _ = sBranchIdeal`, `q` is nonzero and
weakly `(Set.univ.pi S)`-primary yet fails the coordinatewise `S`-primary condition. -/
theorem not_isWeaklySPrimary_pi_iff_of_card_one_ne_bot :
    let L := fun _ : Fin 1 ↦ Ideal SBranchRing
    let S : ∀ i : Fin 1, Set (L i) := fun _ ↦ {(1 : Ideal SBranchRing)}
    let q : ∀ i : Fin 1, L i := fun _ ↦ sBranchIdeal
    (∀ i, IsMulClosed (S i)) ∧ q ≠ ⊥ ∧ IsWeaklySPrimary (Set.univ.pi S) q ∧
      ¬ (∃ j : Fin 1, IsSPrimary (S j) (q j) ∧
        ∀ i : Fin 1, i ≠ j → ∃ t ∈ S i, t ≤ q i) := by
  intro L S q
  have hS : ∀ i : Fin 1, IsMulClosed (S i) := fun _ ↦ isMulClosed_singleton_one_sBranchRing
  have hw0 :
      IsWeaklySPrimary ({(1 : Ideal SBranchRing)} : Set (Ideal SBranchRing)) sBranchIdeal :=
    isWeaklySPrimary_singleton_one_iff.mpr isWeaklyPrime_sBranchIdeal.isWeaklyPrimary
  rw [isWeaklySPrimary_iff] at hw0
  obtain ⟨hw0_prop, hw0_disj, s0, hs0, hw0_mul⟩ := hw0
  refine ⟨hS, fun hbot ↦ sBranchIdeal_ne_bot (congrFun hbot 0), ?_, fun ⟨j, hj, _⟩ ↦
    not_isPrimary_sBranchIdeal (isSPrimary_singleton_one_iff.mp hj)⟩
  rw [isWeaklySPrimary_iff]
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hw0_prop.ne (congrFun htop 0),
    fun t ht hle ↦ hw0_disj (t 0) (ht 0 (Set.mem_univ 0)) (hle 0),
    fun _ ↦ s0, fun _ _ ↦ hs0, fun a b hab0 hab ↦ ?_⟩
  have hab0' : a 0 * b 0 ≠ ⊥ := fun h0 ↦
    hab0 <| funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h0
  rcases hw0_mul (a 0) (b 0) hab0' (hab 0) with ha | hb
  · exact Or.inl fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact ha
  · rw [radical_pi]
    exact Or.inr fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hb

end Papers.arxiv_2606_11932
