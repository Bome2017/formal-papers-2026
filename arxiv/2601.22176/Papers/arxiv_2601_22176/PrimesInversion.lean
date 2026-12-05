module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Tardón, Pablo Martín-Santamaría,
   "Proliferating series by Jean Barraqué: a study and classification in mathematical terms",
   arXiv:2601.22176 (v1), https://arxiv.org/abs/2601.22176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22176.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Proliferating Series: Inversion (I), Primes (P), and Retrogradation (R) Special Cases

Formalization of Tardón and Martín-Santamaría's classification of proliferating permutations for
inversion, primes, and special cases of retrogradation (`arXiv:2601.22176v1`, Sections 4.1, 4.2,
and 4.4–4.4.2), using only standard Lean axioms:

* Inversion (`I`, Section 4.1): `ppI t s` is an involution of order at most `2`, with order `1`
  on a normalized series precisely when `n = 1` or (`n = 2` and `t = 0`).
* Primes (`P`, Section 4.2): `ppP t s` has order `n / gcd(n, t)`, full cycle type consisting of
  `gcd(n, t)` cycles of equal length `n / gcd(n, t)`, and iterated proliferations are transpositions
  of the original series.
* Retrogradation (`R`) `gcd(n, t)` invariance (Section 4.4): the set of obtainable cycle structures
  and the exact count of normalized series realizing each cycle structure depend only on
  `gcd(n, t)`, and transposition preserves the full cycle type of `ppR t`.
* Retrogradation with `t = 0` (Section 4.4.1): `ppR 0 s = mirrorInvolution s`, an involution of
  order `2` for `n ≥ 2` with `n / 2` two-cycles and one fixed point when `n` is odd.
* Retrogradation with `n` even and `t = n / 2` (Section 4.4.2): exact bijection on normalized
  series matching the full cycle structures of `ppR (n / 2)` with those of `ppRI t'` for any odd
  `t'`.
-/

namespace Papers.arxiv_2601_22176

public section

open Equiv Equiv.Perm

/-! ### Private auxiliary lemmas -/

private theorem fullCycleType_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} (hσ : σ ^ 2 = 1) :
    σ.fullCycleType =
      Multiset.replicate (Fintype.card {x : α // σ x = x}) 1 +
        Multiset.replicate ((Fintype.card α - Fintype.card {x : α // σ x = x}) / 2) 2 := by
  have hord_dvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one hσ
  have hmem : ∀ c ∈ σ.fullCycleType, c = 1 ∨ c = 2 := by
    intro c hc
    have hpos : 0 < c := Equiv.Perm.pos_of_mem_fullCycleType hc
    have hdvd : c ∣ 2 :=
      dvd_trans (Equiv.Perm.dvd_of_mem_parts_partition (Equiv.Perm.fullCycleType_def σ ▸ hc))
        hord_dvd
    have hle : c ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  set k₁ := σ.fullCycleType.count 1
  set k₂ := σ.fullCycleType.count 2
  have hdecomp : σ.fullCycleType = Multiset.replicate k₁ 1 + Multiset.replicate k₂ 2 := by
    ext c
    by_cases hc1 : c = 1
    · subst hc1
      simp [k₁, Multiset.count_replicate]
    · by_cases hc2 : c = 2
      · subst hc2
        simp [k₂, Multiset.count_replicate]
      · have hnot : c ∉ σ.fullCycleType := fun hc => by
          rcases hmem c hc with rfl | rfl <;> contradiction
        simp [Multiset.count_eq_zero.mpr hnot, Multiset.count_replicate,
          Ne.symm hc1, Ne.symm hc2]
  have hk₁ : k₁ = Fintype.card {x : α // σ x = x} := by
    rw [show k₁ = σ.fullCycleType.count 1 from rfl,
      Equiv.Perm.count_one_fullCycleType, Equiv.Perm.card_subtype_apply_eq]
  have hsum : Fintype.card α = k₁ + 2 * k₂ := by
    have hs := Equiv.Perm.sum_fullCycleType σ
    rw [hdecomp, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at hs
    simp only [smul_eq_mul, mul_one] at hs
    omega
  have hk₂ : k₂ = (Fintype.card α - k₁) / 2 := by omega
  rw [hdecomp, hk₂, hk₁]

private theorem mirrorInvolution_trans {n : ℕ} (s : Series n) (h : Perm (ZMod n)) :
    mirrorInvolution (s.trans h) = h * mirrorInvolution s * h⁻¹ := by
  ext x
  simp [mirrorInvolution_apply, Equiv.Perm.inv_def]

private def normalizedSeriesEquivOfFixZero {n : ℕ} [NeZero n] (h : Perm (ZMod n))
    (hh0 : h 0 = 0) :
    {s : Series n // IsNormalizedSeries s} ≃ {s : Series n // IsNormalizedSeries s} where
  toFun s := ⟨s.1.trans h, by
    rw [isNormalizedSeries_iff]
    simp [Equiv.trans_apply, (isNormalizedSeries_iff s.1).mp s.2, hh0]⟩
  invFun s := ⟨s.1.trans h⁻¹, by
    rw [isNormalizedSeries_iff]
    have hinv0 : h⁻¹ 0 = 0 := by
      apply h.injective
      simp [hh0]
    simp [Equiv.trans_apply, (isNormalizedSeries_iff s.1).mp s.2, hinv0]⟩
  left_inv s := Subtype.ext <| by
    ext i
    simp
  right_inv s := Subtype.ext <| by
    ext i
    simp

/-- Decidability of `IsNormalizedSeries` via its defining equation `s 0 = 0`. -/
scoped instance instDecidableIsNormalizedSeries {n : ℕ} [NeZero n] (s : Series n) :
    Decidable (IsNormalizedSeries s) :=
  decidable_of_iff (s 0 = 0) (isNormalizedSeries_iff s).symm

private theorem card_normalized_eq_of_equiv {n : ℕ} [NeZero n]
    {f g : Series n → Multiset ℕ}
    (e : {s : Series n // IsNormalizedSeries s} ≃ {s : Series n // IsNormalizedSeries s})
    (he : ∀ s, g (e s).1 = f s.1) (μ : Multiset ℕ) :
    Fintype.card {s : Series n // IsNormalizedSeries s ∧ f s = μ} =
      Fintype.card {s : Series n // IsNormalizedSeries s ∧ g s = μ} := by
  refine Fintype.card_congr
    { toFun := fun s => ⟨(e ⟨s.1, s.2.1⟩).1, (e ⟨s.1, s.2.1⟩).2, by
        rw [he ⟨s.1, s.2.1⟩, s.2.2]⟩
      invFun := fun s => ⟨(e.symm ⟨s.1, s.2.1⟩).1, (e.symm ⟨s.1, s.2.1⟩).2, by
        have h := he (e.symm ⟨s.1, s.2.1⟩)
        rw [Equiv.apply_symm_apply] at h
        rw [← h, s.2.2]⟩
      left_inv := fun s => Subtype.ext <| by
        simp
      right_inv := fun s => Subtype.ext <| by
        simp }

/-! ### Section 4.1: Proliferations using Inversion (I) -/

/-- The proliferating permutation associated with inversion and any transposition is an
involution. -/
theorem ppI_sq_eq_one {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    (ppI t s) ^ 2 = 1 := by
  rw [sq]
  ext x
  simp only [ppI_eq, Perm.mul_apply, transposePerm_apply, invertAboutPerm_apply, Perm.one_apply]
  ring

/-- Every cycle in the full cycle type of `ppI t s` has length `1` or `2`. -/
theorem mem_fullCycleType_ppI {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) {c : ℕ}
    (hc : c ∈ (ppI t s).fullCycleType) :
    c = 1 ∨ c = 2 := by
  have hpos : 0 < c := Equiv.Perm.pos_of_mem_fullCycleType hc
  have hdvd : c ∣ 2 :=
    dvd_trans (Equiv.Perm.dvd_of_mem_parts_partition (Equiv.Perm.fullCycleType_def (ppI t s) ▸ hc))
      (orderOf_dvd_of_pow_eq_one (ppI_sq_eq_one t s))
  have hle : c ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- The proliferating permutation for inversion has order at most `2`. -/
theorem orderOf_ppI_le_two {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    orderOf (ppI t s) ≤ 2 :=
  Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (ppI_sq_eq_one t s))

/-- On a normalized series, the inversion proliferating permutation has order `1` if and only if
`n = 1` or (`n = 2` and `t = 0`). -/
theorem orderOf_ppI_eq_one_iff {n : ℕ} [NeZero n] (t : ZMod n) {s : Series n}
    (hs : IsNormalizedSeries s) :
    orderOf (ppI t s) = 1 ↔ n = 1 ∨ (n = 2 ∧ t = 0) := by
  rw [ppI_eq_of_normalized t hs, orderOf_eq_one_iff]
  constructor
  · intro h
    have h0 : invTransPerm t 0 = (0 : ZMod n) := by
      simpa using Equiv.congr_fun h 0
    have ht0 : t = 0 := by simpa using h0
    have h1 : invTransPerm t 1 = (1 : ZMod n) := by
      simpa using Equiv.congr_fun h 1
    have htwo : ((2 : ℕ) : ZMod n) = 0 := by
      simp only [invTransPerm_apply, ht0, add_zero] at h1
      have h2 : (1 : ZMod n) + 1 = 0 := by
        calc
          (1 : ZMod n) + 1 = -1 + 1 := by rw [h1]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using h2
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp htwo
    have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hle : n ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, ht0⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · ext x
      exact Subsingleton.elim _ _
    · ext x
      simp only [invTransPerm_apply, add_zero, Perm.one_apply]
      fin_cases x <;> rfl

/-- On a normalized series, the inversion proliferating permutation has order `2` except when
`n = 1` or (`n = 2` and `t = 0`). -/
theorem orderOf_ppI_eq_two_iff {n : ℕ} [NeZero n] (t : ZMod n) {s : Series n}
    (hs : IsNormalizedSeries s) :
    orderOf (ppI t s) = 2 ↔ ¬ (n = 1 ∨ (n = 2 ∧ t = 0)) := by
  have hdvd : orderOf (ppI t s) ∣ 2 := orderOf_dvd_of_pow_eq_one (ppI_sq_eq_one t s)
  have hpos : 0 < orderOf (ppI t s) := orderOf_pos (ppI t s)
  have hle : orderOf (ppI t s) ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  rw [← orderOf_ppI_eq_one_iff t hs]
  omega

/-- Applying the inversion proliferating permutation twice returns to the original series. -/
theorem iterateProliferation_inversion_two {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    iterateProliferation s (inversionSeries t s) 2 = s := by
  rw [iterateProliferation_eq_self_iff]
  have hpp : proliferatingPerm s (inversionSeries t s) = ppI t s := by
    ext x
    simp [ppI_eq]
  rw [hpp]
  exact orderOf_dvd_of_pow_eq_one (ppI_sq_eq_one t s)

/-! ### Section 4.2: Proliferations using Primes (P) -/

private theorem transposePerm_pow_apply {n : ℕ} (t : ZMod n) (k : ℕ) (x : ZMod n) :
    ((transposePerm t) ^ k) x = x + (k : ZMod n) * t := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Perm.mul_apply, ih, transposePerm_apply]
    push_cast
    ring

/-- Iterating the prime proliferating permutation `k` times adds `k * t` to every note. -/
theorem ppP_pow_apply {n : ℕ} (t : ZMod n) (s : Series n) (k : ℕ) (x : ZMod n) :
    ((ppP t s) ^ k) x = x + (k : ZMod n) * t := by
  rw [ppP_eq]
  exact transposePerm_pow_apply t k x

/-- The order of the transposition permutation `transposePerm t` is `n / gcd(n, t)`. -/
theorem orderOf_transposePerm {n : ℕ} [NeZero n] (t : ZMod n) :
    orderOf (transposePerm t) = n / Nat.gcd n t.val := by
  have hpow_iff : ∀ k : ℕ, (transposePerm t) ^ k = 1 ↔ k • t = 0 := by
    intro k
    rw [nsmul_eq_mul]
    constructor
    · intro h
      have h0 := Equiv.congr_fun h 0
      simpa [transposePerm_pow_apply] using h0
    · intro h
      ext x
      simp [transposePerm_pow_apply, h]
  have hord : orderOf (transposePerm t) = addOrderOf t := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, hpow_iff]
      exact addOrderOf_nsmul_eq_zero t
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← hpow_iff]
      exact pow_orderOf_eq_one (transposePerm t)
  calc
    orderOf (transposePerm t) = addOrderOf t := hord
    _ = addOrderOf (t.val : ZMod n) := by rw [ZMod.natCast_zmod_val]
    _ = n / Nat.gcd n t.val := ZMod.addOrderOf_coe t.val (NeZero.ne n)

/-- The prime proliferating permutation has order `n / gcd(n, t)`. -/
theorem orderOf_ppP {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    orderOf (ppP t s) = n / Nat.gcd n t.val := by
  rw [ppP_eq]
  exact orderOf_transposePerm t

/-- The full cycle type of `transposePerm t` consists of `gcd(n, t)` cycles of equal length
`n / gcd(n, t)`. -/
theorem fullCycleType_transposePerm {n : ℕ} [NeZero n] (t : ZMod n) :
    (transposePerm t).fullCycleType =
      Multiset.replicate (Nat.gcd n t.val) (n / Nat.gcd n t.val) := by
  classical
  set σ := transposePerm t
  set d := Nat.gcd n t.val
  set m := n / d
  have hdm : d * m = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n t.val)
  have hm_pos : 0 < m := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left t.val hn_pos
    have hd_le : d ≤ n := Nat.le_of_dvd hn_pos (Nat.gcd_dvd_left n t.val)
    exact Nat.div_pos hd_le hd_pos
  have haddOrd : addOrderOf t = m := by
    calc
      addOrderOf t = addOrderOf (t.val : ZMod n) := by rw [ZMod.natCast_zmod_val]
      _ = m := ZMod.addOrderOf_coe t.val (NeZero.ne n)
  have hper_iff : ∀ (x : ZMod n) (k : ℕ), Function.IsPeriodicPt σ k x ↔ m ∣ k := by
    intro x k
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow,
      transposePerm_pow_apply, add_eq_left, ← nsmul_eq_mul,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, haddOrd]
  have hmp : ∀ x : ZMod n, m = Function.minimalPeriod σ x := by
    intro x
    apply Nat.dvd_antisymm
    · exact (hper_iff x _).mp (Function.isPeriodicPt_minimalPeriod σ x)
    · exact ((hper_iff x m).mpr dvd_rfl).minimalPeriod_dvd
  have hmap :
      σ.fullCycleType =
        (Finset.univ : Finset (Quotient (SameCycle.setoid σ))).val.map (fun _ => m) :=
    Equiv.Perm.fullCycleType_eq_map_univ σ (Equiv.refl _) (fun x => hmp x)
  have hrep :
      σ.fullCycleType =
        Multiset.replicate (Fintype.card (Quotient (SameCycle.setoid σ))) m := by
    rw [hmap, Multiset.map_const', Finset.card_val, Finset.card_univ]
  have hsum := Equiv.Perm.sum_fullCycleType σ
  rw [hrep, Multiset.sum_replicate, smul_eq_mul, ZMod.card] at hsum
  have hcard : Fintype.card (Quotient (SameCycle.setoid σ)) = d :=
    Nat.eq_of_mul_eq_mul_right hm_pos (hsum.trans hdm.symm)
  rw [hrep, hcard]

/-- The full cycle type of `ppP t s` consists of `gcd(n, t)` cycles, each of length
`n / gcd(n, t)`. -/
theorem fullCycleType_ppP {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    (ppP t s).fullCycleType =
      Multiset.replicate (Nat.gcd n t.val) (n / Nat.gcd n t.val) := by
  rw [ppP_eq]
  exact fullCycleType_transposePerm t

/-- Every iterated proliferation obtained from a prime transformation `P_t` is simply a
transposition of the original series. -/
theorem iterateProliferation_prime {n : ℕ} (t : ZMod n) (s : Series n) (k : ℕ) :
    iterateProliferation s (primeSeries t s) k = primeSeries ((k : ZMod n) * t) s := by
  have hpp : proliferatingPerm s (primeSeries t s) = ppP t s := by
    ext x
    simp
  ext i
  rw [iterateProliferation_apply, hpp, ppP_pow_apply, primeSeries_apply]

/-! ### Section 4.4 Intro: `gcd(n, t)` invariance and shift-conjugacy for Retrogradation (R) -/

private theorem exists_conj_transposePerm_fix_zero {n : ℕ} [NeZero n] {t₁ t₂ : ZMod n}
    (hgcd : Nat.gcd n t₁.val = Nat.gcd n t₂.val) :
    ∃ h : Perm (ZMod n), h 0 = 0 ∧ h * transposePerm t₁ * h⁻¹ = transposePerm t₂ := by
  have hfull : (transposePerm t₁).fullCycleType = (transposePerm t₂).fullCycleType := by
    rw [fullCycleType_transposePerm, fullCycleType_transposePerm, hgcd]
  have hct : (transposePerm t₁).cycleType = (transposePerm t₂).cycleType := by
    rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType,
      ← Equiv.Perm.filter_fullCycleType_eq_cycleType, hfull]
  obtain ⟨h₀, hh₀⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct)
  refine ⟨transposePerm (-(h₀ 0)) * h₀, ?_, ?_⟩
  · simp
  · have hcomm : transposePerm (-(h₀ 0)) * transposePerm t₂ * (transposePerm (-(h₀ 0)))⁻¹ =
        transposePerm t₂ := by
      ext x
      simp only [Perm.mul_apply, transposePerm_inv, transposePerm_apply]
      ring
    calc
      (transposePerm (-(h₀ 0)) * h₀) * transposePerm t₁ * (transposePerm (-(h₀ 0)) * h₀)⁻¹
          = transposePerm (-(h₀ 0)) * (h₀ * transposePerm t₁ * h₀⁻¹) *
              (transposePerm (-(h₀ 0)))⁻¹ := by group
      _ = transposePerm (-(h₀ 0)) * transposePerm t₂ * (transposePerm (-(h₀ 0)))⁻¹ := by
            rw [hh₀]
      _ = transposePerm t₂ := hcomm

/-- If `gcd(n, t₁) = gcd(n, t₂)`, then there is a bijection on normalized `n`-note series
preserving the full cycle type of the retrogradation proliferating permutation. -/
theorem ppR_same_gcd_equiv {n : ℕ} [NeZero n] {t₁ t₂ : ZMod n}
    (hgcd : Nat.gcd n t₁.val = Nat.gcd n t₂.val) :
    ∃ e : {s : Series n // IsNormalizedSeries s} ≃ {s : Series n // IsNormalizedSeries s},
      ∀ s, (ppR t₂ (e s).1).fullCycleType = (ppR t₁ s.1).fullCycleType := by
  obtain ⟨h, hh0, hhconj⟩ := exists_conj_transposePerm_fix_zero hgcd
  refine ⟨normalizedSeriesEquivOfFixZero h hh0, fun s => ?_⟩
  have hpp : ppR t₂ (s.1.trans h) = h * ppR t₁ s.1 * h⁻¹ := by
    rw [ppR_eq, ppR_eq, mirrorInvolution_trans, ← hhconj]
    group
  change (ppR t₂ (s.1.trans h)).fullCycleType = (ppR t₁ s.1).fullCycleType
  rw [hpp, Equiv.Perm.fullCycleType_conj]

/-- The set of full cycle types obtainable by normalized series under `ppR t` depends only on
`gcd(n, t)`. -/
theorem obtainable_fullCycleType_ppR_eq_of_gcd_eq {n : ℕ} [NeZero n] {t₁ t₂ : ZMod n}
    (hgcd : Nat.gcd n t₁.val = Nat.gcd n t₂.val) (μ : Multiset ℕ) :
    (∃ s : Series n, IsNormalizedSeries s ∧ (ppR t₁ s).fullCycleType = μ) ↔
      ∃ s : Series n, IsNormalizedSeries s ∧ (ppR t₂ s).fullCycleType = μ := by
  obtain ⟨e, he⟩ := ppR_same_gcd_equiv hgcd
  constructor
  · rintro ⟨s, hs, hμ⟩
    exact ⟨(e ⟨s, hs⟩).1, (e ⟨s, hs⟩).2, (he ⟨s, hs⟩).trans hμ⟩
  · rintro ⟨s, hs, hμ⟩
    refine ⟨(e.symm ⟨s, hs⟩).1, (e.symm ⟨s, hs⟩).2, ?_⟩
    have h := he (e.symm ⟨s, hs⟩)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans hμ

/-- The number of normalized `n`-note series realizing a given full cycle type `μ` under `ppR t`
depends only on `gcd(n, t)`. -/
theorem card_normalized_ppR_eq_of_gcd_eq {n : ℕ} [NeZero n] {t₁ t₂ : ZMod n}
    (hgcd : Nat.gcd n t₁.val = Nat.gcd n t₂.val) (μ : Multiset ℕ) :
    Fintype.card {s : Series n // IsNormalizedSeries s ∧ (ppR t₁ s).fullCycleType = μ} =
      Fintype.card {s : Series n // IsNormalizedSeries s ∧ (ppR t₂ s).fullCycleType = μ} := by
  obtain ⟨e, he⟩ := ppR_same_gcd_equiv hgcd
  exact card_normalized_eq_of_equiv e he μ

/-- Transposing a series by `c` conjugates its retrogradation proliferating permutation by
`transposePerm c`. -/
theorem ppR_shift_conj {n : ℕ} (t c : ZMod n) (s : Series n) :
    ppR t (primeSeries c s) = transposePerm c * ppR t s * (transposePerm c)⁻¹ := by
  have hprime : primeSeries c s = s.trans (transposePerm c) := by
    ext i
    simp
  have hcomm : transposePerm t * transposePerm c = transposePerm c * transposePerm t := by
    ext x
    simp only [Perm.mul_apply, transposePerm_apply]
    ring
  rw [ppR_eq, ppR_eq, hprime, mirrorInvolution_trans]
  calc
    transposePerm t * (transposePerm c * mirrorInvolution s * (transposePerm c)⁻¹)
        = (transposePerm t * transposePerm c) * mirrorInvolution s * (transposePerm c)⁻¹ := by
            group
    _ = (transposePerm c * transposePerm t) * mirrorInvolution s * (transposePerm c)⁻¹ := by
            rw [hcomm]
    _ = transposePerm c * (transposePerm t * mirrorInvolution s) * (transposePerm c)⁻¹ := by
            group

/-- Transposing a series preserves the full cycle type of its retrogradation proliferating
permutation. -/
theorem fullCycleType_ppR_primeSeries {n : ℕ} [NeZero n] (t c : ZMod n) (s : Series n) :
    (ppR t (primeSeries c s)).fullCycleType = (ppR t s).fullCycleType := by
  rw [ppR_shift_conj, Equiv.Perm.fullCycleType_conj]

/-- Every full cycle type obtainable by an arbitrary series under `ppR t` is already obtainable
by a normalized series. -/
theorem obtainable_fullCycleType_ppR_iff_normalized {n : ℕ} [NeZero n] (t : ZMod n)
    (μ : Multiset ℕ) :
    (∃ s : Series n, (ppR t s).fullCycleType = μ) ↔
      ∃ s : Series n, IsNormalizedSeries s ∧ (ppR t s).fullCycleType = μ := by
  constructor
  · rintro ⟨s, hμ⟩
    refine ⟨primeSeries (-(s 0)) s, ?_, ?_⟩
    · rw [isNormalizedSeries_iff]
      simp
    · rw [fullCycleType_ppR_primeSeries, hμ]
  · rintro ⟨s, _, hμ⟩
    exact ⟨s, hμ⟩

/-! ### Section 4.4.1: Retrogradation (R) when `t = 0` -/

/-- With zero transposition, the retrogradation proliferating permutation coincides with the
mirror involution of the series. -/
theorem ppR_zero_eq_mirror {n : ℕ} (s : Series n) :
    ppR 0 s = mirrorInvolution s := by
  rw [ppR_eq, transposePerm_zero, one_mul]

/-- The retrogradation proliferating permutation with `t = 0` is an involution. -/
theorem ppR_zero_sq_eq_one {n : ℕ} (s : Series n) :
    (ppR 0 s) ^ 2 = 1 := by
  rw [sq, ppR_zero_eq_mirror, mirrorInvolution_mul_self]

/-- The retrogradation proliferating permutation with `t = 0` has order at most `2`. -/
theorem orderOf_ppR_zero_le_two {n : ℕ} (s : Series n) :
    orderOf (ppR 0 s) ≤ 2 :=
  Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (ppR_zero_sq_eq_one s))

/-- For any series of length `n ≥ 2`, the retrogradation proliferating permutation with `t = 0`
has order exactly `2`. -/
theorem orderOf_ppR_zero_eq_two {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : Series n) :
    orderOf (ppR 0 s) = 2 := by
  have hdvd : orderOf (ppR 0 s) ∣ 2 := orderOf_dvd_of_pow_eq_one (ppR_zero_sq_eq_one s)
  have hpos : 0 < orderOf (ppR 0 s) := orderOf_pos (ppR 0 s)
  have hle : orderOf (ppR 0 s) ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have hne1 : orderOf (ppR 0 s) ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff, ppR_zero_eq_mirror] at h1
    have h0 : mirrorInvolution s (s ⟨0, by omega⟩) = s ⟨0, by omega⟩ := by
      simpa using Equiv.congr_fun h1 (s ⟨0, by omega⟩)
    rw [mirrorInvolution_apply_series] at h0
    have hrev : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ := s.injective h0
    have hval := congrArg Fin.val hrev
    simp [Fin.val_rev] at hval
    omega
  omega

/-- The full cycle type of `ppR 0 s` consists of `n / 2` cycles of length `2`, together with a
single fixed point when `n` is odd. -/
theorem fullCycleType_ppR_zero {n : ℕ} [NeZero n] (s : Series n) :
    (ppR 0 s).fullCycleType =
      if Even n then Multiset.replicate (n / 2) 2
      else 1 ::ₘ Multiset.replicate (n / 2) 2 := by
  rw [ppR_zero_eq_mirror, mirrorInvolution_def, Equiv.Perm.fullCycleType_permCongr]
  have hsq : (retrogradePerm n) ^ 2 = 1 := by
    rw [sq, retrogradePerm_mul_self]
  rw [fullCycleType_of_sq_eq_one hsq, Fintype.card_fin]
  have hfix_iff : ∀ i : Fin n, retrogradePerm n i = i ↔ 2 * i.val + 1 = n := by
    intro i
    rw [retrogradePerm_apply, Fin.ext_iff, Fin.val_rev]
    omega
  split_ifs with heven
  · have hempty : IsEmpty {i : Fin n // retrogradePerm n i = i} := by
      refine ⟨fun ⟨i, hi⟩ => ?_⟩
      have h2 := (hfix_iff i).mp hi
      rcases heven with ⟨m, hm⟩
      omega
    rw [Fintype.card_eq_zero]
    simp
  · have huniq : Unique {i : Fin n // retrogradePerm n i = i} :=
      { default := ⟨⟨n / 2, by
          have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
          omega⟩, (hfix_iff _).mpr (by
          rcases Nat.even_or_odd n with hev | ⟨m, hm⟩
          · exact absurd hev heven
          · dsimp only
            omega)⟩
        uniq := fun ⟨i, hi⟩ => Subtype.ext <| Fin.ext <| by
          have h2 := (hfix_iff i).mp hi
          dsimp only
          omega }
    rw [Fintype.card_unique]
    have hdiv : (n - 1) / 2 = n / 2 := by
      rcases Nat.even_or_odd n with hev | ⟨m, hm⟩
      · exact absurd hev heven
      · omega
    rw [hdiv, Multiset.replicate_one, Multiset.singleton_add]

/-! ### Section 4.4.2: Retrogradation (R) when `n` is even and `t = n / 2` -/

private theorem transposePerm_half_sq {n : ℕ} (hn : Even n) :
    (transposePerm ((n / 2 : ℕ) : ZMod n)) ^ 2 = 1 := by
  rw [sq]
  ext x
  simp only [Perm.mul_apply, transposePerm_apply, Perm.one_apply, add_assoc]
  have h2 : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add]
    rcases hn with ⟨m, rfl⟩
    have hm : (m + m) / 2 + (m + m) / 2 = m + m := by omega
    rw [hm, ZMod.natCast_self]
  rw [h2, add_zero]

private theorem transposePerm_half_no_fix {n : ℕ} [NeZero n] (hn : Even n) (x : ZMod n) :
    transposePerm ((n / 2 : ℕ) : ZMod n) x ≠ x := by
  intro h
  simp only [transposePerm_apply, add_eq_left] at h
  have hdvd : n ∣ n / 2 := (ZMod.natCast_eq_zero_iff (n / 2) n).mp h
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases hn with ⟨m, rfl⟩
  have hle : m + m ≤ (m + m) / 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem invTransPerm_odd_no_fix {n : ℕ} [NeZero n] (hn : Even n) (t' : ZMod n)
    (ht' : Odd t'.val) (x : ZMod n) :
    invTransPerm t' x ≠ x := by
  intro h
  simp only [invTransPerm_apply] at h
  have ht_eq : t' = x + x := by
    calc
      t' = x + (-x + t') := by ring
      _ = x + x := by rw [h]
  have hcast : t' = ((x.val + x.val : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    exact ht_eq
  have hval : t'.val = (x.val + x.val) % n := by
    rw [hcast, ZMod.val_natCast]
  rcases hn with ⟨m, hm⟩
  rcases ht' with ⟨k, hk⟩
  have hmod := Nat.div_add_mod (x.val + x.val) n
  set q := (x.val + x.val) / n
  have hmul : n * q = 2 * (m * q) := by
    rw [hm]
    ring
  omega

private theorem exists_comm_fpf_involution_send_zero {α : Type*}
    {ι : Perm α} (hsq : ι * ι = 1) (hfpf : ∀ x, ι x ≠ x) (a z : α) :
    ∃ k : Perm α, k a = z ∧ k * ι * k⁻¹ = ι := by
  classical
  have hι : ∀ x, ι (ι x) = x := fun x => by
    simpa [Perm.mul_apply] using Equiv.congr_fun hsq x
  by_cases haz : a = z
  · subst haz
    exact ⟨1, rfl, by group⟩
  · by_cases haiz : a = ι z
    · refine ⟨ι, ?_, ?_⟩
      · rw [haiz, hι]
      · group
    · set k : Perm α := Equiv.swap a z * Equiv.swap (ι a) (ι z)
      have haiz' : a ≠ ι z := haiz
      have hziz : z ≠ ι z := (hfpf z).symm
      have haia : a ≠ ι a := (hfpf a).symm
      have hzia : z ≠ ι a := fun h => haiz' (by rw [h, hι])
      have hiaiz : ι a ≠ ι z := fun h => haz (ι.injective h)
      have hka : k a = z := by
        simp [k, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne haia haiz']
      have hcomm : k * ι = ι * k := by
        ext x
        simp only [Perm.mul_apply, k]
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne haiz'.symm hziz.symm,
            Equiv.swap_apply_of_ne_of_ne haia haiz', Equiv.swap_apply_left]
        · by_cases hxz : x = z
          · subst hxz
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne haia.symm hzia.symm,
              Equiv.swap_apply_of_ne_of_ne hzia hziz, Equiv.swap_apply_right]
          · by_cases hxia : x = ι a
            · subst hxia
              rw [hι, Equiv.swap_apply_of_ne_of_ne haia haiz', Equiv.swap_apply_left,
                Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne haiz'.symm hziz.symm, hι]
            · by_cases hxiz : x = ι z
              · subst hxiz
                rw [hι, Equiv.swap_apply_of_ne_of_ne hzia hziz, Equiv.swap_apply_right,
                  Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne haia.symm hzia.symm, hι]
              · have hιa : ι x ≠ a := fun h => hxia (by rw [← h, hι])
                have hιz : ι x ≠ z := fun h => hxiz (by rw [← h, hι])
                have hιia : ι x ≠ ι a := fun h => hxa (ι.injective h)
                have hιiz : ι x ≠ ι z := fun h => hxz (ι.injective h)
                rw [Equiv.swap_apply_of_ne_of_ne hιia hιiz,
                  Equiv.swap_apply_of_ne_of_ne hιa hιz,
                  Equiv.swap_apply_of_ne_of_ne hxia hxiz,
                  Equiv.swap_apply_of_ne_of_ne hxa hxz]
      refine ⟨k, hka, ?_⟩
      rw [hcomm]
      group

/-- When `n` is even and `t'` is odd, there is a bijection on normalized `n`-note series
matching the full cycle type of `ppR (n / 2)` with that of `ppRI t'`. -/
theorem ppR_half_equiv_ppRI_odd {n : ℕ} [NeZero n] (hn : Even n) (t' : ZMod n)
    (ht' : Odd t'.val) :
    ∃ e : {s : Series n // IsNormalizedSeries s} ≃ {s : Series n // IsNormalizedSeries s},
      ∀ s, (ppRI t' (e s).1).fullCycleType = (ppR ((n / 2 : ℕ) : ZMod n) s.1).fullCycleType := by
  set τ := transposePerm ((n / 2 : ℕ) : ZMod n)
  set ι := invTransPerm t'
  have hτ_fpf : ∀ x, τ x ≠ x := transposePerm_half_no_fix hn
  have hι_fpf : ∀ x, ι x ≠ x := invTransPerm_odd_no_fix hn t' ht'
  have hτ_full : τ.fullCycleType = Multiset.replicate (n / 2) 2 := by
    rw [fullCycleType_of_sq_eq_one (transposePerm_half_sq hn)]
    have : IsEmpty {x : ZMod n // τ x = x} := ⟨fun ⟨x, hx⟩ => hτ_fpf x hx⟩
    rw [Fintype.card_eq_zero, ZMod.card]
    simp
  have hι_full : ι.fullCycleType = Multiset.replicate (n / 2) 2 := by
    rw [fullCycleType_of_sq_eq_one (by rw [sq]; exact invTransPerm_mul_self t')]
    have : IsEmpty {x : ZMod n // ι x = x} := ⟨fun ⟨x, hx⟩ => hι_fpf x hx⟩
    rw [Fintype.card_eq_zero, ZMod.card]
    simp
  have hct : τ.cycleType = ι.cycleType := by
    rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType,
      ← Equiv.Perm.filter_fullCycleType_eq_cycleType, hτ_full, hι_full]
  obtain ⟨h₀, hh₀⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct)
  obtain ⟨k, hk0, hkcomm⟩ :=
    exists_comm_fpf_involution_send_zero (invTransPerm_mul_self t') hι_fpf (h₀ 0) 0
  set h : Perm (ZMod n) := k * h₀
  have hh0 : h 0 = 0 := by
    simp [h, hk0]
  have hhconj : h * τ * h⁻¹ = ι := by
    calc
      (k * h₀) * τ * (k * h₀)⁻¹ = k * (h₀ * τ * h₀⁻¹) * k⁻¹ := by group
      _ = k * ι * k⁻¹ := by rw [hh₀]
      _ = ι := hkcomm
  refine ⟨normalizedSeriesEquivOfFixZero h hh0, fun s => ?_⟩
  have hnorm : IsNormalizedSeries (s.1.trans h) := (normalizedSeriesEquivOfFixZero h hh0 s).2
  have hpp : ppRI t' (s.1.trans h) = h * ppR ((n / 2 : ℕ) : ZMod n) s.1 * h⁻¹ := by
    rw [ppRI_eq_of_normalized t' hnorm, ppR_eq, mirrorInvolution_trans]
    change ι * (h * mirrorInvolution s.1 * h⁻¹) = h * (τ * mirrorInvolution s.1) * h⁻¹
    rw [← hhconj]
    group
  change (ppRI t' (s.1.trans h)).fullCycleType = (ppR ((n / 2 : ℕ) : ZMod n) s.1).fullCycleType
  rw [hpp, Equiv.Perm.fullCycleType_conj]

/-- When `n` is even and `t'` is odd, the obtainable full cycle types for normalized series under
`ppR (n / 2)` coincide with those under `ppRI t'`. -/
theorem obtainable_fullCycleType_ppR_half_iff_ppRI_odd {n : ℕ} [NeZero n] (hn : Even n)
    (t' : ZMod n) (ht' : Odd t'.val) (μ : Multiset ℕ) :
    (∃ s : Series n, IsNormalizedSeries s ∧
        (ppR ((n / 2 : ℕ) : ZMod n) s).fullCycleType = μ) ↔
      ∃ s : Series n, IsNormalizedSeries s ∧ (ppRI t' s).fullCycleType = μ := by
  obtain ⟨e, he⟩ := ppR_half_equiv_ppRI_odd hn t' ht'
  constructor
  · rintro ⟨s, hs, hμ⟩
    exact ⟨(e ⟨s, hs⟩).1, (e ⟨s, hs⟩).2, (he ⟨s, hs⟩).trans hμ⟩
  · rintro ⟨s, hs, hμ⟩
    refine ⟨(e.symm ⟨s, hs⟩).1, (e.symm ⟨s, hs⟩).2, ?_⟩
    have h := he (e.symm ⟨s, hs⟩)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans hμ

/-- When `n` is even and `t'` is odd, the number of normalized `n`-note series realizing a given
full cycle type `μ` under `ppR (n / 2)` equals the number realizing `μ` under `ppRI t'`. -/
theorem card_normalized_ppR_half_eq_ppRI_odd {n : ℕ} [NeZero n] (hn : Even n)
    (t' : ZMod n) (ht' : Odd t'.val) (μ : Multiset ℕ) :
    Fintype.card {s : Series n // IsNormalizedSeries s ∧
        (ppR ((n / 2 : ℕ) : ZMod n) s).fullCycleType = μ} =
      Fintype.card {s : Series n // IsNormalizedSeries s ∧ (ppRI t' s).fullCycleType = μ} := by
  obtain ⟨e, he⟩ := ppR_half_equiv_ppRI_odd hn t' ht'
  exact card_normalized_eq_of_equiv e he μ

end

end Papers.arxiv_2601_22176
