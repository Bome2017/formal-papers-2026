module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Formenti and Supreeti Kamilya,
   "The Curious Case of Reversible Elementary Second Order Cellular Automaton 115",
   arXiv:2606.13159 (v1), https://arxiv.org/abs/2606.13159v1, EPTCS 445 (2026), pp. 95-103,
   doi:10.4204/EPTCS.445.12. Original paper copyright (c) 2026 Enrico Formenti and
   Supreeti Kamilya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13159.Periodicity

/-!
# Support Bounds Along RESOCA 115 Orbits

This module formalizes the support-evolution bounds corresponding to Corollary 1
(`\label{cor:max-min-finite-cfg}`) of Enrico Formenti and Supreeti Kamilya, *The Curious Case of
Reversible Elementary Second Order Cellular Automaton 115* (`arXiv:2606.13159v1`, EPTCS 445, 2026):

- **Exact characterization of finite-support iterates (`isFinitePair_iterate_iff`)**:
  for any finite configuration pair $\vec{c}$ and $t \in \mathbb{N}$, $f^t(\vec{c})$ is a finite
  configuration pair if and only if $3 \mid t$.
- **Non-background support bounds for all $t \in \mathbb{N}$**:
  - `nonBgSupport_finite_and_nonempty`: for every nonzero finite $\vec{c}$ and
    $t \in \mathbb{N}$, `nonBgSupport t (resoca115^[t] p)` is finite and nonempty.
  - `nonBgMax_iterate_eq`: $\max_{\mathrm{nb}}(f^t(\vec{c})) = \max \vec{c}$ for all
    $t \in \mathbb{N}$.
  - `Papers.arxiv_2606_13159.nonBgMin_iterate_bounds`:
    $\min \vec{c} - 1 \le \min_{\mathrm{nb}}(f^t(\vec{c})) \le \min \vec{c} + 1$ for all
    $t \in \mathbb{N}$.
- **Direct `pairMax` and `pairMin` specialization at multiples of $3$**:
  `pairMax_iterate_mul_three` and `pairMin_iterate_mul_three_bounds`.
- **Discrepancy witnesses (`README.md#formalization-notes`)**:
  `cor_max_min_not_finite_at_one`, `cor_min_not_const_counterexample`, and
  `cor_pairMin_not_const_nonempty_counterexample` (showing that $f(\vec{c})$ has infinite
  $1$-support and that $\min f^t(\vec{c})$ oscillates within $[\min \vec{c} - 1, \min \vec{c} + 1]$
  even across multiples of $3$ on pairs whose components both have nonempty finite support).

## Main declarations

* `nonBgSupport_finite_and_nonempty`, `nonBgMax_iterate_eq`,
  `Papers.arxiv_2606_13159.nonBgMin_iterate_bounds`.
* `isFinitePair_iterate_iff`, `iterate_mul_three_ne_zero`,
  `pairMax_iterate_mul_three`, `pairMin_iterate_mul_three_bounds`.
* `cor_max_min_not_finite_at_one`, `cor_min_not_const_counterexample`,
  `Papers.arxiv_2606_13159.cor_pairMin_not_const_nonempty_counterexample`.

## Source correspondence

Corresponds to Section 4 (`\label{cor:max-min-finite-cfg}`) of
`RESOCA115-revised.tex` (`arXiv:2606.13159v1`).

## Formalization notes

Documents and repairs the statement discrepancy in Corollary 1 (`\label{cor:max-min-finite-cfg}`):
$f^t(\vec{c})$ has finite $1$-support if and only if $3 \mid t$ (`isFinitePair_iterate_iff`), and
the minimum non-background (or $3k$-step finite) coordinate is bounded in
$[\min \vec{c} - 1, \min \vec{c} + 1]$ rather than constant for $t \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2606_13159

private lemma zmod2_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- Auxiliary lemma: `Set.Ioi M` is infinite in `ℤ` for any `M : ℤ`. -/
private lemma infinite_Ioi_int (M : ℤ) : (Set.Ioi M).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ M + ((n + 1 : ℕ) : ℤ)) ?_ ?_
  · intro a b hab
    have hnat : a + 1 = b + 1 := Int.ofNat.inj (add_left_cancel hab)
    omega
  · intro n; change M < M + ((n + 1 : ℕ) : ℤ); omega

/-- Auxiliary lemma: if column `M + 1` is background for all times `s ≥ 0` and at some time `t`
column `M` also matches background, then column `M` matches background for all times `s ≥ t`. -/
private lemma column_stays_bg_of_right_bg {p : BinConfigPair} {M : ℤ}
    (hright : ∀ s : ℕ, (resoca115^[s] p).2 (M + 1) = bgBit s)
    {t : ℕ}
    (hM1 : (resoca115^[t] p).1 M = bgFstBit t)
    (hM2 : (resoca115^[t] p).2 M = bgBit t) :
    ∀ k : ℕ, (resoca115^[t + k] p).1 M = bgFstBit (t + k) ∧
      (resoca115^[t + k] p).2 M = bgBit (t + k) := by
  intro k
  induction k with
  | zero => simpa using And.intro hM1 hM2
  | succ k ih =>
    have hadd : t + (k + 1) = (t + k) + 1 := by omega
    rw [hadd]
    have hfst : (resoca115^[t + k + 1] p).1 M = bgFstBit (t + k + 1) := by
      rw [resoca115_iterate_succ_fst, bgFstBit_succ]
      exact ih.2
    refine ⟨hfst, ?_⟩
    rw [Function.iterate_succ_apply', resoca115_snd_apply, ih.1, ih.2, hright (t + k)]
    have hmod : (t + k) % 3 = 0 ∨ (t + k) % 3 = 1 ∨ (t + k) % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have h1' : (t + k + 1) % 3 = 1 := by omega
      simp [bgFstBit_def, h0, h1']
    · have h2' : (t + k + 1) % 3 = 2 := by omega
      simp [bgFstBit_def, h1, h2']
    · have h0' : (t + k + 1) % 3 = 0 := by omega
      have hb : bgFstBit (t + k) = 1 := by simp [bgFstBit_def, h2]
      have hc : bgBit (t + k) = 0 := bgBit_of_mod_three_eq_two h2
      have hd : bgBit (t + k + 1) = 0 := bgBit_of_mod_three_eq_zero h0'
      rw [hb, hc, hd, rule115_x00]
      decide

/-- Specialization of `finite_pair_confined` to `pairMin` and `pairMax` of a nonzero finite pair. -/
private lemma pair_confined_outside {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    ∀ t : ℕ, ∀ i : ℤ, (i < pairMin p hfin hne - 1 ∨ pairMax p hfin hne < i) →
      (resoca115^[t] p).1 i = bgFstBit t ∧ (resoca115^[t] p).2 i = bgBit t :=
  finite_pair_confined (fun _ hi ↦ eq_zero_of_lt_pairMin hfin hne hi)
    (fun _ hi ↦ eq_zero_of_pairMax_lt hfin hne hi)

/-- Auxiliary lemma: `pairMax p hfin hne` belongs to `nonBgSupport t (resoca115^[t] p)` at every
time step `t ∈ ℕ`. -/
private lemma pairMax_mem_nonBgSupport {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) (t : ℕ) :
    pairMax p hfin hne ∈ nonBgSupport t (resoca115^[t] p) := by
  let M := pairMax p hfin hne
  have hconf := pair_confined_outside hfin hne
  by_contra hnot
  simp only [mem_nonBgSupport, not_or, not_ne_iff] at hnot
  have hstay := column_stays_bg_of_right_bg
    (fun s ↦ (hconf s (M + 1) (Or.inr (by omega))).2) hnot.1 hnot.2
  rcases finite_pair_periodic hfin with ⟨per, hper_pos, hper_fix⟩
  have hret := hstay ((t + 1) * per - t)
  have hsum : t + ((t + 1) * per - t) = (t + 1) * per := by
    have : t ≤ (t + 1) * per := by nlinarith
    omega
  rw [hsum, (Function.IsPeriodicPt.const_mul hper_fix (t + 1)).eq] at hret
  have hdvd3 : 3 ∣ per :=
    dvd_trans (period_ge_three_and_three_dvd hfin).2 hper_fix.minimalPeriod_dvd
  have hmod0 : ((t + 1) * per) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd3 (t + 1))
  simp only [bgFstBit_def, bgBit_def, hmod0, zero_ne_one, ↓reduceIte] at hret
  have hM0 := pairMax_mem p hfin hne
  rw [mem_pairSupport] at hM0
  rcases hM0 with h1 | h2
  · rw [hret.1] at h1; exact absurd h1 (by decide)
  · rw [hret.2] at h2; exact absurd h2 (by decide)

/-- For any nonzero finite configuration pair `p`, at every time `t ∈ ℕ` the non-background support
`nonBgSupport t (resoca115^[t] p)` is finite, nonempty, and contains `pairMax p hfin hne`. -/
theorem nonBgSupport_finite_and_nonempty {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) (t : ℕ) :
    (nonBgSupport t (resoca115^[t] p)).Finite ∧
    (nonBgSupport t (resoca115^[t] p)).Nonempty := by
  have hconf := pair_confined_outside hfin hne
  have hsub : nonBgSupport t (resoca115^[t] p) ⊆
      (Finset.Icc (pairMin p hfin hne - 1) (pairMax p hfin hne) : Set ℤ) := by
    intro i hi
    by_contra hnot
    simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hnot
    have hbg := hconf t i hnot
    simp only [mem_nonBgSupport] at hi
    exact hi.elim (fun h1 ↦ h1 hbg.1) (fun h2 ↦ h2 hbg.2)
  exact ⟨(Finset.finite_toSet _).subset hsub,
    ⟨pairMax p hfin hne, pairMax_mem_nonBgSupport hfin hne t⟩⟩

/-- For any nonzero finite configuration pair `p` and every $t \in \mathbb{N}$, the maximum
non-background coordinate is invariant along the orbit:
`nonBgMax t (resoca115^[t] p) ... = pairMax p hfin hne` (coinciding with `pairMax` of the
$t$-th iterate whenever $3 \mid t$). -/
theorem nonBgMax_iterate_eq {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) (t : ℕ) :
    nonBgMax t (resoca115^[t] p)
      (nonBgSupport_finite_and_nonempty hfin hne t).1
      (nonBgSupport_finite_and_nonempty hfin hne t).2 =
    pairMax p hfin hne := by
  have hconf := pair_confined_outside hfin hne
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmem := nonBgMax_mem t (resoca115^[t] p)
      (nonBgSupport_finite_and_nonempty hfin hne t).1
      (nonBgSupport_finite_and_nonempty hfin hne t).2
    have hbg := hconf t _ (Or.inr hgt)
    simp only [mem_nonBgSupport] at hmem
    exact hmem.elim (fun h1 ↦ h1 hbg.1) (fun h2 ↦ h2 hbg.2)
  · exact le_nonBgMax _ _ (pairMax_mem_nonBgSupport hfin hne t)

/-- Auxiliary bound from any time `T ≡ 0 (mod 3)`: if `(resoca115^[T] p)` vanishes strictly below
`L`, then `L - 1 ≤ pairMin p`. -/
private lemma sub_one_le_pairMin_of_zero_lt_at_mul3 {p : BinConfigPair}
    (hfin : IsFinitePair p) (hne : p ≠ (zeroConfig, zeroConfig))
    {T : ℕ} (hT3 : T % 3 = 0) {L : ℤ}
    (hL : ∀ i : ℤ, i < L → (resoca115^[T] p).1 i = 0 ∧ (resoca115^[T] p).2 i = 0) :
    L - 1 ≤ pairMin p hfin hne := by
  have hconf := pair_confined_outside hfin hne
  have hT_right : ∀ i : ℤ, pairMax p hfin hne < i →
      (resoca115^[T] p).1 i = 0 ∧ (resoca115^[T] p).2 i = 0 := by
    intro i hi
    have h := hconf T i (Or.inr hi)
    simp only [bgFstBit_def, bgBit_def, hT3] at h
    simpa using h
  have hconfT := finite_pair_confined (p := resoca115^[T] p) (m := L)
    (M := pairMax p hfin hne) hL hT_right
  rcases finite_pair_periodic hfin with ⟨per, hper_pos, hper_fix⟩
  have hdvd3 : 3 ∣ per :=
    dvd_trans (period_ge_three_and_three_dvd hfin).2 hper_fix.minimalPeriod_dvd
  let s : ℕ := (T + 1) * per - T
  have hs_eq : s + T = (T + 1) * per := by
    have : T ≤ (T + 1) * per := by nlinarith
    omega
  have hmod_s : s % 3 = 0 := by
    have hmul : ((T + 1) * per) % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd3 (T + 1))
    omega
  by_contra hlt
  push Not at hlt
  have hm_bg := hconfT s (pairMin p hfin hne) (Or.inl hlt)
  rw [← Function.iterate_add_apply, hs_eq,
    (Function.IsPeriodicPt.const_mul hper_fix (T + 1)).eq] at hm_bg
  simp only [bgFstBit_def, bgBit_def, hmod_s, zero_ne_one, ↓reduceIte] at hm_bg
  have hm0 := pairMin_mem p hfin hne
  rw [mem_pairSupport] at hm0
  rcases hm0 with h1 | h2
  · rw [hm_bg.1] at h1; exact absurd h1 (by decide)
  · rw [hm_bg.2] at h2; exact absurd h2 (by decide)

/-- Auxiliary bound for the `t % 3 = 1` case of `nonBgMin_iterate_bounds`. -/
private lemma nonBgMin_le_add_one_of_mod_three_eq_one {p : BinConfigPair}
    (hfin : IsFinitePair p) (hne : p ≠ (zeroConfig, zeroConfig))
    {t : ℕ} (ht1 : t % 3 = 1) {mt : ℤ}
    (hlt_mt : ∀ i : ℤ, i < mt →
      (resoca115^[t] p).1 i = bgFstBit t ∧ (resoca115^[t] p).2 i = bgBit t) :
    mt ≤ pairMin p hfin hne + 1 := by
  let m := pairMin p hfin hne
  have ht2_0 : (t + 2) % 3 = 0 := by omega
  have h1_bg : ∀ i : ℤ, i < mt →
      (resoca115^[t] p).1 i = 0 ∧ (resoca115^[t] p).2 i = 1 := by
    intro i hi
    have h := hlt_mt i hi
    simp only [bgFstBit_def, bgBit_def, ht1] at h
    simpa using h
  have htp1_le2 : ∀ i : ℤ, i ≤ mt - 2 →
      (resoca115^[t + 1] p).1 i = 1 ∧ (resoca115^[t + 1] p).2 i = 0 := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rw [resoca115_iterate_succ_fst]; exact (h1_bg i (by omega)).2
    · rw [Function.iterate_succ_apply', resoca115_snd_apply,
        (h1_bg i (by omega)).1, (h1_bg (i - 1) (by omega)).2,
        (h1_bg i (by omega)).2, (h1_bg (i + 1) (by omega)).2, rule115_x11, zero_add]
  have htp2_le2 : ∀ i : ℤ, i ≤ mt - 2 →
      (resoca115^[t + 2] p).1 i = 0 ∧ (resoca115^[t + 2] p).2 i = 0 := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rw [resoca115_iterate_succ_fst]; exact (htp1_le2 i hi).2
    · rw [Function.iterate_succ_apply', resoca115_snd_apply,
        (htp1_le2 i hi).1, (htp1_le2 (i - 1) (by omega)).2, (htp1_le2 i hi).2, rule115_00x]
      decide
  rcases zmod2_zero_or_one' ((resoca115^[t] p).2 mt) with hmt0 | hmt1
  · have htp1_neg1 : (resoca115^[t + 1] p).1 (mt - 1) = 1 ∧
        (resoca115^[t + 1] p).2 (mt - 1) = 1 := by
      refine ⟨?_, ?_⟩
      · rw [resoca115_iterate_succ_fst]; exact (h1_bg (mt - 1) (by omega)).2
      · rw [Function.iterate_succ_apply', resoca115_snd_apply,
          (h1_bg (mt - 1) (by omega)).1, (h1_bg (mt - 1 - 1) (by omega)).2,
          (h1_bg (mt - 1) (by omega)).2, show mt - 1 + 1 = mt by omega, hmt0, zero_add]
        decide
    have htp2_neg1 : (resoca115^[t + 2] p).1 (mt - 1) = 1 ∧
        (resoca115^[t + 2] p).2 (mt - 1) = 1 := by
      refine ⟨?_, ?_⟩
      · rw [resoca115_iterate_succ_fst]; exact htp1_neg1.2
      · rw [Function.iterate_succ_apply', resoca115_snd_apply,
          htp1_neg1.1, (htp1_le2 (mt - 1 - 1) (by omega)).2, htp1_neg1.2,
          rule115_01x, add_zero]
    let q := shiftPair (mt - 1) (resoca115^[t + 2] p)
    have hL3 := lemma_periodicity_3 (b := q.1) (c := q.2)
      (fun j hj ↦ by
        simp only [q, shiftPair_fst, shiftConfig_apply]
        exact (htp2_le2 _ (by omega)).1)
      (fun j hj ↦ by
        simp only [q, shiftPair_snd, shiftConfig_apply]
        exact (htp2_le2 _ (by omega)).2)
      (by simp only [q, shiftPair_fst, shiftConfig_apply, zero_add]; exact htp2_neg1.1)
      (by simp only [q, shiftPair_snd, shiftConfig_apply, zero_add]; exact htp2_neg1.2)
    have hq_eta : (q.1, q.2) = q := rfl
    rcases finite_pair_periodic hfin with ⟨per, hper_pos, hper_fix⟩
    have hdvd3 : 3 ∣ per :=
      dvd_trans (period_ge_three_and_three_dvd hfin).2 hper_fix.minimalPeriod_dvd
    let s : ℕ := (t + 3) * per - (t + 2)
    have hs_eq : s + (t + 2) = (t + 3) * per := by
      have : t + 2 ≤ (t + 3) * per := by nlinarith
      omega
    have hs_pos : 1 ≤ s := by
      have : t + 2 < (t + 3) * per := by nlinarith
      omega
    have hmod_s : s % 3 = 0 := by
      have hmul : ((t + 3) * per) % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd3 (t + 3))
      omega
    have hmod_s1 : (s - 1) % 3 = 2 := by omega
    by_contra hlt
    push Not at hlt
    have hk : 1 ≤ (mt - 1 - m).toNat := by omega
    have hm2 : p.2 m = 0 := by
      have h := hL3.1 s (mt - 1 - m).toNat hk
      rw [hq_eta] at h
      have hsh := resoca115_iterate_shiftPair s (mt - 1) (resoca115^[t + 2] p)
      dsimp only [q] at h
      rw [hsh, shiftPair_snd, shiftConfig_apply,
        ← Function.iterate_add_apply, hs_eq,
        (Function.IsPeriodicPt.const_mul hper_fix (t + 3)).eq,
        bgBit_of_mod_three_eq_zero hmod_s] at h
      have heq : -(((mt - 1 - m).toNat : ℕ) : ℤ) + (mt - 1) = m := by omega
      rwa [heq] at h
    have hm1 : p.1 m = 0 := by
      have h := hL3.1 (s - 1) (mt - 1 - m).toNat hk
      rw [hq_eta] at h
      have hsh := resoca115_iterate_shiftPair (s - 1) (mt - 1) (resoca115^[t + 2] p)
      dsimp only [q] at h
      rw [hsh, shiftPair_snd, shiftConfig_apply,
        ← resoca115_iterate_succ_fst, show s - 1 + 1 = s by omega,
        ← Function.iterate_add_apply, hs_eq,
        (Function.IsPeriodicPt.const_mul hper_fix (t + 3)).eq,
        bgBit_of_mod_three_eq_two hmod_s1] at h
      have heq : -(((mt - 1 - m).toNat : ℕ) : ℤ) + (mt - 1) = m := by omega
      rwa [heq] at h
    have hm0 := pairMin_mem p hfin hne
    rw [mem_pairSupport] at hm0
    change p.1 m = 1 ∨ p.2 m = 1 at hm0
    rcases hm0 with h1 | h2
    · rw [hm1] at h1; exact absurd h1 (by decide)
    · rw [hm2] at h2; exact absurd h2 (by decide)
  · have htp1_neg1 : (resoca115^[t + 1] p).1 (mt - 1) = 1 ∧
        (resoca115^[t + 1] p).2 (mt - 1) = 0 := by
      refine ⟨?_, ?_⟩
      · rw [resoca115_iterate_succ_fst]; exact (h1_bg (mt - 1) (by omega)).2
      · rw [Function.iterate_succ_apply', resoca115_snd_apply,
          (h1_bg (mt - 1) (by omega)).1, (h1_bg (mt - 1 - 1) (by omega)).2,
          (h1_bg (mt - 1) (by omega)).2, show mt - 1 + 1 = mt by omega, hmt1,
          rule115_x11, zero_add]
    have htp2_lt : ∀ i : ℤ, i < mt →
        (resoca115^[t + 2] p).1 i = 0 ∧ (resoca115^[t + 2] p).2 i = 0 := by
      intro i hi
      by_cases hi2 : i ≤ mt - 2
      · exact htp2_le2 i hi2
      · have hi_eq : i = mt - 1 := by omega
        subst hi_eq
        refine ⟨?_, ?_⟩
        · rw [resoca115_iterate_succ_fst]; exact htp1_neg1.2
        · rw [Function.iterate_succ_apply', resoca115_snd_apply,
            htp1_neg1.1, (htp1_le2 (mt - 1 - 1) (by omega)).2, htp1_neg1.2, rule115_00x]
          decide
    have := sub_one_le_pairMin_of_zero_lt_at_mul3 hfin hne ht2_0 htp2_lt
    omega

/-- For any nonzero finite configuration pair `p` and every $t \in \mathbb{N}$, the minimum
non-background coordinate stays within distance $1$ of $\min \vec{c}$:
$\min \vec{c} - 1 \le \min_{\mathrm{nb}}(f^t(\vec{c})) \le \min \vec{c} + 1$. -/
theorem nonBgMin_iterate_bounds {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) (t : ℕ) :
    pairMin p hfin hne - 1 ≤
      nonBgMin t (resoca115^[t] p)
        (nonBgSupport_finite_and_nonempty hfin hne t).1
        (nonBgSupport_finite_and_nonempty hfin hne t).2 ∧
    nonBgMin t (resoca115^[t] p)
        (nonBgSupport_finite_and_nonempty hfin hne t).1
        (nonBgSupport_finite_and_nonempty hfin hne t).2 ≤
      pairMin p hfin hne + 1 := by
  let m := pairMin p hfin hne
  let mt := nonBgMin t (resoca115^[t] p)
    (nonBgSupport_finite_and_nonempty hfin hne t).1
    (nonBgSupport_finite_and_nonempty hfin hne t).2
  have hconf := pair_confined_outside hfin hne
  have hlower : m - 1 ≤ mt := by
    by_contra hlt
    push Not at hlt
    have hmem := nonBgMin_mem t (resoca115^[t] p)
      (nonBgSupport_finite_and_nonempty hfin hne t).1
      (nonBgSupport_finite_and_nonempty hfin hne t).2
    have hbg := hconf t mt (Or.inl hlt)
    simp only [mem_nonBgSupport] at hmem
    rcases hmem with h1 | h2
    · exact h1 hbg.1
    · exact h2 hbg.2
  have hlt_mt : ∀ i : ℤ, i < mt →
      (resoca115^[t] p).1 i = bgFstBit t ∧ (resoca115^[t] p).2 i = bgBit t := by
    intro i hi
    by_contra hnot
    push Not at hnot
    have hmem : i ∈ nonBgSupport t (resoca115^[t] p) := by
      simp only [mem_nonBgSupport]
      by_cases h1 : (resoca115^[t] p).1 i = bgFstBit t
      · exact Or.inr (hnot h1)
      · exact Or.inl h1
    have hle := nonBgMin_le (nonBgSupport_finite_and_nonempty hfin hne t).1
      (nonBgSupport_finite_and_nonempty hfin hne t).2 hmem
    omega
  have hupper : mt ≤ m + 1 := by
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with ht0 | ht1 | ht2
    · have hL : ∀ i : ℤ, i < mt →
          (resoca115^[t] p).1 i = 0 ∧ (resoca115^[t] p).2 i = 0 := by
        intro i hi
        have h := hlt_mt i hi
        simp only [bgFstBit_def, bgBit_def, ht0] at h
        simpa using h
      have := sub_one_le_pairMin_of_zero_lt_at_mul3 hfin hne ht0 hL
      omega
    · exact nonBgMin_le_add_one_of_mod_three_eq_one hfin hne ht1 hlt_mt
    · have ht1_0 : (t + 1) % 3 = 0 := by omega
      have h2_bg : ∀ i : ℤ, i < mt →
          (resoca115^[t] p).1 i = 1 ∧ (resoca115^[t] p).2 i = 0 := by
        intro i hi
        have h := hlt_mt i hi
        simp only [bgFstBit_def, bgBit_def, ht2] at h
        simpa using h
      have htp1_lt : ∀ i : ℤ, i < mt →
          (resoca115^[t + 1] p).1 i = 0 ∧ (resoca115^[t + 1] p).2 i = 0 := by
        intro i hi
        refine ⟨?_, ?_⟩
        · rw [resoca115_iterate_succ_fst]; exact (h2_bg i hi).2
        · rw [Function.iterate_succ_apply', resoca115_snd_apply,
            (h2_bg i hi).1, (h2_bg (i - 1) (by omega)).2, (h2_bg i hi).2, rule115_00x]
          decide
      have := sub_one_le_pairMin_of_zero_lt_at_mul3 hfin hne ht1_0 htp1_lt
      omega
  exact ⟨hlower, hupper⟩

/-- Counterexample showing that $f(\vec{c})$ is not finite for the finite configuration
$(\underline{u}, \underline{u})$, because its second component takes value $1$ on all $i > 0$. -/
theorem cor_max_min_not_finite_at_one :
    IsFinitePair (unitConfig, unitConfig) ∧
    ¬ IsFinitePair (resoca115 (unitConfig, unitConfig)) := by
  refine ⟨⟨isFiniteConfig_unit, isFiniteConfig_unit⟩, ?_⟩
  intro hfin
  have hpos : ∀ i : ℤ, 0 < i → (resoca115 (unitConfig, unitConfig)).2 i = 1 := by
    intro i hi
    change unitConfig i + rule115 (unitConfig (i - 1)) (unitConfig i) (unitConfig (i + 1)) = 1
    rw [unitConfig_of_ne_zero (by omega : i ≠ 0),
      unitConfig_of_ne_zero (by omega : i + 1 ≠ 0),
      rule115_x00, zero_add]
  have hsub : Set.Ioi (0 : ℤ) ⊆ configSupport (resoca115 (unitConfig, unitConfig)).2 :=
    fun i hi ↦ hpos i hi
  exact infinite_Ioi_int 0 (hfin.2.subset hsub)

/-- Auxiliary evaluation of `(resoca115^[8] (zeroConfig, unitConfig)).2 (-1) = 0` and
`(resoca115^[9] (zeroConfig, unitConfig)).2 (-1) = 0`. -/
private lemma zero_unit_iter_eight_nine_neg_one :
    (resoca115^[8] (zeroConfig, unitConfig)).2 (-1) = 0 ∧
    (resoca115^[9] (zeroConfig, unitConfig)).2 (-1) = 0 := by
  have hL1 := lemma_periodicity_1 (b := zeroConfig) (c := unitConfig)
    (fun _ _ ↦ zeroConfig_apply _) (fun i hi ↦ unitConfig_of_ne_zero (by omega)) unitConfig_zero
  have hL2 := lemma_periodicity_2 (b := zeroConfig) (c := unitConfig)
    (fun j hj ↦ zeroConfig_apply _) (fun j hj ↦ unitConfig_of_ne_zero (by omega))
  have hd2_0 : (resoca115^[2] (zeroConfig, unitConfig)).2 0 = 0 := by decide
  have hd3_m1 : (resoca115^[3] (zeroConfig, unitConfig)).2 (-1) = 1 := by decide
  have hd3_0 : (resoca115^[3] (zeroConfig, unitConfig)).2 0 = 1 := by decide
  have hd4_m1 : (resoca115^[4] (zeroConfig, unitConfig)).2 (-1) = 1 := by
    have h := hL1.2 4 (by omega)
    simp only [show (4 : ℕ) % 3 = 1 by omega, one_ne_zero, ↓reduceIte] at h
    exact h
  have hd4_0 : (resoca115^[4] (zeroConfig, unitConfig)).2 0 = 1 := by
    rw [resoca115_iterate_add_two_snd 2, hd2_0, show (0 : ℤ) - 1 = -1 by omega,
      show (0 : ℤ) + 1 = 1 by omega, hd3_m1, hd3_0, hL2 3]
    decide
  have hd5_m1 : (resoca115^[5] (zeroConfig, unitConfig)).2 (-1) = 1 := by
    have h := hL1.2 5 (by omega)
    simp only [show (5 : ℕ) % 3 = 2 by omega, show (5 : ℕ) - 1 = 4 by omega,
      show (5 : ℕ) - 2 = 3 by omega, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h
    rw [h, hd4_0, hd3_m1]
    decide
  have hd5_0 : (resoca115^[5] (zeroConfig, unitConfig)).2 0 = 1 := by
    rw [resoca115_iterate_add_two_snd 3, hd3_0, show (0 : ℤ) - 1 = -1 by omega,
      show (0 : ℤ) + 1 = 1 by omega, hd4_m1, hd4_0, hL2 4]
    decide
  have hd6_m1 : (resoca115^[6] (zeroConfig, unitConfig)).2 (-1) = 1 := by
    have h := hL1.2 6 (by omega)
    simp only [show (6 : ℕ) % 3 = 0 by omega, show (6 : ℕ) - 1 = 5 by omega, ↓reduceIte] at h
    rw [h, hd5_m1]
  have hd6_0 : (resoca115^[6] (zeroConfig, unitConfig)).2 0 = 0 := by
    rw [resoca115_iterate_add_two_snd 4, hd4_0, show (0 : ℤ) - 1 = -1 by omega,
      show (0 : ℤ) + 1 = 1 by omega, hd5_m1, hd5_0, hL2 5]
    decide
  have hd7_0 : (resoca115^[7] (zeroConfig, unitConfig)).2 0 = 0 := by
    rw [resoca115_iterate_add_two_snd 5, hd5_0, show (0 : ℤ) - 1 = -1 by omega,
      show (0 : ℤ) + 1 = 1 by omega, hd6_m1, hd6_0, hL2 6]
    decide
  have hd8_m1 : (resoca115^[8] (zeroConfig, unitConfig)).2 (-1) = 0 := by
    have h := hL1.2 8 (by omega)
    simp only [show (8 : ℕ) % 3 = 2 by omega, show (8 : ℕ) - 1 = 7 by omega,
      show (8 : ℕ) - 2 = 6 by omega, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h
    rw [h, hd7_0, hd6_m1]
    decide
  have hd9_m1 : (resoca115^[9] (zeroConfig, unitConfig)).2 (-1) = 0 := by
    have h := hL1.2 9 (by omega)
    simp only [show (9 : ℕ) % 3 = 0 by omega, show (9 : ℕ) - 1 = 8 by omega, ↓reduceIte] at h
    rw [h, hd8_m1]
  exact ⟨hd8_m1, hd9_m1⟩

/-- Counterexample showing that even under the non-background interpretation (and even restricted
to finite-support multiples of $3$), $\min_{\mathrm{nb}}(f^t(\vec{c}))$ is not constant for
$t \ge 1$: for $\vec{c} = (\underline{0}, \underline{u})$, the minimum non-background coordinate
is $0$ at $t = 1$, drops to $-1$ at $t = 3$, and returns to $0$ at $t = 9$ (both $f^3(\vec{c})$
and $f^9(\vec{c})$ being finite configurations). -/
theorem cor_min_not_const_counterexample :
    ∃ p : BinConfigPair, ∃ hfin : IsFinitePair p, ∃ hne : p ≠ (zeroConfig, zeroConfig),
      nonBgMin 1 (resoca115^[1] p)
        (nonBgSupport_finite_and_nonempty hfin hne 1).1
        (nonBgSupport_finite_and_nonempty hfin hne 1).2 ≠
      nonBgMin 3 (resoca115^[3] p)
        (nonBgSupport_finite_and_nonempty hfin hne 3).1
        (nonBgSupport_finite_and_nonempty hfin hne 3).2 ∧
      nonBgMin 3 (resoca115^[3] p)
        (nonBgSupport_finite_and_nonempty hfin hne 3).1
        (nonBgSupport_finite_and_nonempty hfin hne 3).2 ≠
      nonBgMin 9 (resoca115^[9] p)
        (nonBgSupport_finite_and_nonempty hfin hne 9).1
        (nonBgSupport_finite_and_nonempty hfin hne 9).2 := by
  have hfin : IsFinitePair (zeroConfig, unitConfig) := ⟨isFiniteConfig_zero, isFiniteConfig_unit⟩
  have hne : (zeroConfig, unitConfig) ≠ (zeroConfig, zeroConfig) := by
    intro h
    have h0 := congrArg (fun q : BinConfigPair ↦ q.2 0) h
    simp at h0
  have hmem3 : (-1 : ℤ) ∈ nonBgSupport 3 (resoca115^[3] (zeroConfig, unitConfig)) := by
    have hval : (resoca115^[3] (zeroConfig, unitConfig)).2 (-1) = 1 := by decide
    simp only [mem_nonBgSupport, bgFstBit_def, bgBit_def]
    right
    rw [hval]
    decide
  have hmin3_le : nonBgMin 3 (resoca115^[3] (zeroConfig, unitConfig))
      (nonBgSupport_finite_and_nonempty hfin hne 3).1
      (nonBgSupport_finite_and_nonempty hfin hne 3).2 ≤ -1 :=
    nonBgMin_le _ _ hmem3
  refine ⟨(zeroConfig, unitConfig), hfin, hne, ?_, ?_⟩
  · let m1 := nonBgMin 1 (resoca115^[1] (zeroConfig, unitConfig))
      (nonBgSupport_finite_and_nonempty hfin hne 1).1
      (nonBgSupport_finite_and_nonempty hfin hne 1).2
    have hmin1_ge : 0 ≤ m1 := by
      by_contra hlt
      push Not at hlt
      have hmem : m1 ∈ nonBgSupport 1 (resoca115^[1] (zeroConfig, unitConfig)) :=
        nonBgMin_mem 1 (resoca115^[1] (zeroConfig, unitConfig))
          (nonBgSupport_finite_and_nonempty hfin hne 1).1
          (nonBgSupport_finite_and_nonempty hfin hne 1).2
      rw [mem_nonBgSupport, Function.iterate_one] at hmem
      have hbg1 : bgFstBit 1 = 0 := rfl
      have hbg2 : bgBit 1 = 1 := rfl
      rw [hbg1, hbg2] at hmem
      rcases hmem with h1 | h2
      · apply h1; exact unitConfig_of_ne_zero (by omega)
      · apply h2
        simp only [resoca115_snd_apply, zeroConfig_apply, zero_add]
        rw [unitConfig_of_ne_zero (by omega : m1 - 1 ≠ 0),
          unitConfig_of_ne_zero (by omega : m1 ≠ 0), rule115_00x]
    change m1 ≠ _
    omega
  · have hconf := finite_pair_confined (p := (zeroConfig, unitConfig)) (m := 0) (M := 0)
      (fun i hi ↦ ⟨rfl, unitConfig_of_ne_zero (by omega)⟩)
      (fun i hi ↦ ⟨rfl, unitConfig_of_ne_zero (by omega)⟩)
    obtain ⟨hd8_m1, hd9_m1⟩ := zero_unit_iter_eight_nine_neg_one
    have hfst9_m1 : (resoca115^[9] (zeroConfig, unitConfig)).1 (-1) = 0 := by
      have h : (resoca115^[8 + 1] (zeroConfig, unitConfig)).1 (-1) =
          (resoca115^[8] (zeroConfig, unitConfig)).2 (-1) :=
        congrFun (resoca115_iterate_succ_fst 8 (zeroConfig, unitConfig)) (-1)
      exact h.trans hd8_m1
    have hnot_neg : ∀ i : ℤ, i < 0 →
        i ∉ nonBgSupport 9 (resoca115^[9] (zeroConfig, unitConfig)) := by
      intro i hi hmem
      rw [mem_nonBgSupport] at hmem
      by_cases hi1 : i = -1
      · subst hi1
        have hbg1 : bgFstBit 9 = 0 := rfl
        have hbg2 : bgBit 9 = 0 := rfl
        rcases hmem with h | h
        · exact h (hfst9_m1.trans hbg1.symm)
        · exact h (hd9_m1.trans hbg2.symm)
      · have hbg := hconf 9 i (Or.inl (by omega))
        rcases hmem with h | h
        · exact h hbg.1
        · exact h hbg.2
    have hmin9_ge : 0 ≤ nonBgMin 9 (resoca115^[9] (zeroConfig, unitConfig))
        (nonBgSupport_finite_and_nonempty hfin hne 9).1
        (nonBgSupport_finite_and_nonempty hfin hne 9).2 := by
      by_contra hlt
      push Not at hlt
      exact hnot_neg _ hlt (nonBgMin_mem 9 (resoca115^[9] (zeroConfig, unitConfig))
        (nonBgSupport_finite_and_nonempty hfin hne 9).1
        (nonBgSupport_finite_and_nonempty hfin hne 9).2)
    exact ne_of_lt (lt_of_le_of_lt hmin3_le (lt_of_lt_of_le (by omega : (-1 : ℤ) < 0) hmin9_ge))

/-- For any finite configuration pair `p` and any `t ∈ ℕ`, `resoca115^[t] p` is a finite
configuration pair if and only if `3 ∣ t`. -/
theorem isFinitePair_iterate_iff {p : BinConfigPair} (hfin : IsFinitePair p) (t : ℕ) :
    IsFinitePair (resoca115^[t] p) ↔ 3 ∣ t := by
  constructor
  · intro hfin_t
    by_contra hnot3
    have hexM : ∃ M : ℤ, ∀ i : ℤ, M < i →
        (resoca115^[t] p).1 i = bgFstBit t ∧ (resoca115^[t] p).2 i = bgBit t := by
      by_cases hp0 : p = (zeroConfig, zeroConfig)
      · refine ⟨0, fun i _ ↦ ?_⟩
        rw [hp0, resoca115_iterate_zero]
        exact ⟨rfl, rfl⟩
      · exact ⟨pairMax p hfin hp0, fun i hi ↦ pair_confined_outside hfin hp0 t i (Or.inr hi)⟩
    rcases hexM with ⟨M, hM⟩
    have hmod : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with ht1 | ht2
    · have hsub : Set.Ioi M ⊆ configSupport (resoca115^[t] p).2 := by
        intro i hi
        rw [mem_configSupport, (hM i hi).2, bgBit_of_mod_three_eq_one ht1]
      exact infinite_Ioi_int M (hfin_t.2.subset hsub)
    · have hsub : Set.Ioi M ⊆ configSupport (resoca115^[t] p).1 := by
        intro i hi
        rw [mem_configSupport, (hM i hi).1]
        simp [bgFstBit_def, ht2]
      exact infinite_Ioi_int M (hfin_t.1.subset hsub)
  · intro hdvd3
    have ht0 : t % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd3
    by_cases hp0 : p = (zeroConfig, zeroConfig)
    · subst hp0
      rw [resoca115_iterate_zero]
      have hbg0 : bgPair t = (zeroConfig, zeroConfig) := by
        ext i <;> simp [bgPair_def, bgFstBit_def, ht0]
      rw [hbg0]
      exact ⟨isFiniteConfig_zero, isFiniteConfig_zero⟩
    · rw [isFinitePair_iff_pairSupport_finite, ← nonBgSupport_eq_pairSupport ht0]
      exact (nonBgSupport_finite_and_nonempty hfin hp0 t).1

/-- At multiples of $3$, `resoca115^[3 * k]` preserves nonzeroness of configuration pairs. -/
theorem iterate_mul_three_ne_zero {p : BinConfigPair} (hne : p ≠ (zeroConfig, zeroConfig))
    (k : ℕ) : resoca115^[3 * k] p ≠ (zeroConfig, zeroConfig) := by
  intro h
  apply hne
  apply resoca115_injective.iterate (3 * k)
  rw [h, resoca115_iterate_zero]
  ext i <;> simp [bgPair_def, bgFstBit_def]

/-- At every multiple of $3$, `pairMax` of `resoca115^[3 * k] p` equals `pairMax p`. -/
theorem pairMax_iterate_mul_three {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) (k : ℕ) :
    pairMax (resoca115^[3 * k] p)
      ((isFinitePair_iterate_iff hfin (3 * k)).mpr ⟨k, rfl⟩)
      (iterate_mul_three_ne_zero hne k) =
    pairMax p hfin hne := by
  have ht0 : (3 * k) % 3 = 0 := by omega
  have heq_supp := nonBgSupport_eq_pairSupport ht0 (resoca115^[3 * k] p)
  rw [← nonBgMax_iterate_eq hfin hne (3 * k)]
  apply le_antisymm
  · apply le_nonBgMax
    rw [heq_supp]
    exact pairMax_mem _ _ _
  · apply le_pairMax
    rw [← heq_supp]
    exact nonBgMax_mem _ _ _ _

/-- At every multiple of $3$, `pairMin` of `resoca115^[3 * k] p` lies in
`[pairMin p - 1, pairMin p + 1]`. -/
theorem pairMin_iterate_mul_three_bounds {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) (k : ℕ) :
    pairMin p hfin hne - 1 ≤
      pairMin (resoca115^[3 * k] p)
        ((isFinitePair_iterate_iff hfin (3 * k)).mpr ⟨k, rfl⟩)
        (iterate_mul_three_ne_zero hne k) ∧
    pairMin (resoca115^[3 * k] p)
        ((isFinitePair_iterate_iff hfin (3 * k)).mpr ⟨k, rfl⟩)
        (iterate_mul_three_ne_zero hne k) ≤
      pairMin p hfin hne + 1 := by
  have ht0 : (3 * k) % 3 = 0 := by omega
  have heq_supp := nonBgSupport_eq_pairSupport ht0 (resoca115^[3 * k] p)
  have heq_min :
      pairMin (resoca115^[3 * k] p)
        ((isFinitePair_iterate_iff hfin (3 * k)).mpr ⟨k, rfl⟩)
        (iterate_mul_three_ne_zero hne k) =
      nonBgMin (3 * k) (resoca115^[3 * k] p)
        (nonBgSupport_finite_and_nonempty hfin hne (3 * k)).1
        (nonBgSupport_finite_and_nonempty hfin hne (3 * k)).2 := by
    apply le_antisymm
    · apply pairMin_le
      rw [← heq_supp]
      exact nonBgMin_mem _ _ _ _
    · apply nonBgMin_le
      rw [heq_supp]
      exact pairMin_mem _ _ _
  rw [heq_min]
  exact nonBgMin_iterate_bounds hfin hne (3 * k)

/-- Lightcone congruence for `resoca115`: if `p₁` and `p₂` agree on `[i - t, i + t]`, then
`resoca115^[t] p₁` and `resoca115^[t] p₂` agree at `i`. -/
private lemma resoca115_iterate_congr_window {p₁ p₂ : BinConfigPair} (t : ℕ) :
    ∀ i : ℤ, (∀ j : ℤ, i - (t : ℤ) ≤ j → j ≤ i + (t : ℤ) → p₁.1 j = p₂.1 j ∧ p₁.2 j = p₂.2 j) →
      (resoca115^[t] p₁).1 i = (resoca115^[t] p₂).1 i ∧
      (resoca115^[t] p₁).2 i = (resoca115^[t] p₂).2 i := by
  induction t with
  | zero =>
    intro i h
    exact h i (by omega) (by omega)
  | succ t ih =>
    intro i h
    have hm1 := ih (i - 1) (fun j hj1 hj2 ↦ h j (by omega) (by omega))
    have h0 := ih i (fun j hj1 hj2 ↦ h j (by omega) (by omega))
    have hp1 := ih (i + 1) (fun j hj1 hj2 ↦ h j (by omega) (by omega))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨h0.2, by simp only [resoca115_snd_apply, h0.1, hm1.2, h0.2, hp1.2]⟩

/-- Strong counterexample with BOTH components finite and nonempty (`p = (σ⁻¹² u, u)`): both
`configSupport p.1` and `configSupport p.2` are finite and nonempty, yet `pairMin (f³ p) ≠
pairMin (f⁹ p)`. -/
theorem cor_pairMin_not_const_nonempty_counterexample :
    ∃ p : BinConfigPair, ∃ hfin : IsFinitePair p,
      (configSupport p.1).Nonempty ∧ (configSupport p.2).Nonempty ∧
      ∃ hne : p ≠ (zeroConfig, zeroConfig),
        pairMin (resoca115^[3 * 1] p)
          ((isFinitePair_iterate_iff hfin (3 * 1)).mpr ⟨1, rfl⟩)
          (iterate_mul_three_ne_zero hne 1) ≠
        pairMin (resoca115^[3 * 3] p)
          ((isFinitePair_iterate_iff hfin (3 * 3)).mpr ⟨3, rfl⟩)
          (iterate_mul_three_ne_zero hne 3) := by
  let p : BinConfigPair := (shiftConfig (-12) unitConfig, unitConfig)
  have hfin : IsFinitePair p := ⟨isFiniteConfig_shiftConfig (-12) isFiniteConfig_unit,
    isFiniteConfig_unit⟩
  have hb : (configSupport p.1).Nonempty := ⟨12, by simp [p, shiftConfig_apply]⟩
  have hc : (configSupport p.2).Nonempty := ⟨0, by simp [p]⟩
  have hne : p ≠ (zeroConfig, zeroConfig) := by
    intro h
    have h0 := congrArg (fun q : BinConfigPair ↦ q.2 0) h
    simp [p] at h0
  refine ⟨p, hfin, hb, hc, hne, ?_⟩
  have hagree3 := resoca115_iterate_congr_window (p₁ := p) (p₂ := (zeroConfig, unitConfig)) 3 (-1)
    (fun j _ hj2 ↦ ⟨unitConfig_of_ne_zero (by omega), rfl⟩)
  have hagree9 := resoca115_iterate_congr_window (p₁ := p) (p₂ := (zeroConfig, unitConfig)) 9 (-1)
    (fun j _ hj2 ↦ ⟨unitConfig_of_ne_zero (by omega), rfl⟩)
  have hm1_3 : (-1 : ℤ) ∈ pairSupport (resoca115^[3 * 1] p) := by
    rw [mem_pairSupport]
    right
    change (resoca115^[3] p).2 (-1) = 1
    rw [hagree3.2]
    decide
  have hle3 : pairMin (resoca115^[3 * 1] p)
      ((isFinitePair_iterate_iff hfin (3 * 1)).mpr ⟨1, rfl⟩)
      (iterate_mul_three_ne_zero hne 1) ≤ -1 :=
    pairMin_le _ _ hm1_3
  have hconf := finite_pair_confined (p := p) (m := 0) (M := 12)
    (fun i hi ↦ ⟨unitConfig_of_ne_zero (by omega), unitConfig_of_ne_zero (by omega)⟩)
    (fun i hi ↦ ⟨unitConfig_of_ne_zero (by omega), unitConfig_of_ne_zero (by omega)⟩)
  obtain ⟨hd8_m1, hd9_m1⟩ := zero_unit_iter_eight_nine_neg_one
  have hfst9_zu : (resoca115^[9] (zeroConfig, unitConfig)).1 (-1) = 0 := by
    have h : (resoca115^[8 + 1] (zeroConfig, unitConfig)).1 (-1) =
        (resoca115^[8] (zeroConfig, unitConfig)).2 (-1) :=
      congrFun (resoca115_iterate_succ_fst 8 (zeroConfig, unitConfig)) (-1)
    exact h.trans hd8_m1
  have hge9 : 0 ≤ pairMin (resoca115^[3 * 3] p)
      ((isFinitePair_iterate_iff hfin (3 * 3)).mpr ⟨3, rfl⟩)
      (iterate_mul_three_ne_zero hne 3) := by
    by_contra hlt
    push Not at hlt
    have hmem := pairMin_mem (resoca115^[3 * 3] p)
      ((isFinitePair_iterate_iff hfin (3 * 3)).mpr ⟨3, rfl⟩)
      (iterate_mul_three_ne_zero hne 3)
    set idx := pairMin (resoca115^[3 * 3] p)
      ((isFinitePair_iterate_iff hfin (3 * 3)).mpr ⟨3, rfl⟩)
      (iterate_mul_three_ne_zero hne 3)
    rw [mem_pairSupport] at hmem
    by_cases hidx : idx = -1
    · rw [hidx] at hmem
      change (resoca115^[9] p).1 (-1) = 1 ∨ (resoca115^[9] p).2 (-1) = 1 at hmem
      rw [hagree9.1, hagree9.2, hfst9_zu, hd9_m1] at hmem
      exact absurd hmem (by decide)
    · have hbg := hconf 9 idx (Or.inl (by omega))
      change (resoca115^[9] p).1 idx = 1 ∨ (resoca115^[9] p).2 idx = 1 at hmem
      rw [hbg.1, hbg.2] at hmem
      exact absurd hmem (by decide)
  omega

end Papers.arxiv_2606_13159
