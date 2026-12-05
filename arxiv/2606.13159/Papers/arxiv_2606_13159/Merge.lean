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
# The Merge Construction and Twin Periods for RESOCA 115

This module formalizes Section 5 (and Propositions 1 and 2 of Section 3) of Enrico Formenti and
Supreeti Kamilya, *The Curious Case of Reversible Elementary Second Order Cellular Automaton 115*
(`arXiv:2606.13159v1`, EPTCS 445, 2026):

- **Splicing separated configurations (`splicePair`)**: given any two configuration pairs
  $p_1, p_2$ such that $p_1$ follows the pure background `bgPair t` on $i \ge 0$ and $p_2$ follows
  `bgPair t` on $i \le 1$, splicing them at $i \le 0$ vs $i > 0$ commutes identically with all
  iterates `resoca115^[t]` because columns $0$ and $1$ follow the pure background `bgPair t` in
  both evolutions.
- **Canonical merge construction (`mergeShiftLeft`, `mergeShiftRight`,
  `Papers.arxiv_2606_13159.mergePair`, Section 5)**: under the left-shift convention
  $\sigma^k(c)_i = c_{i+k}$ (where shifting by $k$ translates support by $-k$), for nonzero finite
  pairs $\vec{c}_1, \vec{c}_2$ we take $u = \max \vec{c}_1 + 3$ (the least integer with
  $\max \sigma^u(\vec{c}_1) \le -3$, achieving $\max \sigma^u(\vec{c}_1) = -3$; equivalently $-u$
  is the largest right shift) and $v = \min \vec{c}_2 - 3$ (the largest integer with
  $\min \sigma^v(\vec{c}_2) \ge 3$, achieving $\min \sigma^v(\vec{c}_2) = 3$; equivalently $-v$ is
  the least right shift), with total fallback $0$ when a pair equals $(\underline{0},
  \underline{0})$, and prove that `mergePair` is finite and has minimal period $\mathrm{lcm}(p, q)$
  (`Papers.arxiv_2606_13159.minimalPeriod_mergePair`, Section 5 Proposition).
- **Period closure under LCM (Proposition 1, `\label{mergeperiod}`)**:
  `Papers.arxiv_2606_13159.isPeriod_lcm`.
- **Period 6 witness and twin-period new-period construction (Proposition 2,
  `\label{prop:twin-periods-new-period}`)**: constructs the explicit period-6 configuration
  $(\underline{u}, \chi_{[-2, 2]})$ (`Papers.arxiv_2606_13159.minimalPeriod_unit_blockFive`,
  `isPeriod_six`) and proves that whenever $p$ and $p + 3$ are twin periods, $2p$ (if
  $p$ is odd) or $2p + 6$ (otherwise) is also a period (`twin_periods_new_period`).

## Main declarations

* `Papers.arxiv_2606_13159.splicePair`, `Papers.arxiv_2606_13159.resoca115_iterate_splicePair`,
  `isPeriodicPt_splicePair_iff`, `minimalPeriod_splicePair_shiftPair`.
* `Papers.arxiv_2606_13159.mergeShiftLeft`, `Papers.arxiv_2606_13159.mergeShiftRight`,
  `pairMax_shiftPair_le_neg_three_iff`, `three_le_pairMin_shiftPair_iff`,
  `Papers.arxiv_2606_13159.mergeShift_order_reversal_witness`, `Papers.arxiv_2606_13159.mergePair`,
  `isFinitePair_mergePair`, `minimalPeriod_mergePair`.
* `isPeriod_lcm`, `blockFiveConfig`, `isPeriod_six`,
  `Papers.arxiv_2606_13159.twin_periods_new_period`.

## Source correspondence

Corresponds to Sections 3 and 5 of `RESOCA115-revised.tex`
(`arXiv:2606.13159v1`):

- Proposition 1 (`\label{mergeperiod}`): `Papers.arxiv_2606_13159.isPeriod_lcm`.
- Proposition 2 (`\label{prop:twin-periods-new-period}`): `twin_periods_new_period`.
- Section 5 (`\label{sec:merge-construction}`, merge construction and Proposition 3):
  `mergeShiftLeft`, `mergeShiftRight`, `mergePair`,
  `minimalPeriod_splicePair_shiftPair`, `minimalPeriod_mergePair`,
  `Papers.arxiv_2606_13159.mergeShift_order_reversal_witness`.

## Formalization notes

Under the left-shift convention $\sigma(c)_i = c_{i+1}$ established in Section 4 (Remark 1 and the
proof of Theorem 1), shifting by $u$ translates the support by $-u$, so
$\{u \in \mathbb{Z} \mid \max \sigma^u(\vec{c}_1) \le -3\} = [\max \vec{c}_1 + 3, \infty)$ has a
least integer (`mergeShiftLeft`) rather than a largest integer, and
`{v ∈ ℤ | min σ^v(c₂) ≥ 3} = (-∞, min c₂ - 3]` has a largest integer (`mergeShiftRight`) rather
than a least integer (`mergeShift_order_reversal_witness`; see `README.md#formalization-notes`).
Both the
boundary-attaining `mergePair` and any shift pair satisfying the two inequalities
(`minimalPeriod_splicePair_shiftPair`) have minimal period `lcm(p, q)`.
-/

@[expose] public section

namespace Papers.arxiv_2606_13159

/-! ### Splicing separated configurations at `i ≤ 0` vs `i > 0` -/

/-- Splice two configuration pairs `p₁` (on `i ≤ 0`) and `p₂` (on `i > 0`). -/
def splicePair (p₁ p₂ : BinConfigPair) : BinConfigPair :=
  (fun i ↦ if i ≤ 0 then p₁.1 i else p₂.1 i,
   fun i ↦ if i ≤ 0 then p₁.2 i else p₂.2 i)

/-- Definitional expansion of `splicePair`. -/
theorem splicePair_def (p₁ p₂ : BinConfigPair) :
    splicePair p₁ p₂ =
      (fun i ↦ if i ≤ 0 then p₁.1 i else p₂.1 i,
       fun i ↦ if i ≤ 0 then p₁.2 i else p₂.2 i) := rfl

/-- First component of `splicePair`. -/
@[simp, grind =]
theorem splicePair_fst_apply (p₁ p₂ : BinConfigPair) (i : ℤ) :
    (splicePair p₁ p₂).1 i = if i ≤ 0 then p₁.1 i else p₂.1 i := rfl

/-- Second component of `splicePair`. -/
@[simp, grind =]
theorem splicePair_snd_apply (p₁ p₂ : BinConfigPair) (i : ℤ) :
    (splicePair p₁ p₂).2 i = if i ≤ 0 then p₁.2 i else p₂.2 i := rfl

/-- `splicePair` preserves finiteness. -/
theorem isFinitePair_splicePair {p₁ p₂ : BinConfigPair}
    (h₁ : IsFinitePair p₁) (h₂ : IsFinitePair p₂) :
    IsFinitePair (splicePair p₁ p₂) := by
  rw [isFinitePair_iff_pairSupport_finite] at h₁ h₂ ⊢
  refine (h₁.union h₂).subset fun i hi ↦ ?_
  simp only [mem_pairSupport, splicePair_fst_apply, splicePair_snd_apply] at hi
  by_cases hi0 : i ≤ 0
  · simp only [hi0, ↓reduceIte] at hi
    exact Or.inl hi
  · simp only [hi0, ↓reduceIte] at hi
    exact Or.inr hi

/-- Decoupling theorem for `splicePair`: if `p₁` follows `bgPair t` for all `i ≥ 0` and `p₂`
follows `bgPair t` for all `i ≤ 1`, then `resoca115^[t] (splicePair p₁ p₂)` equals
`splicePair (resoca115^[t] p₁) (resoca115^[t] p₂)` for every `t ∈ ℕ`. -/
theorem resoca115_iterate_splicePair {p₁ p₂ : BinConfigPair}
    (hp₁ : ∀ t : ℕ, ∀ i : ℤ, 0 ≤ i →
      (resoca115^[t] p₁).1 i = bgFstBit t ∧ (resoca115^[t] p₁).2 i = bgBit t)
    (hp₂ : ∀ t : ℕ, ∀ i : ℤ, i ≤ 1 →
      (resoca115^[t] p₂).1 i = bgFstBit t ∧ (resoca115^[t] p₂).2 i = bgBit t)
    (t : ℕ) :
    resoca115^[t] (splicePair p₁ p₂) =
      splicePair (resoca115^[t] p₁) (resoca115^[t] p₂) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    -- Both evolutions agree on indices 0 and 1 because both equal background there.
    have h0_snd : (resoca115^[t] p₁).2 0 = (resoca115^[t] p₂).2 0 := by
      rw [(hp₁ t 0 (by omega)).2, (hp₂ t 0 (by omega)).2]
    have h1_snd : (resoca115^[t] p₁).2 1 = (resoca115^[t] p₂).2 1 := by
      rw [(hp₁ t 1 (by omega)).2, (hp₂ t 1 (by omega)).2]
    ext i
    · simp [splicePair_fst_apply, resoca115_fst]
    · simp only [resoca115_snd_apply, splicePair_fst_apply, splicePair_snd_apply]
      by_cases hi0 : i ≤ 0
      · simp only [hi0, ↓reduceIte]
        have him1 : i - 1 ≤ 0 := by omega
        simp only [him1, ↓reduceIte]
        by_cases hip1 : i + 1 ≤ 0
        · simp only [hip1, ↓reduceIte]
        · have hi_eq : i = 0 := by omega
          subst hi_eq
          simp [h1_snd]
      · simp only [hi0, ↓reduceIte]
        have hip1 : ¬ (i + 1 ≤ 0) := by omega
        simp only [hip1, ↓reduceIte]
        by_cases him1 : i - 1 ≤ 0
        · have hi_eq : i = 1 := by omega
          subst hi_eq
          simp [h0_snd]
        · simp only [him1, ↓reduceIte]

/-- Under the boundary-background decoupling condition (`p₁` background on `i ≥ 0` and `p₂`
background on `i ≤ 1`), for any `n : ℕ` divisible by `3`, `splicePair p₁ p₂` is `n`-periodic iff
both `p₁` and `p₂` are `n`-periodic. -/
theorem isPeriodicPt_splicePair_iff {p₁ p₂ : BinConfigPair}
    (hp₁ : ∀ t : ℕ, ∀ i : ℤ, 0 ≤ i →
      (resoca115^[t] p₁).1 i = bgFstBit t ∧ (resoca115^[t] p₁).2 i = bgBit t)
    (hp₂ : ∀ t : ℕ, ∀ i : ℤ, i ≤ 1 →
      (resoca115^[t] p₂).1 i = bgFstBit t ∧ (resoca115^[t] p₂).2 i = bgBit t)
    {n : ℕ} (hn3 : 3 ∣ n) :
    Function.IsPeriodicPt resoca115 n (splicePair p₁ p₂) ↔
      Function.IsPeriodicPt resoca115 n p₁ ∧ Function.IsPeriodicPt resoca115 n p₂ := by
  have hn_mod : n % 3 = 0 := Nat.mod_eq_zero_of_dvd hn3
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, resoca115_iterate_splicePair hp₁ hp₂ n]
  constructor
  · intro h
    constructor
    · ext i
      · by_cases hi0 : i ≤ 0
        · have h1 := congrArg (fun q : BinConfigPair ↦ q.1 i) h
          simpa [splicePair_fst_apply, hi0] using h1
        · have h0 : p₁.1 i = bgFstBit 0 := (hp₁ 0 i (by omega)).1
          rw [(hp₁ n i (by omega)).1, h0]
          simp [bgFstBit_def, hn_mod]
      · by_cases hi0 : i ≤ 0
        · have h2 := congrArg (fun q : BinConfigPair ↦ q.2 i) h
          simpa [splicePair_snd_apply, hi0] using h2
        · have h0 : p₁.2 i = bgBit 0 := (hp₁ 0 i (by omega)).2
          rw [(hp₁ n i (by omega)).2, h0]
          simp [hn_mod]
    · ext i
      · by_cases hi0 : i ≤ 0
        · have h0 : p₂.1 i = bgFstBit 0 := (hp₂ 0 i (by omega)).1
          rw [(hp₂ n i (by omega)).1, h0]
          simp [bgFstBit_def, hn_mod]
        · have h1 := congrArg (fun q : BinConfigPair ↦ q.1 i) h
          simpa [splicePair_fst_apply, hi0] using h1
      · by_cases hi0 : i ≤ 0
        · have h0 : p₂.2 i = bgBit 0 := (hp₂ 0 i (by omega)).2
          rw [(hp₂ n i (by omega)).2, h0]
          simp [hn_mod]
        · have h2 := congrArg (fun q : BinConfigPair ↦ q.2 i) h
          simpa [splicePair_snd_apply, hi0] using h2
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-! ### Canonical Merge Construction -/

/-- Left shift offset $u = \max \vec{c}_1 + 3$ positioning $\sigma^u(\vec{c}_1)$ so that
$\max \sigma^u(\vec{c}_1) = -3$ (and $0$ when $\vec{c}_1 = (\underline{0}, \underline{0})$). -/
noncomputable def mergeShiftLeft (c₁ : BinConfigPair) (h₁ : IsFinitePair c₁) : ℤ :=
  by
    classical
    exact if hne : c₁ ≠ (zeroConfig, zeroConfig) then pairMax c₁ h₁ hne + 3 else 0

/-- Definitional expansion of `mergeShiftLeft` on nonzero finite pairs. -/
theorem mergeShiftLeft_of_ne_zero {c₁ : BinConfigPair} (h₁ : IsFinitePair c₁)
    (hne : c₁ ≠ (zeroConfig, zeroConfig)) :
    mergeShiftLeft c₁ h₁ = pairMax c₁ h₁ hne + 3 := by
  classical
  simp [mergeShiftLeft, hne]

/-- Value of `mergeShiftLeft` on the all-zero pair $(\underline{0}, \underline{0})$. -/
@[simp]
theorem mergeShiftLeft_zero (h₁ : IsFinitePair (zeroConfig, zeroConfig)) :
    mergeShiftLeft (zeroConfig, zeroConfig) h₁ = 0 := by
  classical
  simp [mergeShiftLeft]

/-- Right shift offset $v = \min \vec{c}_2 - 3$ positioning $\sigma^v(\vec{c}_2)$ so that
$\min \sigma^v(\vec{c}_2) = 3$ (and $0$ when $\vec{c}_2 = (\underline{0}, \underline{0})$). -/
noncomputable def mergeShiftRight (c₂ : BinConfigPair) (h₂ : IsFinitePair c₂) : ℤ :=
  by
    classical
    exact if hne : c₂ ≠ (zeroConfig, zeroConfig) then pairMin c₂ h₂ hne - 3 else 0

/-- Definitional expansion of `mergeShiftRight` on nonzero finite pairs. -/
theorem mergeShiftRight_of_ne_zero {c₂ : BinConfigPair} (h₂ : IsFinitePair c₂)
    (hne : c₂ ≠ (zeroConfig, zeroConfig)) :
    mergeShiftRight c₂ h₂ = pairMin c₂ h₂ hne - 3 := by
  classical
  simp [mergeShiftRight, hne]

/-- Value of `mergeShiftRight` on the all-zero pair $(\underline{0}, \underline{0})$. -/
@[simp]
theorem mergeShiftRight_zero (h₂ : IsFinitePair (zeroConfig, zeroConfig)) :
    mergeShiftRight (zeroConfig, zeroConfig) h₂ = 0 := by
  classical
  simp [mergeShiftRight]

/-- Characterization of left-shift amounts placing $\sigma^u(\vec{c}_1)$ on $(-\infty, -3]$:
$\max \sigma^u(\vec{c}_1) \le -3 \iff \mathrm{mergeShiftLeft}\;\vec{c}_1 \le u$. -/
theorem pairMax_shiftPair_le_neg_three_iff {c₁ : BinConfigPair} (h₁ : IsFinitePair c₁)
    (hne : c₁ ≠ (zeroConfig, zeroConfig)) (u : ℤ) :
    pairMax (shiftPair u c₁) (isFinitePair_shiftPair u h₁) (shiftPair_ne_zero u hne) ≤ -3 ↔
      mergeShiftLeft c₁ h₁ ≤ u := by
  rw [pairMax_shiftPair u h₁ hne, mergeShiftLeft_of_ne_zero h₁ hne]
  omega

/-- Characterization of left-shift amounts placing $\sigma^v(\vec{c}_2)$ on $[3, \infty)$:
$3 \le \min \sigma^v(\vec{c}_2) \iff v \le \mathrm{mergeShiftRight}\;\vec{c}_2$. -/
theorem three_le_pairMin_shiftPair_iff {c₂ : BinConfigPair} (h₂ : IsFinitePair c₂)
    (hne : c₂ ≠ (zeroConfig, zeroConfig)) (v : ℤ) :
    3 ≤ pairMin (shiftPair v c₂) (isFinitePair_shiftPair v h₂) (shiftPair_ne_zero v hne) ↔
      v ≤ mergeShiftRight c₂ h₂ := by
  rw [pairMin_shiftPair v h₂ hne, mergeShiftRight_of_ne_zero h₂ hne]
  omega

/-- On the nonzero finite configuration pair $(\underline{u}, \underline{u})$, under the left-shift
convention $\sigma(c)_i = c_{i+1}$, the set $\{u \in \mathbb{Z} \mid \max \sigma^u(\vec{c}_1) \le
-3\} = [3, \infty)$ is unbounded above with least element $3$, and $\{v \in \mathbb{Z} \mid 3 \le
\min \sigma^v(\vec{c}_2)\} = (-\infty, -3]$ is unbounded below with greatest element $-3$. -/
theorem mergeShift_order_reversal_witness :
    let p : BinConfigPair := (unitConfig, unitConfig)
    have hfin : IsFinitePair p := ⟨isFiniteConfig_unit, isFiniteConfig_unit⟩
    have hne : p ≠ (zeroConfig, zeroConfig) := fun h ↦
      absurd (congrArg (fun q : BinConfigPair ↦ q.1 0) h) (by decide)
    IsLeast {u : ℤ |
        pairMax (shiftPair u p) (isFinitePair_shiftPair u hfin) (shiftPair_ne_zero u hne) ≤ -3}
      (mergeShiftLeft p hfin) ∧
    ¬ BddAbove {u : ℤ |
        pairMax (shiftPair u p) (isFinitePair_shiftPair u hfin) (shiftPair_ne_zero u hne) ≤ -3} ∧
    IsGreatest {v : ℤ |
        3 ≤ pairMin (shiftPair v p) (isFinitePair_shiftPair v hfin) (shiftPair_ne_zero v hne)}
      (mergeShiftRight p hfin) ∧
    ¬ BddBelow {v : ℤ |
        3 ≤ pairMin (shiftPair v p) (isFinitePair_shiftPair v hfin) (shiftPair_ne_zero v hne)} := by
  dsimp only
  set p : BinConfigPair := (unitConfig, unitConfig)
  have hfin : IsFinitePair p := ⟨isFiniteConfig_unit, isFiniteConfig_unit⟩
  have hne : p ≠ (zeroConfig, zeroConfig) := fun h ↦
    absurd (congrArg (fun q : BinConfigPair ↦ q.1 0) h) (by decide)
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Set.mem_ofPred_eq, pairMax_shiftPair_le_neg_three_iff hfin hne]
  · intro u hu
    rwa [Set.mem_ofPred_eq, pairMax_shiftPair_le_neg_three_iff hfin hne] at hu
  · rintro ⟨B, hB⟩
    have hm : max B (mergeShiftLeft p hfin) + 1 ∈ {u : ℤ |
        pairMax (shiftPair u p) (isFinitePair_shiftPair u hfin)
          (shiftPair_ne_zero u hne) ≤ -3} := by
      rw [Set.mem_ofPred_eq, pairMax_shiftPair_le_neg_three_iff hfin hne]
      omega
    have hle := hB hm
    omega
  · rw [Set.mem_ofPred_eq, three_le_pairMin_shiftPair_iff hfin hne]
  · intro v hv
    rwa [Set.mem_ofPred_eq, three_le_pairMin_shiftPair_iff hfin hne] at hv
  · rintro ⟨B, hB⟩
    have hm : min B (mergeShiftRight p hfin) - 1 ∈ {v : ℤ |
        3 ≤ pairMin (shiftPair v p) (isFinitePair_shiftPair v hfin) (shiftPair_ne_zero v hne)} := by
      rw [Set.mem_ofPred_eq, three_le_pairMin_shiftPair_iff hfin hne]
      omega
    have hle := hB hm
    omega

/-- The merged configuration $\vec{c}_3$ combining $\sigma^u(\vec{c}_1)$ on $i \le 0$ and
$\sigma^v(\vec{c}_2)$ on $i > 0$, where $u = \mathrm{mergeShiftLeft}\;\vec{c}_1$ and
$v = \mathrm{mergeShiftRight}\;\vec{c}_2$. -/
noncomputable def mergePair (c₁ c₂ : BinConfigPair)
    (h₁ : IsFinitePair c₁) (h₂ : IsFinitePair c₂) : BinConfigPair :=
  splicePair (shiftPair (mergeShiftLeft c₁ h₁) c₁) (shiftPair (mergeShiftRight c₂ h₂) c₂)

/-- Definitional expansion of `mergePair`. -/
theorem mergePair_def (c₁ c₂ : BinConfigPair)
    (h₁ : IsFinitePair c₁) (h₂ : IsFinitePair c₂) :
    mergePair c₁ c₂ h₁ h₂ =
      splicePair (shiftPair (mergeShiftLeft c₁ h₁) c₁)
        (shiftPair (mergeShiftRight c₂ h₂) c₂) := rfl

/-- `mergePair` produces a finite configuration pair. -/
theorem isFinitePair_mergePair {c₁ c₂ : BinConfigPair}
    (h₁ : IsFinitePair c₁) (h₂ : IsFinitePair c₂) :
    IsFinitePair (mergePair c₁ c₂ h₁ h₂) :=
  isFinitePair_splicePair (isFinitePair_shiftPair _ h₁) (isFinitePair_shiftPair _ h₂)

/-- General merge-period theorem: for any finite configuration pairs $\vec{c}_1, \vec{c}_2$ and any
integers $u, v \in \mathbb{Z}$ such that $\sigma^u(\vec{c}_1)$ vanishes on $(-3, \infty)$ and
$\sigma^v(\vec{c}_2)$ vanishes on $(-\infty, 3)$, splicing $\sigma^u(\vec{c}_1)$ and
$\sigma^v(\vec{c}_2)$ at $0$ yields minimal period $\mathrm{lcm}(p, q)$. -/
theorem minimalPeriod_splicePair_shiftPair {c₁ c₂ : BinConfigPair}
    (h₁ : IsFinitePair c₁) (h₂ : IsFinitePair c₂) {u v : ℤ}
    (hu : ∀ j : ℤ, -3 < j → (shiftPair u c₁).1 j = 0 ∧ (shiftPair u c₁).2 j = 0)
    (hv : ∀ j : ℤ, j < 3 → (shiftPair v c₂).1 j = 0 ∧ (shiftPair v c₂).2 j = 0) :
    Function.minimalPeriod resoca115 (splicePair (shiftPair u c₁) (shiftPair v c₂)) =
      Nat.lcm (Function.minimalPeriod resoca115 c₁) (Function.minimalPeriod resoca115 c₂) := by
  let q₁ := shiftPair u c₁
  let q₂ := shiftPair v c₂
  have hq₁_bg : ∀ t : ℕ, ∀ i : ℤ, 0 ≤ i →
      (resoca115^[t] q₁).1 i = bgFstBit t ∧ (resoca115^[t] q₁).2 i = bgBit t := by
    by_cases hne₁ : c₁ = (zeroConfig, zeroConfig)
    · intro t i _
      have hq₁_zero : q₁ = (zeroConfig, zeroConfig) := by subst hne₁; ext j <;> rfl
      rw [hq₁_zero, resoca115_iterate_zero]
      exact ⟨rfl, rfl⟩
    · have hleft₁ : ∀ j : ℤ, j < pairMin c₁ h₁ hne₁ - u → q₁.1 j = 0 ∧ q₁.2 j = 0 := by
        intro j hj
        exact eq_zero_of_lt_pairMin h₁ hne₁ (by omega)
      intro t i hi
      exact finite_pair_confined hleft₁ hu t i (Or.inr (by omega))
  have hq₂_bg : ∀ t : ℕ, ∀ i : ℤ, i ≤ 1 →
      (resoca115^[t] q₂).1 i = bgFstBit t ∧ (resoca115^[t] q₂).2 i = bgBit t := by
    by_cases hne₂ : c₂ = (zeroConfig, zeroConfig)
    · intro t i _
      have hq₂_zero : q₂ = (zeroConfig, zeroConfig) := by subst hne₂; ext j <;> rfl
      rw [hq₂_zero, resoca115_iterate_zero]
      exact ⟨rfl, rfl⟩
    · have hright₂ : ∀ j : ℤ, pairMax c₂ h₂ hne₂ - v < j → q₂.1 j = 0 ∧ q₂.2 j = 0 := by
        intro j hj
        exact eq_zero_of_pairMax_lt h₂ hne₂ (by omega)
      intro t i hi
      exact finite_pair_confined hv hright₂ t i (Or.inl (by omega))
  have hp₁_eq : Function.minimalPeriod resoca115 q₁ = Function.minimalPeriod resoca115 c₁ :=
    minimalPeriod_resoca115_shiftPair u c₁
  have hp₂_eq : Function.minimalPeriod resoca115 q₂ = Function.minimalPeriod resoca115 c₂ :=
    minimalPeriod_resoca115_shiftPair v c₂
  set p := Function.minimalPeriod resoca115 c₁
  set q := Function.minimalPeriod resoca115 c₂
  have hp3 : 3 ∣ p := (period_ge_three_and_three_dvd h₁).2
  have hfin_m := isFinitePair_splicePair (isFinitePair_shiftPair u h₁) (isFinitePair_shiftPair v h₂)
  have hm3 : 3 ∣ Function.minimalPeriod resoca115 (splicePair q₁ q₂) :=
    (period_ge_three_and_three_dvd hfin_m).2
  apply Nat.dvd_antisymm
  · have hlcm3 : 3 ∣ Nat.lcm p q := dvd_trans hp3 (Nat.dvd_lcm_left p q)
    have hper_lcm : Function.IsPeriodicPt resoca115 (Nat.lcm p q) (splicePair q₁ q₂) := by
      rw [isPeriodicPt_splicePair_iff hq₁_bg hq₂_bg hlcm3]
      refine ⟨?_, ?_⟩
      · have hper1 := Function.isPeriodicPt_minimalPeriod resoca115 q₁
        rw [hp₁_eq] at hper1
        exact hper1.trans_dvd (Nat.dvd_lcm_left p q)
      · have hper2 := Function.isPeriodicPt_minimalPeriod resoca115 q₂
        rw [hp₂_eq] at hper2
        exact hper2.trans_dvd (Nat.dvd_lcm_right p q)
    exact hper_lcm.minimalPeriod_dvd
  · have hper_m : Function.IsPeriodicPt resoca115
        (Function.minimalPeriod resoca115 (splicePair q₁ q₂)) (splicePair q₁ q₂) :=
      Function.isPeriodicPt_minimalPeriod resoca115 (splicePair q₁ q₂)
    rw [isPeriodicPt_splicePair_iff hq₁_bg hq₂_bg hm3] at hper_m
    apply Nat.lcm_dvd
    · rw [← hp₁_eq]; exact hper_m.1.minimalPeriod_dvd
    · rw [← hp₂_eq]; exact hper_m.2.minimalPeriod_dvd

/-- For any two finite configuration pairs $\vec{c}_1, \vec{c}_2$, the merged configuration
`mergePair c₁ c₂ h₁ h₂` has minimal period equal to the least common multiple of the minimal
periods of $\vec{c}_1$ and $\vec{c}_2$ under RESOCA 115. -/
theorem minimalPeriod_mergePair {c₁ c₂ : BinConfigPair}
    (h₁ : IsFinitePair c₁) (h₂ : IsFinitePair c₂) :
    Function.minimalPeriod resoca115 (mergePair c₁ c₂ h₁ h₂) =
      Nat.lcm (Function.minimalPeriod resoca115 c₁) (Function.minimalPeriod resoca115 c₂) := by
  refine minimalPeriod_splicePair_shiftPair h₁ h₂ ?_ ?_
  · intro j hj
    classical
    by_cases hne₁ : c₁ = (zeroConfig, zeroConfig)
    · subst hne₁; exact ⟨rfl, rfl⟩
    · rw [mergeShiftLeft_of_ne_zero h₁ hne₁]
      exact eq_zero_of_pairMax_lt h₁ hne₁ (by omega)
  · intro j hj
    classical
    by_cases hne₂ : c₂ = (zeroConfig, zeroConfig)
    · subst hne₂; exact ⟨rfl, rfl⟩
    · rw [mergeShiftRight_of_ne_zero h₂ hne₂]
      exact eq_zero_of_lt_pairMin h₂ hne₂ (by omega)

/-- If $p$ and $q$ are periods of finite configurations for RESOCA 115, then $\mathrm{lcm}(p, q)$
is also a period for RESOCA 115. -/
theorem isPeriod_lcm {p q : ℕ} (hp : IsPeriod p) (hq : IsPeriod q) :
    IsPeriod (Nat.lcm p q) := by
  rcases hp with ⟨c₁, h₁, hp_pos, rfl⟩
  rcases hq with ⟨c₂, h₂, hq_pos, rfl⟩
  exact ⟨mergePair c₁ c₂ h₁ h₂, isFinitePair_mergePair h₁ h₂,
    Nat.lcm_pos hp_pos hq_pos, minimalPeriod_mergePair h₁ h₂⟩

/-! ### Period 6 Witness and Twin-Period Period Generation -/

/-- The finite configuration $c \in \{0, 1\}^{\mathbb{Z}}$ with $c_i = 1 \iff |i| \le 2$
(five consecutive ones centered at $0$). -/
def blockFiveConfig : BinConfig :=
  fun i ↦ if -2 ≤ i ∧ i ≤ 2 then 1 else 0

/-- Definitional expansion of `blockFiveConfig`. -/
theorem blockFiveConfig_def :
    blockFiveConfig = fun i ↦ if -2 ≤ i ∧ i ≤ 2 then 1 else 0 := rfl

/-- Evaluation of `blockFiveConfig`. -/
@[simp, grind =]
theorem blockFiveConfig_apply (i : ℤ) :
    blockFiveConfig i = if -2 ≤ i ∧ i ≤ 2 then 1 else 0 := rfl

/-- `blockFiveConfig` is finite. -/
theorem isFiniteConfig_blockFiveConfig : IsFiniteConfig blockFiveConfig := by
  have hsub : configSupport blockFiveConfig ⊆ (Finset.Icc (-2) 2 : Set ℤ) := by
    intro i hi
    simp only [mem_configSupport, blockFiveConfig_apply] at hi
    split_ifs at hi with h
    · exact Finset.mem_Icc.mpr h
    · exact absurd hi (by decide)
  exact (Finset.finite_toSet _).subset hsub

/-- The finite configuration pair $(\underline{u}, \mathrm{blockFiveConfig})$ has minimal period
$6$ under `resoca115`. -/
theorem minimalPeriod_unit_blockFive :
    Function.minimalPeriod resoca115 (unitConfig, blockFiveConfig) = 6 := by
  let p0 : BinConfigPair := (unitConfig, blockFiveConfig)
  have hfin : IsFinitePair p0 := ⟨isFiniteConfig_unit, isFiniteConfig_blockFiveConfig⟩
  have hconf := finite_pair_confined (p := p0) (m := -2) (M := 2)
    (fun i hi ↦ ⟨unitConfig_of_ne_zero (by omega), by
      change blockFiveConfig i = 0
      have hnot : ¬ (-2 ≤ i ∧ i ≤ 2) := by omega
      simp [hnot]⟩)
    (fun i hi ↦ ⟨unitConfig_of_ne_zero (by omega), by
      change blockFiveConfig i = 0
      have hnot : ¬ (-2 ≤ i ∧ i ≤ 2) := by omega
      simp [hnot]⟩)
  have hper6 : Function.IsPeriodicPt resoca115 6 p0 := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    ext i
    · by_cases hi : -3 ≤ i ∧ i ≤ 2
      · have hi_cases : i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · have hout : i < -2 - 1 ∨ 2 < i := by omega
        have h0 : p0.1 i = bgFstBit 0 := (hconf 0 i hout).1
        rw [(hconf 6 i hout).1, h0]
        rfl
    · by_cases hi : -3 ≤ i ∧ i ≤ 2
      · have hi_cases : i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · have hout : i < -2 - 1 ∨ 2 < i := by omega
        have h0 : p0.2 i = bgBit 0 := (hconf 0 i hout).2
        rw [(hconf 6 i hout).2, h0]
        rfl
  have hne3 : resoca115^[3] p0 ≠ p0 := by
    intro h
    have h3 := congrArg (fun q : BinConfigPair ↦ q.2 (-3)) h
    have hval : (resoca115^[3] p0).2 (-3) = 1 ∧ p0.2 (-3) = 0 := by decide
    rw [hval.1, hval.2] at h3
    exact absurd h3 (by decide)
  have hdvd6 : Function.minimalPeriod resoca115 p0 ∣ 6 := hper6.minimalPeriod_dvd
  have ⟨hge3, hdvd3⟩ := period_ge_three_and_three_dvd hfin
  set m := Function.minimalPeriod resoca115 p0
  have hle6 : m ≤ 6 := Nat.le_of_dvd (by omega) hdvd6
  rcases hdvd3 with ⟨k, hk⟩
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · exfalso
    have hm3 : m = 3 := by omega
    exact hne3 (hm3 ▸ Function.isPeriodicPt_minimalPeriod resoca115 p0)
  · omega

/-- $6$ is a period of a finite configuration for RESOCA 115. -/
theorem isPeriod_six : IsPeriod 6 :=
  ⟨(unitConfig, blockFiveConfig), ⟨isFiniteConfig_unit, isFiniteConfig_blockFiveConfig⟩,
    by omega, minimalPeriod_unit_blockFive⟩

/-- Arithmetic helper: if $3 \mid m$ and $m$ is odd, then $\mathrm{lcm}(6, m) = 2 m$. -/
private lemma lcm_six_of_three_dvd_of_odd {m : ℕ} (h3 : 3 ∣ m) (hodd : Odd m) :
    Nat.lcm 6 m = 2 * m := by
  rcases h3 with ⟨k, rfl⟩
  have hk_odd : Odd k := (Nat.odd_mul.mp hodd).2
  have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h2 ↦ Nat.not_even_iff_odd.mpr hk_odd (even_iff_two_dvd.mpr h2))
  calc
    Nat.lcm (3 * 2) (3 * k) = 3 * Nat.lcm 2 k := Nat.lcm_mul_left 3 2 k
    _ = 3 * (2 * k) := by rw [hcop.lcm_eq_mul]
    _ = 2 * (3 * k) := by ring

/-- If $p$ and $p + 3$ are twin periods for RESOCA 115, then `if Odd p then 2 * p else 2 * p + 6`
is also a period for RESOCA 115. -/
theorem twin_periods_new_period {p : ℕ} (htwin : AreTwinPeriods p (p + 3)) :
    IsPeriod (if Odd p then 2 * p else 2 * p + 6) := by
  rcases htwin with ⟨hp, hp3, _⟩
  have h3p : 3 ∣ p := by
    rcases hp with ⟨x, hfin, _, rfl⟩
    exact (period_ge_three_and_three_dvd hfin).2
  by_cases hodd : Odd p
  · simp only [hodd, ↓reduceIte, ← lcm_six_of_three_dvd_of_odd h3p hodd]
    exact isPeriod_lcm isPeriod_six hp
  · simp only [hodd, ↓reduceIte]
    have heven : Even p := Nat.not_odd_iff_even.mp hodd
    have hodd3 : Odd (p + 3) := Even.add_odd heven ⟨1, rfl⟩
    have h3p3 : 3 ∣ p + 3 := dvd_add h3p (dvd_refl 3)
    have hlcm : Nat.lcm 6 (p + 3) = 2 * p + 6 := by
      rw [lcm_six_of_three_dvd_of_odd h3p3 hodd3]
      ring
    rw [← hlcm]
    exact isPeriod_lcm isPeriod_six hp3

end Papers.arxiv_2606_13159
