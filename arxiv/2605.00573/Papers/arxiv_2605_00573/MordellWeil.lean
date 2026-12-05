module

/- Source paper attribution (adapted work):
   Adapted from: René Peschmann, "Exponent-one blockers and a Mordell-Weil construction of Euler
   bricks", arXiv:2605.00573 (v1), https://arxiv.org/abs/2605.00573.
   Copyright (c) 2026 René Peschmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2605_00573.Blocker
public import Papers.arxiv_2605_00573.Families
public import Papers.arxiv_2605_00573.Fibration

/-!
# Mordell–Weil Construction, Orbit Canonicalization, and the Master-Cuboid Surface

Formalization of Section 5 (`\label{sec:mw}`, lines 1127–1236) and Section 7 (`\label{sec:open}`,
Open Question 4, lines 1542–1556) of René Peschmann, *Exponent-one blockers and a Mordell-Weil
construction of Euler bricks* (`arXiv:2605.00573v1`,
`paper2.tex`):

1. **Exact rational square root and Step 3 extraction**: `EulerBrick.natSqrtExact`,
   `EulerBrick.ratPosSqrt`, and `EulerBrick.mwExtractHit`, together with soundness
   `EulerBrick.isMasterHit_of_mwExtractHit_eq_some`, exact characterization
   `EulerBrick.mwExtractHit_eq_some_iff`, and completeness on lifted Master-Hits
   `EulerBrick.mwExtractHit_phiPoint`.
2. **Algorithm $\mathcal{A}_{\mathrm{MW}}$ and correctness**: the bounded nonzero scalar box
   `EulerBrick.mwScalarBox`, Mordell–Weil linear combinations `EulerBrick.mwLinearComb`, finite
   generator `EulerBrick.mwGenerator` and full-torsion specialization `EulerBrick.mwFullGenerator`,
   soundness `EulerBrick.isMasterHit_of_mem_mwGenerator` and
   `EulerBrick.isMasterHit_of_mem_mwFullGenerator`, completeness
   `EulerBrick.mem_mwFullGenerator_of_phiPoint`, database-lift fallback `EulerBrick.mwLiftPoint`,
   and explicit non-vacuity on the benchmark fibre $E_{88,7}$.
3. **Slot-swap $\sigma$-orbit canonicalization**: `EulerBrick.sigmaSwap` and lexicographic orbit
   representative `EulerBrick.sigmaCanon`, with orbit-classification
   `EulerBrick.sigmaCanon_eq_iff`, Master-Hit/edge/blocker invariance
   `EulerBrick.isMasterHit_sigmaCanon`, fixed-point freeness `EulerBrick.ne_of_isMasterHit`, and
   exact $2$-to-$1$ deduplication `EulerBrick.two_mul_card_image_sigmaCanon_eq_card`.
4. **Affine Master-Cuboid surface $S \subset \mathbb{A}^6_{\mathbb{Q}}$**:
   `EulerBrick.IsMasterCuboidSurfacePoint`, the exact equivalence
   `EulerBrick.exists_isMasterCuboidSurfacePoint_iff` on arithmetic integer points, and conditional
   non-existence under `EulerBrick.BasisBlockerConjecture` and
   `EulerBrick.CanonicalDecompositionConjecture`.

## Main declarations

- `EulerBrick.natSqrtExact`, `EulerBrick.ratPosSqrt`, `EulerBrick.mwExtractHit`,
  `EulerBrick.isMasterHit_of_mwExtractHit_eq_some`, `EulerBrick.mwExtractHit_eq_some_iff`,
  `EulerBrick.mwExtractHit_phiPoint`.
- `EulerBrick.mwScalarBox`, `EulerBrick.mwLinearComb`, `EulerBrick.mwGenerator`,
  `EulerBrick.mwTorsionFinset`, `EulerBrick.mwFullGenerator`, `EulerBrick.mwLiftPoint`,
  `EulerBrick.isMasterHit_of_mem_mwGenerator`, `EulerBrick.isMasterHit_of_mem_mwFullGenerator`,
  `EulerBrick.not_isPerfectCuboid_of_mem_mwGenerator_of_basisBlockerConjecture`,
  `EulerBrick.mem_mwFullGenerator_of_phiPoint`, `EulerBrick.mem_mwGenerator_88_7_26_1`.
- `EulerBrick.sigmaSwap`, `EulerBrick.sigmaCanon`, `EulerBrick.sigmaCanon_eq_iff`,
  `EulerBrick.isMasterHit_sigmaCanon`, `EulerBrick.ne_of_isMasterHit`,
  `EulerBrick.two_mul_card_image_sigmaCanon_eq_card`.
- `EulerBrick.IsMasterCuboidSurfacePoint`, `EulerBrick.exists_isMasterCuboidSurfacePoint_iff`,
  `EulerBrick.not_exists_isMasterCuboidSurfacePoint_of_basisBlockerConjecture`,
  `EulerBrick.not_exists_isMasterCuboidSurfacePoint_of_canonicalDecompositionConjecture`.

## Source correspondence

- `paper2.tex`:
  - Step 2 database lift & Step 3 scalar enumeration/certification (lines 1146–1167):
    `EulerBrick.natSqrtExact`, `EulerBrick.ratPosSqrt`, `EulerBrick.mwExtractHit`,
    `EulerBrick.mwScalarBox`, `EulerBrick.mwLinearComb`, `EulerBrick.mwGenerator`,
    `EulerBrick.mwTorsionFinset`, `EulerBrick.mwFullGenerator`, `EulerBrick.mwLiftPoint`.
  - `\label{thm:mw-correctness}` (lines 1169–1183):
    `EulerBrick.isMasterHit_of_mem_mwGenerator`, `EulerBrick.isMasterHit_of_mem_mwFullGenerator`,
    `EulerBrick.isEulerBrick_of_mem_mwGenerator`,
    `EulerBrick.not_isPerfectCuboid_of_mem_mwGenerator_of_basisBlockerConjecture`,
    `EulerBrick.mwExtractHit_eq_some_iff`, `EulerBrick.mem_mwFullGenerator_of_phiPoint`.
  - Slot-swap $\sigma$-orbit deduplication (`\label{ssec:mw-empirical}`, lines 1188–1206):
    `EulerBrick.sigmaSwap`, `EulerBrick.sigmaCanon`, `EulerBrick.sigmaCanon_sigmaSwap`,
    `EulerBrick.sigmaCanon_idem`, `EulerBrick.sigmaCanon_eq_iff`,
    `EulerBrick.isMasterHit_sigmaCanon`, `EulerBrick.ne_of_isMasterHit`,
    `EulerBrick.two_mul_card_image_sigmaCanon_eq_card`.
  - Open Question 4 affine surface $S$ (`\label{sec:open}`, lines 1542–1556):
    `EulerBrick.IsMasterCuboidSurfacePoint`,
    `EulerBrick.exists_isMasterCuboidSurfacePoint_iff`,
    `EulerBrick.not_exists_isMasterCuboidSurfacePoint_of_basisBlockerConjecture`,
    `EulerBrick.not_exists_isMasterCuboidSurfacePoint_of_canonicalDecompositionConjecture`.

## Formalization Notes

None.
-/

public section

open WeierstrassCurve

namespace EulerBrick

/-! ### 1. Exact Square Roots and Step 3 Point Extraction -/

/-- Exact integer square root on $\mathbb{N}$, returning `some r` when `r * r = n` and `none`
otherwise. -/
@[expose] def natSqrtExact (n : ℕ) : Option ℕ :=
  let r := Nat.sqrt n
  if r * r = n then some r else none

theorem natSqrtExact_def (n : ℕ) :
    natSqrtExact n = let r := Nat.sqrt n; if r * r = n then some r else none :=
  rfl

theorem natSqrtExact_eq_some_iff {n r : ℕ} : natSqrtExact n = some r ↔ r * r = n := by
  rw [natSqrtExact_def]
  constructor
  · intro h
    dsimp only at h
    split_ifs at h with hsq
    obtain rfl := Option.some.inj h
    exact hsq
  · intro hr
    dsimp only
    have hsqrt : Nat.sqrt n = r := by rw [← hr, Nat.sqrt_eq]
    rw [hsqrt]
    simp [hr]

theorem natSqrtExact_isSome_iff {n : ℕ} : (natSqrtExact n).isSome = true ↔ IsSquare n := by
  rw [Option.isSome_iff_exists]
  simp only [natSqrtExact_eq_some_iff, IsSquare]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

private lemma rat_eq_nat_div {t : ℚ} {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b)
    (ht : t = (a : ℚ) / (b : ℚ)) : t.num.natAbs = a ∧ t.den = b := by
  have ht_nn : 0 ≤ t := ht ▸ by positivity
  have hnum_nn : 0 ≤ t.num := Rat.num_nonneg.mpr ht_nn
  have hdiv : (t.num : ℚ) / (t.den : ℚ) = (a : ℚ) / (b : ℚ) := (Rat.num_div_den t).trans ht
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hdenQ : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
  have hmulQ : (t.num : ℚ) * (b : ℚ) = (a : ℚ) * (t.den : ℚ) := by
    field_simp at hdiv; linear_combination hdiv
  have hmulZ : t.num * (b : ℤ) = (a : ℤ) * (t.den : ℤ) := by exact_mod_cast hmulQ
  have hmulN : t.num.natAbs * b = a * t.den := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_mul, Int.natAbs_of_nonneg hnum_nn]
    exact hmulZ
  have hden_eq : t.den = b := Nat.dvd_antisymm
    (t.reduced.symm.dvd_of_dvd_mul_left ⟨a, by rw [hmulN, mul_comm]⟩)
    (hcop.symm.dvd_of_dvd_mul_left ⟨t.num.natAbs, by rw [← hmulN, mul_comm]⟩)
  exact ⟨mul_right_cancel₀ hb.ne' (hden_eq ▸ hmulN), hden_eq⟩

private lemma isSquare_nat_of_rat_sq {N : ℕ} {r : ℚ} (hr : r ^ 2 = (N : ℚ)) : IsSquare N := by
  have hdiv : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  have hdenQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hrat : (N : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 := by
    rw [← hdiv] at hr; field_simp at hr; linarith
  have hint : (N : ℤ) * (r.den : ℤ) ^ 2 = r.num ^ 2 := by exact_mod_cast hrat
  have hnat : N * r.den ^ 2 = r.num.natAbs ^ 2 := by
    apply Int.ofNat.inj; simpa [Int.natAbs_sq, sq] using hint
  have hdvd : r.den ∣ r.num.natAbs := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨N, by linarith⟩
  have hgcd : r.den ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hdvd dvd_rfl
  rw [r.reduced] at hgcd
  have hden1 : r.den = 1 := Nat.dvd_one.mp hgcd
  rw [hden1, one_pow, mul_one, sq] at hnat
  exact ⟨r.num.natAbs, hnat⟩

/-- Exact positive rational square root, returning `some t` with `0 < t` and `t ^ 2 = q` when `q`
is a positive rational square, and `none` otherwise. -/
@[expose] def ratPosSqrt (q : ℚ) : Option ℚ :=
  if 0 < q then
    match natSqrtExact q.num.natAbs, natSqrtExact q.den with
    | some a, some b => some ((a : ℚ) / (b : ℚ))
    | _, _ => none
  else none

theorem ratPosSqrt_def (q : ℚ) :
    ratPosSqrt q =
      if 0 < q then
        match natSqrtExact q.num.natAbs, natSqrtExact q.den with
        | some a, some b => some ((a : ℚ) / (b : ℚ))
        | _, _ => none
      else none :=
  rfl

theorem ratPosSqrt_eq_some_iff {q t : ℚ} : ratPosSqrt q = some t ↔ 0 < t ∧ t ^ 2 = q := by
  constructor
  · intro h
    rw [ratPosSqrt_def] at h
    split_ifs at h with hq
    cases ha : natSqrtExact q.num.natAbs with
    | none => simp [ha] at h
    | some a =>
      cases hb : natSqrtExact q.den with
      | none => simp [ha, hb] at h
      | some b =>
        simp only [ha, hb] at h
        obtain rfl := Option.some.inj h
        have ha_sq : a * a = q.num.natAbs := natSqrtExact_eq_some_iff.mp ha
        have hb_sq : b * b = q.den := natSqrtExact_eq_some_iff.mp hb
        have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq
        have hq_num_absZ : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hq_num_pos.le
        have hq_num_abs : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
          rw [← Int.cast_natCast, hq_num_absZ]
        have ha_pos : 0 < a := by
          by_contra ha0
          have ha0' : a = 0 := by omega
          rw [ha0', zero_mul] at ha_sq
          have := Int.natAbs_pos.mpr hq_num_pos.ne'; omega
        have hb_pos : 0 < b := by
          by_contra hb0
          have hb0' : b = 0 := by omega
          rw [hb0', zero_mul] at hb_sq; exact q.den_nz hb_sq.symm
        refine ⟨by positivity, ?_⟩
        rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow, sq, sq, ha_sq, hb_sq, hq_num_abs]
        exact Rat.num_div_den q
  · rintro ⟨ht_pos, rfl⟩
    have hq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
    have ht_absZ : (t.num.natAbs : ℤ) = t.num := Int.natAbs_of_nonneg ht_num_pos.le
    have ht_absQ : (t.num.natAbs : ℚ) = (t.num : ℚ) := by rw [← Int.cast_natCast, ht_absZ]
    have hsq_eq : t ^ 2 = ((t.num.natAbs ^ 2 : ℕ) : ℚ) / ((t.den ^ 2 : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den t, ← ht_absQ]
      push_cast; ring
    obtain ⟨hnum_eq, hden_eq⟩ :=
      rat_eq_nat_div (pow_pos t.den_pos 2) (t.reduced.pow 2 2) hsq_eq
    have ha : natSqrtExact (t ^ 2).num.natAbs = some t.num.natAbs :=
      natSqrtExact_eq_some_iff.mpr (by rw [hnum_eq, sq])
    have hb : natSqrtExact (t ^ 2).den = some t.den :=
      natSqrtExact_eq_some_iff.mpr (by rw [hden_eq, sq])
    simp only [ratPosSqrt_def, hq_pos, ↓reduceIte, ha, hb]
    congr 1
    rw [ht_absQ, Rat.num_div_den]

/-- Step 3 point extraction and certification on the elliptic fibre $E_{m,n}(\mathbb{Q})$:
rejecting $O$ and $\mathcal{T}_\tau$, testing $\tau(R) \in \mathbb{Q}_{>0}^\square$, reducing
the positive square root $t = a/b$ to lowest terms, and certifying the Euclid and Master-Hit
conditions by exact integer arithmetic. -/
@[expose] def mwExtractHit {m n : ℕ} (hm : IsEuclidPair m n)
    (R : (fibrationCurve m n).toAffine.Point) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if R = 0 ∨ R ∈ tauPoleSet hm then none
  else
    match ratPosSqrt (tauMap m n R.xCoord) with
    | none => none
    | some t =>
      let a := t.num.natAbs
      let b := t.den
      if 0 < b ∧ b < a ∧ Nat.Coprime a b ∧ (a - b) % 2 = 1 ∧
          (natSqrtExact (masterCondM a b m n)).isSome then
        some (a, b, m, n)
      else none

theorem mwExtractHit_def {m n : ℕ} (hm : IsEuclidPair m n)
    (R : (fibrationCurve m n).toAffine.Point) :
    mwExtractHit hm R =
      if R = 0 ∨ R ∈ tauPoleSet hm then none
      else
        match ratPosSqrt (tauMap m n R.xCoord) with
        | none => none
        | some t =>
          let a := t.num.natAbs
          let b := t.den
          if 0 < b ∧ b < a ∧ Nat.Coprime a b ∧ (a - b) % 2 = 1 ∧
              (natSqrtExact (masterCondM a b m n)).isSome then
            some (a, b, m, n)
          else none :=
  rfl

private lemma neg_mem_tauPoleSet_iff {m n : ℕ} (hm : IsEuclidPair m n)
    {R : (fibrationCurve m n).toAffine.Point} :
    -R ∈ tauPoleSet hm ↔ R ∈ tauPoleSet hm := by
  by_cases hR0 : R = 0
  · subst hR0; simp
  · have hneg0 : -R ≠ 0 := neg_ne_zero.mpr hR0
    rw [mem_tauPoleSet_iff_xCoord_sq_eq hm hneg0, mem_tauPoleSet_iff_xCoord_sq_eq hm hR0,
      Affine.Point.xCoord_neg]

/-- Negating a rational point on $E_{m,n}$ leaves `mwExtractHit` unchanged because
$(-R).\mathrm{xCoord} = R.\mathrm{xCoord}$. -/
@[simp]
theorem mwExtractHit_neg {m n : ℕ} (hm : IsEuclidPair m n)
    (R : (fibrationCurve m n).toAffine.Point) :
    mwExtractHit hm (-R) = mwExtractHit hm R := by
  rw [mwExtractHit_def, mwExtractHit_def]
  by_cases hbad : R = 0 ∨ R ∈ tauPoleSet hm
  · have hneg_bad : -R = 0 ∨ -R ∈ tauPoleSet hm := by
      rwa [neg_eq_zero, neg_mem_tauPoleSet_iff]
    simp only [hbad, hneg_bad, ↓reduceIte]
  · have hneg_good : ¬ (-R = 0 ∨ -R ∈ tauPoleSet hm) := by
      rwa [neg_eq_zero, neg_mem_tauPoleSet_iff]
    simp only [hbad, hneg_good, ↓reduceIte, Affine.Point.xCoord_neg]

/-- Soundness of Step 3 extraction: any tuple returned by `mwExtractHit hm R` matches the fibre
`(m, n)` and satisfies `IsMasterHit a b m n` directly from the integer arithmetic checks. -/
theorem isMasterHit_of_mwExtractHit_eq_some {m n : ℕ} {hm : IsEuclidPair m n}
    {R : (fibrationCurve m n).toAffine.Point} {a b m' n' : ℕ}
    (h : mwExtractHit hm R = some (a, b, m', n')) :
    m' = m ∧ n' = n ∧ IsMasterHit a b m n := by
  rw [mwExtractHit_def] at h
  split_ifs at h with hbad
  cases hsqrt : ratPosSqrt (tauMap m n R.xCoord) with
  | none => simp [hsqrt] at h
  | some t =>
    simp only [hsqrt] at h
    split_ifs at h with hchk
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Option.some.inj h
    rcases hchk with ⟨hb, hba, hcop, hodd, hsq⟩
    exact ⟨rfl, rfl, isMasterHit_iff.mpr
      ⟨isEuclidPair_iff.mpr ⟨hb, hba, hcop, hodd⟩, hm, natSqrtExact_isSome_iff.mp hsq⟩⟩

/-- Correspondence lifting consequence: a non-pole affine point $R \in E_{m,n}(\mathbb{Q})$ whose
$\tau$-value is $(a/b)^2$ with $0 < b < a$, $\gcd(a, b) = 1$, and $a - b$ odd automatically
satisfies $M(a, b, m, n) = \square$, making $(a, b, m, n)$ a Master-Hit. -/
theorem isMasterHit_of_tauMap_eq_sq {a b m n : ℕ} (hm : IsEuclidPair m n)
    {R : (fibrationCurve m n).toAffine.Point} (hR0 : R ≠ 0) (hRpole : R ∉ tauPoleSet hm)
    (htau : tauMap m n R.xCoord = ((a : ℚ) / (b : ℚ)) ^ 2)
    (hb : 0 < b) (hba : b < a) (hcop : Nat.Coprime a b) (hodd : (a - b) % 2 = 1) :
    IsMasterHit a b m n := by
  have ha0 : 0 < a := hb.trans hba
  set t : ℚ := (a : ℚ) / (b : ℚ)
  have ht_pos : 0 < t := by positivity
  have htau_pos : 0 < tauMap m n R.xCoord := by rw [htau]; exact sq_pos_of_pos ht_pos
  have htau_sq : IsSquare (tauMap m n R.xCoord) := ⟨t, by rw [htau, sq]⟩
  obtain ⟨t₀, s₀, ht₀, hqs₀, hphi⟩ :=
    (exists_quartic_lift_iff_tauMap_pos_isSquare hm hR0 hRpole).mpr ⟨htau_pos, htau_sq⟩
  have hx : phiX m n t₀ s₀ = R.xCoord := by
    have h' := congrArg Affine.Point.xCoord hphi
    rwa [xCoord_phiPoint] at h'
  have ht₀_sq : t₀ ^ 2 = t ^ 2 := by
    rw [← tauMap_phiX hm hqs₀ ht₀, hx, htau]
  have hqs_t : ∃ s : ℚ, IsQuarticPoint m n t s := by
    rcases eq_or_eq_neg_of_sq_eq_sq t₀ t ht₀_sq with h | h
    · exact ⟨s₀, h ▸ hqs₀⟩
    · exact ⟨s₀, isQuarticPoint_neg_left.mp (h ▸ hqs₀)⟩
  have hred := rat_eq_nat_div hb hcop (t := t) rfl
  have hmh := (isMasterHit_of_quartic_lift_iff hm ht_pos.ne' hqs_t).2.2.2
  rw [hred.1, hred.2] at hmh
  exact hmh.mpr ⟨hba, hodd⟩

/-- Exact characterization of `mwExtractHit hm R = some (a, b, m', n')` in terms of the
$\tau$-square lifting condition and `IsMasterHit`. -/
theorem mwExtractHit_eq_some_iff {m n : ℕ} {hm : IsEuclidPair m n}
    {R : (fibrationCurve m n).toAffine.Point} {a b m' n' : ℕ} :
    mwExtractHit hm R = some (a, b, m', n') ↔
      m' = m ∧ n' = n ∧ R ≠ 0 ∧ R ∉ tauPoleSet hm ∧ IsMasterHit a b m n ∧
        tauMap m n R.xCoord = ((a : ℚ) / (b : ℚ)) ^ 2 := by
  constructor
  · intro h
    obtain ⟨rfl, rfl, hmh⟩ := isMasterHit_of_mwExtractHit_eq_some h
    rw [mwExtractHit_def] at h
    split_ifs at h with hbad
    push Not at hbad
    cases hsqrt : ratPosSqrt (tauMap m' n' R.xCoord) with
    | none => simp [hsqrt] at h
    | some t =>
      simp only [hsqrt] at h
      split_ifs at h with hchk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨ha_eq, hb_eq, _, _⟩
      obtain ⟨ht_pos, ht_sq⟩ := ratPosSqrt_eq_some_iff.mp hsqrt
      have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
      have hdiv : ((t.num.natAbs : ℚ) / (t.den : ℚ)) = t := by
        have hnum_absZ : (t.num.natAbs : ℤ) = t.num := Int.natAbs_of_nonneg ht_num_pos.le
        rw [← Int.cast_natCast, hnum_absZ, Rat.num_div_den]
      refine ⟨rfl, rfl, hbad.1, hbad.2, hmh, ?_⟩
      rw [← ha_eq, ← hb_eq, hdiv, ht_sq]
  · rintro ⟨hm', hn', hR0, hRpole, hmh, htau⟩
    have ha := hmh.euclid_left
    set t : ℚ := (a : ℚ) / (b : ℚ)
    have ht_pos : 0 < t := by
      have ha0 : (0 : ℚ) < a := Nat.cast_pos.mpr ha.pos_left
      have hb0 : (0 : ℚ) < b := Nat.cast_pos.mpr ha.pos_right
      positivity
    have hsqrt : ratPosSqrt (tauMap m n R.xCoord) = some t :=
      ratPosSqrt_eq_some_iff.mpr ⟨ht_pos, htau.symm⟩
    obtain ⟨hred1, hred2⟩ := rat_eq_nat_div ha.pos_right ha.coprime (t := t) rfl
    have hM_sq : (natSqrtExact (masterCondM a b m n)).isSome = true :=
      natSqrtExact_isSome_iff.mpr hmh.isSquare_masterCondM
    have hbad : ¬ (R = 0 ∨ R ∈ tauPoleSet hm) := not_or.mpr ⟨hR0, hRpole⟩
    rw [mwExtractHit_def]
    simp only [hbad, ↓reduceIte, hsqrt]
    rw [hred1, hred2]
    split_ifs with hchk
    · rw [hm', hn']
    · exact absurd ⟨ha.pos_right, ha.lt, ha.coprime, ha.sub_mod_two, hM_sq⟩ hchk

/-- Completeness of `mwExtractHit` on lifted Master-Hits: any rational lift on $H_{m,n}$ at
$t = a/b$ mapped via `phiPoint` to $E_{m,n}(\mathbb{Q})$ is recovered identically. -/
theorem mwExtractHit_phiPoint {a b m n : ℕ} (hmh : IsMasterHit a b m n)
    {s : ℚ} (hqs : IsQuarticPoint m n ((a : ℚ) / b) s) (ht : (a : ℚ) / b ≠ 0) :
    mwExtractHit hmh.euclid_right (phiPoint hmh.euclid_right hqs ht) = some (a, b, m, n) := by
  rw [mwExtractHit_eq_some_iff]
  refine ⟨rfl, rfl, phiPoint_ne_zero _ _ _, phiPoint_notMem_tauPoleSet _ _ _, hmh, ?_⟩
  rw [xCoord_phiPoint, tauMap_phiX hmh.euclid_right hqs ht]

/-- Canonical computable lift of a Master-Hit $(a, b, m, n)$ to a rational point on $E_{m,n}$
using $q = \sqrt{M(a, b, m, n)}$. -/
@[expose] def mwLiftPoint {a b m n : ℕ} (hmh : IsMasterHit a b m n) :
    (fibrationCurve m n).toAffine.Point :=
  let q := Nat.sqrt (masterCondM a b m n)
  have hq : q ^ 2 = masterCondM a b m n := by
    rcases hmh.isSquare_masterCondM with ⟨r, hr⟩
    dsimp only [q]
    rw [hr, Nat.sqrt_eq, sq]
  have hqs : IsQuarticPoint m n ((a : ℚ) / b) ((q : ℚ) / b ^ 2) :=
    isQuarticPoint_of_sq_eq_masterCondM hmh.euclid_left.pos_right hmh.euclid_left.lt.le hq
  have ht : (a : ℚ) / b ≠ 0 := by
    have ha0 : (0 : ℚ) < a := Nat.cast_pos.mpr hmh.euclid_left.pos_left
    have hb0 : (0 : ℚ) < b := Nat.cast_pos.mpr hmh.euclid_left.pos_right
    exact div_ne_zero ha0.ne' hb0.ne'
  phiPoint hmh.euclid_right hqs ht

theorem mwLiftPoint_def {a b m n : ℕ} (hmh : IsMasterHit a b m n) :
    mwLiftPoint hmh =
      phiPoint hmh.euclid_right
        (isQuarticPoint_of_sq_eq_masterCondM (q := Nat.sqrt (masterCondM a b m n))
          hmh.euclid_left.pos_right hmh.euclid_left.lt.le
          (by rcases hmh.isSquare_masterCondM with ⟨r, hr⟩; rw [hr, Nat.sqrt_eq, sq]))
        (by
          have ha0 : (0 : ℚ) < a := Nat.cast_pos.mpr hmh.euclid_left.pos_left
          have hb0 : (0 : ℚ) < b := Nat.cast_pos.mpr hmh.euclid_left.pos_right
          exact div_ne_zero ha0.ne' hb0.ne') :=
  rfl

/-- `mwExtractHit` recovers `(a, b, m, n)` from the canonical lift `mwLiftPoint hmh`. -/
@[simp]
theorem mwExtractHit_mwLiftPoint {a b m n : ℕ} (hmh : IsMasterHit a b m n) :
    mwExtractHit hmh.euclid_right (mwLiftPoint hmh) = some (a, b, m, n) := by
  rw [mwLiftPoint_def]
  exact mwExtractHit_phiPoint hmh _ _

/-! ### 2. Algorithm $\mathcal{A}_{\mathrm{MW}}$ and Correctness -/

/-- The nonzero bounded scalar box $\{-K, \ldots, K\}^r \setminus \{0\}$. -/
@[expose] def mwScalarBox (r K : ℕ) : Finset (Fin r → ℤ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0

theorem mwScalarBox_def (r K : ℕ) :
    mwScalarBox r K =
      (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 :=
  rfl

@[simp, grind =]
theorem mem_mwScalarBox_iff {r K : ℕ} {c : Fin r → ℤ} :
    c ∈ mwScalarBox r K ↔ (∀ i : Fin r, -(K : ℤ) ≤ c i ∧ c i ≤ (K : ℤ)) ∧ c ≠ 0 := by
  rw [mwScalarBox_def, Finset.mem_erase, Fintype.mem_piFinset]
  simp [and_comm]

/-- Mordell–Weil affine linear combination $\sum_{i=1}^r c_i P_i + T$ on $E_{m,n}(\mathbb{Q})$. -/
@[expose] def mwLinearComb {m n r : ℕ} (P : Fin r → (fibrationCurve m n).toAffine.Point)
    (c : Fin r → ℤ) (T : (fibrationCurve m n).toAffine.Point) :
    (fibrationCurve m n).toAffine.Point :=
  (∑ i : Fin r, c i • P i) + T

theorem mwLinearComb_def {m n r : ℕ} (P : Fin r → (fibrationCurve m n).toAffine.Point)
    (c : Fin r → ℤ) (T : (fibrationCurve m n).toAffine.Point) :
    mwLinearComb P c T = (∑ i : Fin r, c i • P i) + T :=
  rfl

/-- Finite enumeration algorithm $\mathcal{A}_{\mathrm{MW}}$ over a scalar box of radius $K$,
generators $P_1, \ldots, P_r$, and a finite torsion list `tors` on $E_{m,n}(\mathbb{Q})$. -/
@[expose] def mwGenerator {m n r : ℕ} (hm : IsEuclidPair m n) (K : ℕ)
    (P : Fin r → (fibrationCurve m n).toAffine.Point)
    (tors : Finset (fibrationCurve m n).toAffine.Point) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (mwScalarBox r K ×ˢ tors).biUnion fun p ↦ (mwExtractHit hm (mwLinearComb P p.1 p.2)).toFinset

theorem mwGenerator_def {m n r : ℕ} (hm : IsEuclidPair m n) (K : ℕ)
    (P : Fin r → (fibrationCurve m n).toAffine.Point)
    (tors : Finset (fibrationCurve m n).toAffine.Point) :
    mwGenerator hm K P tors =
      (mwScalarBox r K ×ˢ tors).biUnion fun p ↦
        (mwExtractHit hm (mwLinearComb P p.1 p.2)).toFinset :=
  rfl

@[simp, grind =]
theorem mem_mwGenerator_iff {m n r : ℕ} {hm : IsEuclidPair m n} {K : ℕ}
    {P : Fin r → (fibrationCurve m n).toAffine.Point}
    {tors : Finset (fibrationCurve m n).toAffine.Point} {hit : ℕ × ℕ × ℕ × ℕ} :
    hit ∈ mwGenerator hm K P tors ↔
      ∃ c ∈ mwScalarBox r K, ∃ T ∈ tors, mwExtractHit hm (mwLinearComb P c T) = some hit := by
  rw [mwGenerator_def, Finset.mem_biUnion]
  simp only [Finset.mem_product, Option.mem_toFinset, Prod.exists]
  exact ⟨fun ⟨c, T, ⟨hc, hT⟩, hex⟩ ↦ ⟨c, hc, T, hT, hex⟩,
    fun ⟨c, hc, T, hT, hex⟩ ↦ ⟨c, T, ⟨hc, hT⟩, hex⟩⟩

/-- The finite set of all rational torsion points on $E_{m,n}(\mathbb{Q})$. -/
@[expose] noncomputable def mwTorsionFinset {m n : ℕ} (hm : IsEuclidPair m n) :
    Finset (fibrationCurve m n).toAffine.Point :=
  (Set.finite_coe_iff.mp (finite_torsion_fibrationCurve hm)).toFinset

theorem mwTorsionFinset_def {m n : ℕ} (hm : IsEuclidPair m n) :
    mwTorsionFinset hm = (Set.finite_coe_iff.mp (finite_torsion_fibrationCurve hm)).toFinset :=
  rfl

@[simp, grind =]
theorem mem_mwTorsionFinset_iff {m n : ℕ} (hm : IsEuclidPair m n)
    {T : (fibrationCurve m n).toAffine.Point} :
    T ∈ mwTorsionFinset hm ↔ T ∈ AddCommGroup.torsion (fibrationCurve m n).toAffine.Point := by
  rw [mwTorsionFinset_def, Set.Finite.mem_toFinset]
  rfl

/-- Canonical specialization of `mwGenerator` enumerating the entire finite rational torsion
subgroup $E_{m,n}(\mathbb{Q})_{\mathrm{tors}}$. -/
@[expose] noncomputable def mwFullGenerator {m n r : ℕ} (hm : IsEuclidPair m n) (K : ℕ)
    (P : Fin r → (fibrationCurve m n).toAffine.Point) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  mwGenerator hm K P (mwTorsionFinset hm)

theorem mwFullGenerator_def {m n r : ℕ} (hm : IsEuclidPair m n) (K : ℕ)
    (P : Fin r → (fibrationCurve m n).toAffine.Point) :
    mwFullGenerator hm K P = mwGenerator hm K P (mwTorsionFinset hm) :=
  rfl

@[simp, grind =]
theorem mem_mwFullGenerator_iff {m n r : ℕ} {hm : IsEuclidPair m n} {K : ℕ}
    {P : Fin r → (fibrationCurve m n).toAffine.Point} {hit : ℕ × ℕ × ℕ × ℕ} :
    hit ∈ mwFullGenerator hm K P ↔
      ∃ c ∈ mwScalarBox r K,
        ∃ T ∈ AddCommGroup.torsion (fibrationCurve m n).toAffine.Point,
          mwExtractHit hm (mwLinearComb P c T) = some hit := by
  rw [mwFullGenerator_def, mem_mwGenerator_iff]
  simp only [mem_mwTorsionFinset_iff]

/-- **Correctness of $\mathcal{A}_{\mathrm{MW}}$**: every tuple output by `mwGenerator` belongs to
the fibre $(m, n)$ and is a Master-Hit. -/
theorem isMasterHit_of_mem_mwGenerator {m n r : ℕ} {hm : IsEuclidPair m n} {K : ℕ}
    {P : Fin r → (fibrationCurve m n).toAffine.Point}
    {tors : Finset (fibrationCurve m n).toAffine.Point} {a b m' n' : ℕ}
    (hmem : (a, b, m', n') ∈ mwGenerator hm K P tors) :
    m' = m ∧ n' = n ∧ IsMasterHit a b m n := by
  obtain ⟨c, _, T, _, hex⟩ := mem_mwGenerator_iff.mp hmem
  exact isMasterHit_of_mwExtractHit_eq_some hex

/-- Every tuple output by `mwGenerator` produces an integer Euler brick via its Master-Hit
edges. -/
theorem isEulerBrick_of_mem_mwGenerator {m n r : ℕ} {hm : IsEuclidPair m n} {K : ℕ}
    {P : Fin r → (fibrationCurve m n).toAffine.Point}
    {tors : Finset (fibrationCurve m n).toAffine.Point} {a b m' n' : ℕ}
    (hmem : (a, b, m', n') ∈ mwGenerator hm K P tors) :
    IsEulerBrick (masterEdgeX a b m' n' : ℤ) (masterEdgeY a b m' n') (masterEdgeZ a b m' n') := by
  obtain ⟨rfl, rfl, hmh⟩ := isMasterHit_of_mem_mwGenerator hmem
  exact hmh.isEulerBrick

/-- Every tuple output by `mwGenerator` whose space-diagonal norm is non-square yields a body
cuboid. -/
theorem isBodyCuboid_of_mem_mwGenerator {m n r : ℕ} {hm : IsEuclidPair m n} {K : ℕ}
    {P : Fin r → (fibrationCurve m n).toAffine.Point}
    {tors : Finset (fibrationCurve m n).toAffine.Point} {a b m' n' : ℕ}
    (hmem : (a, b, m', n') ∈ mwGenerator hm K P tors)
    (hnotsq : ¬ IsSquare (spaceDiagNormF1 a b m' n')) :
    IsBodyCuboid (masterEdgeX a b m' n' : ℝ) (masterEdgeY a b m' n') (masterEdgeZ a b m' n') := by
  obtain ⟨rfl, rfl, hmh⟩ := isMasterHit_of_mem_mwGenerator hmem
  exact hmh.isBodyCuboid_iff.mpr hnotsq

/-- Correctness of the full-torsion generator `mwFullGenerator`: every emitted tuple belongs to
the fibre $(m, n)$ and is a Master-Hit. -/
theorem isMasterHit_of_mem_mwFullGenerator {m n r : ℕ} {hm : IsEuclidPair m n} {K : ℕ}
    {P : Fin r → (fibrationCurve m n).toAffine.Point} {a b m' n' : ℕ}
    (hmem : (a, b, m', n') ∈ mwFullGenerator hm K P) :
    m' = m ∧ n' = n ∧ IsMasterHit a b m n := by
  rw [mwFullGenerator_def] at hmem
  exact isMasterHit_of_mem_mwGenerator hmem

/-- Every tuple emitted by `mwFullGenerator` yields an integer Euler brick. -/
theorem isEulerBrick_of_mem_mwFullGenerator {m n r : ℕ} {hm : IsEuclidPair m n} {K : ℕ}
    {P : Fin r → (fibrationCurve m n).toAffine.Point} {a b m' n' : ℕ}
    (hmem : (a, b, m', n') ∈ mwFullGenerator hm K P) :
    IsEulerBrick (masterEdgeX a b m' n' : ℤ) (masterEdgeY a b m' n') (masterEdgeZ a b m' n') := by
  rw [mwFullGenerator_def] at hmem
  exact isEulerBrick_of_mem_mwGenerator hmem

/-- Conditional on `BasisBlockerConjecture`, every tuple output by `mwGenerator` has a nonempty
blocker set and cannot yield a perfect cuboid. -/
theorem not_isPerfectCuboid_of_mem_mwGenerator_of_basisBlockerConjecture
    (h : BasisBlockerConjecture) {m n r : ℕ} {hm : IsEuclidPair m n} {K : ℕ}
    {P : Fin r → (fibrationCurve m n).toAffine.Point}
    {tors : Finset (fibrationCurve m n).toAffine.Point} {a b m' n' : ℕ}
    (hmem : (a, b, m', n') ∈ mwGenerator hm K P tors) :
    (blockerSet a b m' n').Nonempty ∧
      ¬ IsPerfectCuboid (masterEdgeX a b m' n' : ℤ) (masterEdgeY a b m' n')
        (masterEdgeZ a b m' n') := by
  obtain ⟨rfl, rfl, hmh⟩ := isMasterHit_of_mem_mwGenerator hmem
  exact ⟨h a b m' n' hmh, not_isPerfectCuboid_of_basisBlockerConjecture h hmh⟩

/-- Completeness of `mwFullGenerator` on any Master-Hit whose quartic lift lies in the span of
`P` within the box radius `K` modulo torsion. -/
theorem mem_mwFullGenerator_of_phiPoint {a b m n r K : ℕ} (hmh : IsMasterHit a b m n)
    {s : ℚ} (hqs : IsQuarticPoint m n ((a : ℚ) / b) s) (ht : (a : ℚ) / b ≠ 0)
    {P : Fin r → (fibrationCurve m n).toAffine.Point} {c : Fin r → ℤ}
    (hc : c ∈ mwScalarBox r K)
    {T : (fibrationCurve m n).toAffine.Point}
    (hT : T ∈ AddCommGroup.torsion (fibrationCurve m n).toAffine.Point)
    (hR : phiPoint hmh.euclid_right hqs ht = (∑ i : Fin r, c i • P i) + T) :
    (a, b, m, n) ∈ mwFullGenerator hmh.euclid_right K P := by
  rw [mem_mwFullGenerator_iff]
  refine ⟨c, hc, T, hT, ?_⟩
  rw [mwLinearComb_def, ← hR]
  exact mwExtractHit_phiPoint hmh hqs ht

/-- Completeness when `P` spans $E_{m,n}(\mathbb{Q})$ modulo torsion and the lifted point is
non-torsion: there exists a scalar bound $K$ at which `mwFullGenerator` recovers `(a, b, m, n)`. -/
theorem exists_mem_mwFullGenerator_of_notMem_torsion {a b m n r : ℕ} (hmh : IsMasterHit a b m n)
    {s : ℚ} (hqs : IsQuarticPoint m n ((a : ℚ) / b) s) (ht : (a : ℚ) / b ≠ 0)
    {P : Fin r → (fibrationCurve m n).toAffine.Point}
    (hspan : ∀ Q : (fibrationCurve m n).toAffine.Point,
      ∃ (c : Fin r → ℤ) (T : (fibrationCurve m n).toAffine.Point),
        T ∈ AddCommGroup.torsion (fibrationCurve m n).toAffine.Point ∧
          Q = (∑ i : Fin r, c i • P i) + T)
    (hntors : phiPoint hmh.euclid_right hqs ht ∉
      AddCommGroup.torsion (fibrationCurve m n).toAffine.Point) :
    ∃ K : ℕ, (a, b, m, n) ∈ mwFullGenerator hmh.euclid_right K P := by
  obtain ⟨c, T, hT, hR⟩ := hspan (phiPoint hmh.euclid_right hqs ht)
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    simp only [Pi.zero_apply, zero_zsmul, Finset.sum_const_zero, zero_add] at hR
    exact hntors (hR ▸ hT)
  refine ⟨Finset.univ.sup (fun i : Fin r ↦ (c i).natAbs),
    mem_mwFullGenerator_of_phiPoint hmh hqs ht ?_ hT hR⟩
  rw [mem_mwScalarBox_iff]
  refine ⟨fun i ↦ ?_, hc0⟩
  have hle : ((c i).natAbs : ℤ) ≤ (Finset.univ.sup (fun j : Fin r ↦ (c j).natAbs) : ℕ) :=
    Nat.cast_le.mpr (Finset.le_sup (f := fun j : Fin r ↦ (c j).natAbs) (Finset.mem_univ i))
  have habs := Int.natAbs_eq (c i)
  omega

/-- Database-lift recovery: any Master-Hit over $(m, n)$ whose canonical lift `mwLiftPoint` is
included among the generator points $P_1, \ldots, P_r$ is recovered at scalar bound $K = 1$ even
with trivial torsion `{0}`. -/
theorem mem_mwGenerator_mwLiftPoint {a b m n r : ℕ} (hmh : IsMasterHit a b m n)
    {P : Fin r → (fibrationCurve m n).toAffine.Point} {i₀ : Fin r}
    (hPi : P i₀ = mwLiftPoint hmh) {K : ℕ} (hK : 1 ≤ K)
    {tors : Finset (fibrationCurve m n).toAffine.Point}
    (h0 : (0 : (fibrationCurve m n).toAffine.Point) ∈ tors) :
    (a, b, m, n) ∈ mwGenerator hmh.euclid_right K P tors := by
  rw [mem_mwGenerator_iff]
  let c : Fin r → ℤ := Pi.single i₀ 1
  have hc0 : c ≠ 0 := by
    intro h
    have hi := congrFun h i₀
    simp [c] at hi
  have hc : c ∈ mwScalarBox r K := by
    rw [mem_mwScalarBox_iff]
    refine ⟨fun i ↦ ?_, hc0⟩
    by_cases hi : i = i₀
    · subst hi; simp [c]; omega
    · simp [c, hi]
  refine ⟨c, hc, 0, h0, ?_⟩
  rw [mwLinearComb_def, add_zero]
  have hsum : ∑ i : Fin r, c i • P i = P i₀ := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [c, hj])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
    simp [c]
  rw [hsum, hPi]
  exact mwExtractHit_mwLiftPoint hmh

/-- Non-vacuity witness on the benchmark fibre $E_{88,7}$: lifting the Master-Hit $(26, 1, 88, 7)$
via `mwLiftPoint` recovers `(26, 1, 88, 7)` in `mwGenerator` at $K = 1$ with trivial torsion
`{0}`. -/
theorem mem_mwGenerator_88_7_26_1 :
    (26, 1, 88, 7) ∈
      mwGenerator isEuclidPair_88_7 1 ![mwLiftPoint isMasterHit_26_1_88_7] {0} :=
  mem_mwGenerator_mwLiftPoint isMasterHit_26_1_88_7 (i₀ := 0) rfl le_rfl
    (Finset.mem_singleton_self 0)

/-- Non-vacuity witness on the benchmark fibre $E_{88,7}$ for `mwFullGenerator`: all three
explicit database Master-Hits `(26, 1, 88, 7)`, `(32, 7, 88, 7)`, and `(166, 77, 88, 7)` are
emitted from their database lift at $K = 1$. -/
theorem mem_mwFullGenerator_88_7_triple :
    let P : Fin 3 → (fibrationCurve 88 7).toAffine.Point :=
      ![mwLiftPoint isMasterHit_26_1_88_7, mwLiftPoint isMasterHit_32_7_88_7,
        mwLiftPoint isMasterHit_166_77_88_7]
    (26, 1, 88, 7) ∈ mwFullGenerator isEuclidPair_88_7 1 P ∧
      (32, 7, 88, 7) ∈ mwFullGenerator isEuclidPair_88_7 1 P ∧
      (166, 77, 88, 7) ∈ mwFullGenerator isEuclidPair_88_7 1 P := by
  intro P
  have h0 : (0 : (fibrationCurve 88 7).toAffine.Point) ∈ mwTorsionFinset isEuclidPair_88_7 := by
    rw [mem_mwTorsionFinset_iff]
    exact AddSubgroup.zero_mem _
  rw [mwFullGenerator_def]
  exact ⟨mem_mwGenerator_mwLiftPoint isMasterHit_26_1_88_7 (i₀ := 0) rfl le_rfl h0,
    mem_mwGenerator_mwLiftPoint isMasterHit_32_7_88_7 (i₀ := 1) rfl le_rfl h0,
    mem_mwGenerator_mwLiftPoint isMasterHit_166_77_88_7 (i₀ := 2) rfl le_rfl h0⟩

/-! ### 3. Slot-Swap $\sigma$-Orbit Canonicalization and Deduplication -/

/-- Slot-swap involution $\sigma(a, b, m, n) = (m, n, a, b)$ on $\mathbb{N}^4$. -/
@[expose] def sigmaSwap (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (t.2.2.1, t.2.2.2, t.1, t.2.1)

theorem sigmaSwap_def (t : ℕ × ℕ × ℕ × ℕ) :
    sigmaSwap t = (t.2.2.1, t.2.2.2, t.1, t.2.1) :=
  rfl

@[simp, grind =]
theorem sigmaSwap_apply (a b m n : ℕ) : sigmaSwap (a, b, m, n) = (m, n, a, b) :=
  rfl

@[simp, grind =]
theorem sigmaSwap_involutive (t : ℕ × ℕ × ℕ × ℕ) : sigmaSwap (sigmaSwap t) = t := by
  rcases t with ⟨a, b, m, n⟩
  rfl

/-- Canonical $\sigma$-orbit representative choosing the lexicographically smaller of $(a, b, m, n)$
and $(m, n, a, b)$. -/
@[expose] def sigmaCanon (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let s := sigmaSwap t
  if t.1 < s.1 ∨ (t.1 = s.1 ∧ (t.2.1 < s.2.1 ∨ (t.2.1 = s.2.1 ∧
      (t.2.2.1 < s.2.2.1 ∨ (t.2.2.1 = s.2.2.1 ∧ t.2.2.2 ≤ s.2.2.2))))) then
    t
  else s

theorem sigmaCanon_def (t : ℕ × ℕ × ℕ × ℕ) :
    sigmaCanon t =
      let s := sigmaSwap t
      if t.1 < s.1 ∨ (t.1 = s.1 ∧ (t.2.1 < s.2.1 ∨ (t.2.1 = s.2.1 ∧
          (t.2.2.1 < s.2.2.1 ∨ (t.2.2.1 = s.2.2.1 ∧ t.2.2.2 ≤ s.2.2.2))))) then
        t
      else s :=
  rfl

theorem sigmaCanon_eq_ite (a b m n : ℕ) :
    sigmaCanon (a, b, m, n) =
      if a < m ∨ (a = m ∧ b ≤ n) then (a, b, m, n) else (m, n, a, b) := by
  rw [sigmaCanon_def, sigmaSwap_apply]
  dsimp only
  rcases lt_trichotomy a m with ham | rfl | hma
  · simp [ham]
  · rcases lt_trichotomy b n with hbn | rfl | hnb
    · simp [hbn, hbn.le]
    · simp
    · simp [hnb.not_ge, hnb.not_gt, hnb.ne']
  · simp [hma.not_gt, hma.ne']

@[simp, grind =]
theorem sigmaCanon_sigmaSwap (t : ℕ × ℕ × ℕ × ℕ) : sigmaCanon (sigmaSwap t) = sigmaCanon t := by
  rcases t with ⟨a, b, m, n⟩
  rw [sigmaSwap_apply, sigmaCanon_eq_ite, sigmaCanon_eq_ite]
  rcases lt_trichotomy a m with ham | rfl | hma
  · simp [ham, ham.not_gt, ham.ne']
  · rcases lt_trichotomy b n with hbn | rfl | hnb
    · simp [hbn.le, hbn.not_ge]
    · simp
    · simp [hnb.not_ge, hnb.le]
  · simp [hma, hma.not_gt, hma.ne']

private lemma sigmaCanon_eq_self_or_swap (t : ℕ × ℕ × ℕ × ℕ) :
    sigmaCanon t = t ∨ sigmaCanon t = sigmaSwap t := by
  rcases t with ⟨a, b, m, n⟩
  rw [sigmaCanon_eq_ite, sigmaSwap_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem sigmaCanon_idem (t : ℕ × ℕ × ℕ × ℕ) : sigmaCanon (sigmaCanon t) = sigmaCanon t := by
  rcases sigmaCanon_eq_self_or_swap t with h | h
  · conv_lhs => arg 1; rw [h]
  · conv_lhs => arg 1; rw [h]
    exact sigmaCanon_sigmaSwap t

/-- Exact $\sigma$-orbit classifier: two tuples have the same canonical representative if and only
if they coincide or differ by the slot-swap involution $\sigma$. -/
theorem sigmaCanon_eq_iff {t₁ t₂ : ℕ × ℕ × ℕ × ℕ} :
    sigmaCanon t₁ = sigmaCanon t₂ ↔ t₁ = t₂ ∨ t₁ = sigmaSwap t₂ := by
  constructor
  · intro heq
    rcases sigmaCanon_eq_self_or_swap t₁ with h1 | h1 <;>
      rcases sigmaCanon_eq_self_or_swap t₂ with h2 | h2
    · exact Or.inl (by rw [← h1, ← h2, heq])
    · exact Or.inr (by rw [← h1, heq, h2])
    · refine Or.inr ?_
      have h' : sigmaSwap t₁ = sigmaCanon t₂ := h1 ▸ heq
      rw [h2] at h'
      exact (congrArg sigmaSwap h').symm.trans (sigmaSwap_involutive t₁) |>.symm
    · have h' : sigmaSwap t₁ = sigmaSwap t₂ := by rw [← h1, ← h2, heq]
      exact Or.inl (by simpa using congrArg sigmaSwap h')
  · rintro (rfl | rfl)
    · rfl
    · exact sigmaCanon_sigmaSwap t₂

/-- Orbit invariance on Master-Hits: replacing $(a, b, m, n)$ by its $\sigma$-canonical
representative preserves `IsMasterHit`, the unordered edge multisets (both unscaled and
primitive), and the blocker set `blockerSet`. -/
theorem isMasterHit_sigmaCanon {a b m n a' b' m' n' : ℕ} (h : IsMasterHit a b m n)
    (hcanon : sigmaCanon (a, b, m, n) = (a', b', m', n')) :
    IsMasterHit a' b' m' n' ∧
      ({masterEdgeX a' b' m' n', masterEdgeY a' b' m' n', masterEdgeZ a' b' m' n'} :
        Multiset ℕ) =
        {masterEdgeX a b m n, masterEdgeY a b m n, masterEdgeZ a b m n} ∧
      ({masterPrimEdgeX a' b' m' n', masterPrimEdgeY a' b' m' n',
        masterPrimEdgeZ a' b' m' n'} : Multiset ℕ) =
        {masterPrimEdgeX a b m n, masterPrimEdgeY a b m n, masterPrimEdgeZ a b m n} ∧
      blockerSet a' b' m' n' = blockerSet a b m n := by
  rcases sigmaCanon_eq_self_or_swap (a, b, m, n) with hself | hswap
  · rw [hself] at hcanon
    simp only [Prod.mk.injEq] at hcanon
    rcases hcanon with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨h, rfl, rfl, rfl⟩
  · rw [hswap, sigmaSwap_apply] at hcanon
    simp only [Prod.mk.injEq] at hcanon
    rcases hcanon with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨h.swap, ?_, ?_, blockerSet_swap a b m n⟩
    · rw [masterEdgeX_swap, masterEdgeY_swap_eq_Z a b m n, masterEdgeZ_swap_eq_Y a b m n]
      simp only [Multiset.insert_eq_cons]
      exact congrArg (masterEdgeX a b m n ::ₘ ·) (Multiset.cons_swap _ _ 0)
    · rw [masterPrimEdgeX_swap, masterPrimEdgeY_swap_eq_Z a b m n,
        masterPrimEdgeZ_swap_eq_Y a b m n]
      simp only [Multiset.insert_eq_cons]
      exact congrArg (masterPrimEdgeX a b m n ::ₘ ·) (Multiset.cons_swap _ _ 0)

private lemma not_sq_eq_two_mul_sq {r k : ℕ} (hk : 0 < k) : r ^ 2 ≠ 2 * k ^ 2 := by
  intro heq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    rw [hr0'] at heq
    nlinarith
  have hval := congrArg (padicValNat 2) heq
  simp only [Nat.padicValNat_def, Nat.multiplicity_pow,
    Nat.multiplicity_mul (by decide : (2 : ℕ) ≠ 0) (pow_ne_zero 2 hk.ne'),
    Nat.Prime.multiplicity_self] at hval
  omega

/-- No Master-Hit satisfies $(a, b) = (m, n)$, because otherwise $M(a, b, a, b) = 2(U_1 V_1)^2$
cannot be a square. -/
theorem ne_of_isMasterHit {a b m n : ℕ} (h : IsMasterHit a b m n) : (a, b) ≠ (m, n) := by
  rintro ⟨rfl, rfl⟩
  obtain ⟨r, hr⟩ := h.isSquare_masterCondM
  have hk_pos : 0 < euclidU a b * euclidV a b :=
    mul_pos (euclidU_pos h.euclid_left.lt)
      (euclidV_pos h.euclid_left.pos_left h.euclid_left.pos_right)
  have hsq : r ^ 2 = 2 * (euclidU a b * euclidV a b) ^ 2 := by
    rw [sq, ← hr, masterCondM_def]
    ring
  exact not_sq_eq_two_mul_sq hk_pos hsq

/-- Every Master-Hit has a nontrivial $\sigma$-orbit: $\sigma(a, b, m, n) \ne (a, b, m, n)$. -/
theorem sigmaSwap_ne_self_of_isMasterHit {a b m n : ℕ} (h : IsMasterHit a b m n) :
    sigmaSwap (a, b, m, n) ≠ (a, b, m, n) := by
  intro heq
  rw [sigmaSwap_apply] at heq
  obtain ⟨rfl, rfl, _, _⟩ := Prod.mk.inj heq
  exact ne_of_isMasterHit h rfl

/-- Exact $2$-to-$1$ deduplication on any $\sigma$-invariant finite set $S$ of Master-Hits:
twice the number of canonical $\sigma$-orbit representatives equals $|S|$. -/
theorem two_mul_card_image_sigmaCanon_eq_card {S : Finset (ℕ × ℕ × ℕ × ℕ)}
    (hmh : ∀ t ∈ S, IsMasterHit t.1 t.2.1 t.2.2.1 t.2.2.2)
    (hclosed : ∀ t ∈ S, sigmaSwap t ∈ S) :
    2 * (S.image sigmaCanon).card = S.card := by
  classical
  have hcard :
      S.card = ∑ r ∈ S.image sigmaCanon, (S.filter fun t ↦ sigmaCanon t = r).card :=
    Finset.card_eq_sum_card_fiberwise fun t ht ↦ Finset.mem_image_of_mem sigmaCanon ht
  have hfiber : ∀ r ∈ S.image sigmaCanon, (S.filter fun t ↦ sigmaCanon t = r).card = 2 := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    have hne : sigmaSwap t ≠ t := sigmaSwap_ne_self_of_isMasterHit (hmh t ht)
    have hset : (S.filter fun u ↦ sigmaCanon u = sigmaCanon t) = {t, sigmaSwap t} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, sigmaCanon_eq_iff]
      refine ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨?_, hu⟩⟩
      rcases hu with rfl | rfl
      · exact ht
      · exact hclosed t ht
    rw [hset, Finset.card_pair hne.symm]
  rw [hcard, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 4. Affine Master-Cuboid Surface $S \subset \mathbb{A}^6_{\mathbb{Q}}$ -/

/-- Defining equations of the affine algebraic surface $S \subset \mathbb{A}^6_{\mathbb{Q}}$
governing perfect cuboids in the Master-Hit class: $q^2 = M(a, b, m, n)$ and
$d^2 = f_1(a, b, m, n)$. -/
@[expose] def IsMasterCuboidSurfacePoint (a b m n q d : ℚ) : Prop :=
  q ^ 2 = (2 * a * b * (m ^ 2 - n ^ 2)) ^ 2 + ((a ^ 2 - b ^ 2) * (2 * m * n)) ^ 2 ∧
    d ^ 2 = ((a ^ 2 + b ^ 2) * (m ^ 2 - n ^ 2)) ^ 2 + ((a ^ 2 - b ^ 2) * (2 * m * n)) ^ 2

theorem isMasterCuboidSurfacePoint_def (a b m n q d : ℚ) :
    IsMasterCuboidSurfacePoint a b m n q d =
      (q ^ 2 = (2 * a * b * (m ^ 2 - n ^ 2)) ^ 2 + ((a ^ 2 - b ^ 2) * (2 * m * n)) ^ 2 ∧
        d ^ 2 = ((a ^ 2 + b ^ 2) * (m ^ 2 - n ^ 2)) ^ 2 + ((a ^ 2 - b ^ 2) * (2 * m * n)) ^ 2) :=
  rfl

@[simp, grind =]
theorem isMasterCuboidSurfacePoint_iff {a b m n q d : ℚ} :
    IsMasterCuboidSurfacePoint a b m n q d ↔
      q ^ 2 = (2 * a * b * (m ^ 2 - n ^ 2)) ^ 2 + ((a ^ 2 - b ^ 2) * (2 * m * n)) ^ 2 ∧
        d ^ 2 = ((a ^ 2 + b ^ 2) * (m ^ 2 - n ^ 2)) ^ 2 + ((a ^ 2 - b ^ 2) * (2 * m * n)) ^ 2 :=
  Iff.rfl

/-- Slot-swap symmetry $(a, b) \leftrightarrow (m, n)$ preserves `IsMasterCuboidSurfacePoint`. -/
theorem isMasterCuboidSurfacePoint_swap {a b m n q d : ℚ} :
    IsMasterCuboidSurfacePoint m n a b q d ↔ IsMasterCuboidSurfacePoint a b m n q d := by
  simp only [isMasterCuboidSurfacePoint_iff]
  constructor <;> rintro ⟨hq, hd⟩ <;> exact ⟨by linear_combination hq, by linear_combination hd⟩

private lemma masterCondM_rat_coe {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    (masterCondM a b m n : ℚ) =
      (2 * (a : ℚ) * b * ((m : ℚ) ^ 2 - n ^ 2)) ^ 2 +
        (((a : ℚ) ^ 2 - b ^ 2) * (2 * (m : ℚ) * n)) ^ 2 := by
  rw [masterCondM_def]
  push_cast
  have hu1 : (euclidU a b : ℚ) = (a : ℚ) ^ 2 - b ^ 2 := by exact_mod_cast euclidU_coe ha.lt
  have hu2 : (euclidU m n : ℚ) = (m : ℚ) ^ 2 - n ^ 2 := by exact_mod_cast euclidU_coe hm.lt
  have hv1 : (euclidV a b : ℚ) = 2 * (a : ℚ) * b := by exact_mod_cast euclidV_coe a b
  have hv2 : (euclidV m n : ℚ) = 2 * (m : ℚ) * n := by exact_mod_cast euclidV_coe m n
  rw [hu1, hu2, hv1, hv2]

private lemma spaceDiagNormF1_rat_coe {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) :
    (spaceDiagNormF1 a b m n : ℚ) =
      (((a : ℚ) ^ 2 + b ^ 2) * ((m : ℚ) ^ 2 - n ^ 2)) ^ 2 +
        (((a : ℚ) ^ 2 - b ^ 2) * (2 * (m : ℚ) * n)) ^ 2 := by
  rw [spaceDiagNormF1_def]
  push_cast
  have hu1 : (euclidU a b : ℚ) = (a : ℚ) ^ 2 - b ^ 2 := by exact_mod_cast euclidU_coe ha.lt
  have hu2 : (euclidU m n : ℚ) = (m : ℚ) ^ 2 - n ^ 2 := by exact_mod_cast euclidU_coe hm.lt
  have hv2 : (euclidV m n : ℚ) = 2 * (m : ℚ) * n := by exact_mod_cast euclidV_coe m n
  have hw1 : (euclidW a b : ℚ) = (a : ℚ) ^ 2 + b ^ 2 := by exact_mod_cast euclidW_coe a b
  rw [hu1, hu2, hv2, hw1]

/-- **Geometric correspondence on $S \subset \mathbb{A}^6_{\mathbb{Q}}$**: an integer tuple
$(a, b, m, n)$ satisfying the arithmetic open conditions `IsEuclidPair a b` and `IsEuclidPair m n`
lifts to a rational point $(a, b, m, n, q, d) \in S(\mathbb{Q})$ if and only if $(a, b, m, n)$ is
a Master-Hit whose cuboid edges form a perfect cuboid. -/
theorem exists_isMasterCuboidSurfacePoint_iff {a b m n : ℕ}
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    (∃ q d : ℚ, IsMasterCuboidSurfacePoint (a : ℚ) (b : ℚ) (m : ℚ) (n : ℚ) q d) ↔
      IsMasterHit a b m n ∧
        IsPerfectCuboid (masterEdgeX a b m n : ℤ) (masterEdgeY a b m n : ℤ)
          (masterEdgeZ a b m n : ℤ) := by
  constructor
  · rintro ⟨q, d, hpt⟩
    rw [isMasterCuboidSurfacePoint_iff, ← masterCondM_rat_coe ha hm,
      ← spaceDiagNormF1_rat_coe ha hm] at hpt
    have hM : IsSquare (masterCondM a b m n) := isSquare_nat_of_rat_sq hpt.1
    have hf1 : IsSquare (spaceDiagNormF1 a b m n) := isSquare_nat_of_rat_sq hpt.2
    have hmh : IsMasterHit a b m n := isMasterHit_iff.mpr ⟨ha, hm, hM⟩
    exact ⟨hmh, hmh.isPerfectCuboid_iff.mpr hf1⟩
  · rintro ⟨hmh, hpc⟩
    obtain ⟨q, hq⟩ := hmh.isSquare_masterCondM
    obtain ⟨d, hd⟩ := hmh.isPerfectCuboid_iff.mp hpc
    refine ⟨(q : ℚ), (d : ℚ), ?_⟩
    rw [isMasterCuboidSurfacePoint_iff, ← masterCondM_rat_coe ha hm,
      ← spaceDiagNormF1_rat_coe ha hm]
    constructor
    · exact_mod_cast (by linear_combination -hq : q ^ 2 = masterCondM a b m n)
    · exact_mod_cast (by linear_combination -hd : d ^ 2 = spaceDiagNormF1 a b m n)

/-- Conditional on `BasisBlockerConjecture`, the affine surface $S$ has no rational points with
$(a, b, m, n) \in \mathbb{N}^4$ satisfying the arithmetic open conditions `IsEuclidPair a b` and
`IsEuclidPair m n`. -/
theorem not_exists_isMasterCuboidSurfacePoint_of_basisBlockerConjecture
    (h : BasisBlockerConjecture) {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    ¬ ∃ q d : ℚ, IsMasterCuboidSurfacePoint (a : ℚ) (b : ℚ) (m : ℚ) (n : ℚ) q d := by
  rw [exists_isMasterCuboidSurfacePoint_iff ha hm]
  rintro ⟨hmh, hpc⟩
  exact not_isPerfectCuboid_of_basisBlockerConjecture h hmh hpc

/-- Conditional on `CanonicalDecompositionConjecture`, the affine surface $S$ has no rational
points with $(a, b, m, n) \in \mathbb{N}^4$ satisfying `IsEuclidPair a b` and
`IsEuclidPair m n`. -/
theorem not_exists_isMasterCuboidSurfacePoint_of_canonicalDecompositionConjecture
    (h : CanonicalDecompositionConjecture) {a b m n : ℕ}
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    ¬ ∃ q d : ℚ, IsMasterCuboidSurfacePoint (a : ℚ) (b : ℚ) (m : ℚ) (n : ℚ) q d :=
  not_exists_isMasterCuboidSurfacePoint_of_basisBlockerConjecture
    (basisBlockerConjecture_of_canonicalDecompositionConjecture h) ha hm

/-- Positive witness on $S(\mathbb{Q})$ outside the arithmetic open locus (`a = b` violates
$a > b$): $(1, 1, 2, 1, 6, 6) \in S(\mathbb{Q})$. -/
theorem isMasterCuboidSurfacePoint_1_1_2_1_6_6 :
    IsMasterCuboidSurfacePoint 1 1 2 1 6 6 := by
  rw [isMasterCuboidSurfacePoint_iff]
  norm_num

/-- On the benchmark Master-Hit $(8, 3, 5, 2)$, $q = 1492$ satisfies the first defining equation of
$S$, while no rational $d$ satisfies the space-diagonal equation $d^2 = f_1(8, 3, 5, 2)$. -/
theorem not_exists_isMasterCuboidSurfacePoint_8_3_5_2 :
    (1492 : ℚ) ^ 2 =
        (2 * 8 * 3 * (5 ^ 2 - 2 ^ 2)) ^ 2 + ((8 ^ 2 - 3 ^ 2) * (2 * 5 * 2)) ^ 2 ∧
      ¬ ∃ q d : ℚ, IsMasterCuboidSurfacePoint 8 3 5 2 q d := by
  refine ⟨by norm_num, ?_⟩
  intro hex
  have ha : IsEuclidPair 8 3 := isMasterHit_8_3_5_2.euclid_left
  have hm : IsEuclidPair 5 2 := isMasterHit_8_3_5_2.euclid_right
  have hpc := ((exists_isMasterCuboidSurfacePoint_iff ha hm).mp hex).2
  have hsq : IsSquare (spaceDiagNormF1 8 3 5 2) := isMasterHit_8_3_5_2.isPerfectCuboid_iff.mp hpc
  have hf1 : spaceDiagNormF1 8 3 5 2 = 3560089 := by
    simp only [spaceDiagNormF1_def, euclidW_def, euclidU_def, euclidV_def]
    norm_num
  rcases hsq with ⟨r, hr⟩
  rw [hf1] at hr
  have h1 : 1886 ^ 2 < r ^ 2 := by nlinarith
  have h2 : r ^ 2 < 1887 ^ 2 := by nlinarith
  have h1' : 1886 < r := by nlinarith
  have h2' : r < 1887 := by nlinarith
  omega

end EulerBrick

end
