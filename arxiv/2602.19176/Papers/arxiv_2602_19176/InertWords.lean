module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debattam Das, Krishnendu Gongopadhyay,
   Khushi Mishra, "Combinatorial Structure of Inert and Ambiguous Classes in Modular Group",
   arXiv:2602.19176 (v1), https://arxiv.org/abs/2602.19176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2602_19176.HyperbolicTrace
public import Papers.arxiv_2602_19176.WordNormalForm

/-!
# Anti-Periodic Binary Sequences and Inert `(AB)`-Words

Anti-periodic `±1` sequence spaces `T_{2t, m}` and `T_{2t}`, the inert `(AB)`-word set `𝒯_{4t}`,
divisibility of inert conjugacy-class minimal word lengths by `4`, the anti-periodicity
characterization of inert classes (Lemma 2.1 and Corollary 2.2), and cyclic-shift invariance of
`T_{2t, m}` and `T_{2t}` from Section 2 of `arXiv:2602.19176v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_19176.antiPeriodicSeqs`, `Papers.arxiv_2602_19176.inertSeqSet`,
  `Papers.arxiv_2602_19176.inertWordSet`, `Papers.arxiv_2602_19176.inertWordEquivSeq`,
  `Papers.arxiv_2602_19176.card_antiPeriodicSeqs`: anti-periodic binary sequence sets
  `T_{2t, m}`, `T_{2t}`, inert word set `𝒯_{4t}`, bijection `𝒯_{4t} ≃ T_{2t}`, and
  `|T_{2t, m}| = 2 ^ m`.
* `Papers.arxiv_2602_19176.minPeriod_dvd_and_odd_quot_of_mem_antiPeriodicSeqs`: minimal-period
  structure `2 * m₀` (`m₀ ∣ m`, `(m / m₀)` odd) for sequences in `T_{2t, m}`.
* `Papers.arxiv_2602_19176.four_dvd_conjWordLength_inert`,
  `Papers.arxiv_2602_19176.lemma_2_1_inert_antiPeriodic`,
  `Papers.arxiv_2602_19176.cor_2_2_primitive_inert_eq`: divisibility by `4` of inert word
  lengths, Lemma 2.1, and Corollary 2.2.
* `Papers.arxiv_2602_19176.deltaShift_mem_inertSeqSet_iff`,
  `Papers.arxiv_2602_19176.deltaShift_mem_inertSeqSet`: cyclic-shift lemmas on `T_{2t, m}` and
  `T_{2t}`.

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`, Section 2, lines 311–497):
  - Length divisibility by `4`, Lemma 2.1 (`\label{2.1}`), and Corollary 2.2 (`\label{2.2}`)
    (lines 318–459).
  - Sets `T_{2t, m}`, `T_{2t}`, `𝒯_{4t}`, bijection `𝒯_{4t} ≃ T_{2t}`, and cyclic-shift lemmas
    (lines 461–497).
-/

public section

namespace Papers.arxiv_2602_19176

open scoped MatrixGroups

/-- The set `T_{2t, m}` of `m`-anti-periodic `±1`-sequences on `ZMod (2 * t)`. -/
def antiPeriodicSeqs (t m : ℕ) : Set (ZMod (2 * t) → ℤ) :=
  {α ∈ signSeqs (2 * t) | ∀ i : ZMod (2 * t), α (i + (m : ZMod (2 * t))) = -α i}

/-- Membership in `antiPeriodicSeqs t m`. -/
@[simp, grind =]
theorem mem_antiPeriodicSeqs_iff {t m : ℕ} {α : ZMod (2 * t) → ℤ} :
    α ∈ antiPeriodicSeqs t m ↔
      α ∈ signSeqs (2 * t) ∧ ∀ i : ZMod (2 * t), α (i + (m : ZMod (2 * t))) = -α i := by rfl

/-- Every sequence in `antiPeriodicSeqs t m` belongs to `signSeqs (2 * t)`. -/
theorem antiPeriodicSeqs_subset_signSeqs (t m : ℕ) :
    antiPeriodicSeqs t m ⊆ signSeqs (2 * t) := fun _ h ↦ h.1

/-- The set `T_{2t} = ⋃_{m ∣ t} T_{2t, m}` of all inert `±1`-sequences of length `2 * t`. -/
def inertSeqSet (t : ℕ) : Set (ZMod (2 * t) → ℤ) :=
  ⋃ m ∈ t.divisors, antiPeriodicSeqs t m

/-- Membership in `inertSeqSet t`. -/
@[simp, grind =]
theorem mem_inertSeqSet_iff {t : ℕ} {α : ZMod (2 * t) → ℤ} :
    α ∈ inertSeqSet t ↔ ∃ m ∈ t.divisors, α ∈ antiPeriodicSeqs t m := by
  simp only [inertSeqSet, Set.mem_iUnion, exists_prop]

/-- Divisibility characterization of `inertSeqSet t` for `1 ≤ t`. -/
theorem mem_inertSeqSet_iff_dvd {t : ℕ} (ht : 1 ≤ t) {α : ZMod (2 * t) → ℤ} :
    α ∈ inertSeqSet t ↔ ∃ m : ℕ, m ∣ t ∧ α ∈ antiPeriodicSeqs t m := by
  rw [mem_inertSeqSet_iff]
  have ht0 : t ≠ 0 := by omega
  simp [Nat.mem_divisors, ht0]

/-- Every sequence in `inertSeqSet t` belongs to `signSeqs (2 * t)`. -/
theorem inertSeqSet_subset_signSeqs (t : ℕ) : inertSeqSet t ⊆ signSeqs (2 * t) := by
  intro α hα
  obtain ⟨m, _, hm⟩ := mem_inertSeqSet_iff.mp hα
  exact (mem_antiPeriodicSeqs_iff.mp hm).1

/-- The set `𝒯_{4t}` of cyclically reduced inert `(AB)`-words of word length `4 * t`. -/
def inertWordSet (t : ℕ) : Set PSL(2, ℤ) :=
  abWord (2 * t) '' inertSeqSet t

/-- Membership in `inertWordSet t`. -/
@[simp, grind =]
theorem mem_inertWordSet_iff {t : ℕ} {γ : PSL(2, ℤ)} :
    γ ∈ inertWordSet t ↔ ∃ α ∈ inertSeqSet t, abWord (2 * t) α = γ := by rfl

/-- Canonical bijection `𝒯_{4t} ≃ T_{2t}` between inert `(AB)`-words of length `4 * t` and
anti-periodic `±1`-sequences of length `2 * t` (`1 ≤ t`). -/
noncomputable def inertWordEquivSeq {t : ℕ} (ht : 1 ≤ t) : inertWordSet t ≃ inertSeqSet t :=
  (Equiv.Set.imageOfInjOn (abWord (2 * t)) (inertSeqSet t)
    ((abWord_injOn_signSeqs (by omega : 1 ≤ 2 * t)).mono (inertSeqSet_subset_signSeqs t))).symm

/-- Inverse evaluation of `inertWordEquivSeq` via `abWord (2 * t)`. -/
@[simp]
theorem inertWordEquivSeq_symm_coe {t : ℕ} (ht : 1 ≤ t) (α : inertSeqSet t) :
    ((inertWordEquivSeq ht).symm α : PSL(2, ℤ)) = abWord (2 * t) α.1 := by
  dsimp only [inertWordEquivSeq, Equiv.symm_symm]
  rfl

/-- Forward compatibility `abWord (2 * t) (inertWordEquivSeq ht w) = w`. -/
@[simp]
theorem abWord_inertWordEquivSeq {t : ℕ} (ht : 1 ≤ t) (w : inertWordSet t) :
    abWord (2 * t) (inertWordEquivSeq ht w).1 = w.1 := by
  have h := (inertWordEquivSeq ht).symm_apply_apply w
  exact congr_arg Subtype.val h

/-! ### Iterated anti-periodicity, cardinality `2 ^ m`, and minimal period -/

private lemma neg_one_pow_eq_one_or_neg_one (n : ℕ) :
    (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
  rcases Nat.even_or_odd n with he | ho
  · exact Or.inl he.neg_one_pow
  · exact Or.inr ho.neg_one_pow

/-- Natural-multiple iteration of anti-periodicity: `α(i + b * m) = (-1)^b α(i)`. -/
theorem antiPeriodic_add_nat_mul {t m : ℕ} {α : ZMod (2 * t) → ℤ}
    (hα : α ∈ antiPeriodicSeqs t m) (b : ℕ) (i : ZMod (2 * t)) :
    α (i + (b : ZMod (2 * t)) * (m : ZMod (2 * t))) = (-1 : ℤ) ^ b * α i := by
  have hα' := (mem_antiPeriodicSeqs_iff.mp hα).2
  induction b with
  | zero => simp
  | succ b ih =>
    have hstep : i + ((b + 1 : ℕ) : ZMod (2 * t)) * (m : ZMod (2 * t)) =
        (i + (b : ZMod (2 * t)) * (m : ZMod (2 * t))) + (m : ZMod (2 * t)) := by
      push_cast; ring
    rw [hstep, hα', ih, pow_succ]
    ring

/-- Integer-multiple iteration of anti-periodicity: `α(i + b * m) = (-1)^b α(i)` (`main.tex`
line 497). -/
theorem antiPeriodic_add_int_mul {t m : ℕ} {α : ZMod (2 * t) → ℤ}
    (hα : α ∈ antiPeriodicSeqs t m) (b : ℤ) (i : ZMod (2 * t)) :
    α (i + (b : ZMod (2 * t)) * (m : ZMod (2 * t))) = (b.negOnePow : ℤ) * α i := by
  cases b with
  | ofNat n =>
    change α (i + ((n : ℤ) : ZMod (2 * t)) * (m : ZMod (2 * t))) =
      ((n : ℤ).negOnePow : ℤ) * α i
    rw [Int.cast_natCast, Int.coe_negOnePow_natCast]
    exact antiPeriodic_add_nat_mul hα n i
  | negSucc n =>
    set j : ZMod (2 * t) := i + (Int.negSucc n : ZMod (2 * t)) * (m : ZMod (2 * t))
    have hj : j + ((n + 1 : ℕ) : ZMod (2 * t)) * (m : ZMod (2 * t)) = i := by
      have hz : Int.negSucc n + (n + 1 : ℕ) = 0 := by omega
      have hcast := congr_arg (Int.cast : ℤ → ZMod (2 * t)) hz
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_zero] at hcast
      calc j + ((n + 1 : ℕ) : ZMod (2 * t)) * (m : ZMod (2 * t))
          = i + ((Int.negSucc n : ZMod (2 * t)) + ((n + 1 : ℕ) : ZMod (2 * t))) *
              (m : ZMod (2 * t)) := by simp only [j]; ring
        _ = i := by rw [hcast, zero_mul, add_zero]
    have hback := antiPeriodic_add_nat_mul hα (n + 1) j
    rw [hj] at hback
    have hneg : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg, Int.negOnePow_neg, Int.coe_negOnePow_natCast, hback, ← mul_assoc, ← pow_add,
      show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul]
    simp

/-- Every `m`-anti-periodic sequence on `ZMod (2 * t)` has period `2 * m`. -/
theorem isPeriodicSeq_two_mul_of_mem_antiPeriodicSeqs {t m : ℕ} {α : ZMod (2 * t) → ℤ}
    (hα : α ∈ antiPeriodicSeqs t m) : IsPeriodicSeq (2 * m) α := by
  rw [isPeriodicSeq_iff]
  intro i
  have h := antiPeriodic_add_nat_mul hα 2 i
  simpa [Nat.cast_mul] using h

/-- If `k ∣ m` with `m / k` odd, then `T_{2t, k} ⊆ T_{2t, m}`. -/
theorem antiPeriodicSeqs_subset_of_dvd_odd {t k m : ℕ} (hk : k ∣ m) (hodd : Odd (m / k)) :
    antiPeriodicSeqs t k ⊆ antiPeriodicSeqs t m := by
  intro α hα
  rw [mem_antiPeriodicSeqs_iff]
  refine ⟨(mem_antiPeriodicSeqs_iff.mp hα).1, fun i ↦ ?_⟩
  have hm_eq : (m : ZMod (2 * t)) = ((m / k : ℕ) : ZMod (2 * t)) * (k : ZMod (2 * t)) := by
    have hnat : m = (m / k) * k := (Nat.div_mul_cancel hk).symm
    have hcast := congr_arg (Nat.cast : ℕ → ZMod (2 * t)) hnat
    simpa [Nat.cast_mul] using hcast
  rw [hm_eq, antiPeriodic_add_nat_mul hα (m / k) i, hodd.neg_one_pow]
  ring

private def boolFunToAntiPeriodic {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t)
    (f : Fin m → Bool) : ZMod (2 * t) → ℤ :=
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm ht
  fun i ↦ (-1 : ℤ) ^ (i.val / m) * if f ⟨i.val % m, Nat.mod_lt _ hm_pos⟩ then 1 else -1

private lemma boolFunToAntiPeriodic_mem {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t)
    (f : Fin m → Bool) : boolFunToAntiPeriodic ht hm f ∈ antiPeriodicSeqs t m := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm ht
  have hm_le : m ≤ t := Nat.le_of_dvd ht hm
  obtain ⟨q, hq⟩ := hm
  rw [mem_antiPeriodicSeqs_iff]
  refine ⟨mem_signSeqs_iff.mpr fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp [boolFunToAntiPeriodic]
    rcases neg_one_pow_eq_one_or_neg_one (i.val / m) with hp | hp <;>
      cases f ⟨i.val % m, Nat.mod_lt _ hm_pos⟩ <;> simp [hp]
  · dsimp [boolFunToAntiPeriodic]
    have hcast : i + (m : ZMod (2 * t)) = ((i.val + m : ℕ) : ZMod (2 * t)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    have hval : (i + (m : ZMod (2 * t))).val = (i.val + m) % (2 * t) := by
      rw [hcast, ZMod.val_natCast]
    have hi_lt : i.val < 2 * t := ZMod.val_lt i
    by_cases hlt : i.val + m < 2 * t
    · have hmod2t : (i.val + m) % (2 * t) = i.val + m := Nat.mod_eq_of_lt hlt
      have hdiv : (i.val + m) / m = i.val / m + 1 := Nat.add_div_right i.val hm_pos
      have hrem : (i.val + m) % m = i.val % m := Nat.add_mod_right i.val m
      simp only [hval, hmod2t, hdiv, hrem, pow_succ]
      ring
    · have hge : 2 * t ≤ i.val + m := Nat.le_of_not_lt hlt
      set u := i.val + m - 2 * t
      have hu_lt : u < 2 * t := by omega
      have hmod2t : (i.val + m) % (2 * t) = u := by
        have heq : i.val + m = u + 2 * t := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
      have hu_add : i.val + m = u + m * (2 * q) := by
        have h2t : 2 * t = m * (2 * q) := by linarith
        omega
      have hrem : u % m = i.val % m := by
        calc u % m = (u + m * (2 * q)) % m := (Nat.add_mul_mod_self_left u m (2 * q)).symm
          _ = (i.val + m) % m := by rw [← hu_add]
          _ = i.val % m := Nat.add_mod_right i.val m
      have hdiv_eq : i.val / m + 1 = u / m + 2 * q := by
        calc i.val / m + 1 = (i.val + m) / m := (Nat.add_div_right i.val hm_pos).symm
          _ = (u + m * (2 * q)) / m := by rw [hu_add]
          _ = u / m + 2 * q := Nat.add_mul_div_left u (2 * q) hm_pos
      have hpow : (-1 : ℤ) ^ (u / m) = -((-1 : ℤ) ^ (i.val / m)) := by
        have hp1 : (-1 : ℤ) ^ (u / m + 2 * q) = (-1 : ℤ) ^ (u / m) := by
          rw [pow_add, pow_mul]; simp
        rw [← hp1, ← hdiv_eq, pow_succ]
        ring
      simp only [hval, hmod2t, hrem, hpow]
      ring

private def boolFunEquivAntiPeriodicSeqs {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    (Fin m → Bool) ≃ antiPeriodicSeqs t m where
  toFun f := ⟨boolFunToAntiPeriodic ht hm f, boolFunToAntiPeriodic_mem ht hm f⟩
  invFun α j := decide (α.1 (j.val : ZMod (2 * t)) = 1)
  left_inv f := by
    have : NeZero (2 * t) := ⟨by omega⟩
    have hm_le : m ≤ t := Nat.le_of_dvd ht hm
    ext j
    have hj_lt : j.val < 2 * t := by omega
    have hval : ((j.val : ZMod (2 * t))).val = j.val := ZMod.val_natCast_of_lt hj_lt
    have hdiv : j.val / m = 0 := Nat.div_eq_of_lt j.2
    have hrem : j.val % m = j.val := Nat.mod_eq_of_lt j.2
    dsimp [boolFunToAntiPeriodic]
    simp only [hval, hdiv, pow_zero, one_mul]
    have hfin : (⟨j.val % m, Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hm ht)⟩ : Fin m) = j := by
      ext; exact hrem
    rw [hfin]
    cases f j <;> simp
  right_inv α := by
    have : NeZero (2 * t) := ⟨by omega⟩
    ext i
    dsimp [boolFunToAntiPeriodic]
    have hdecomp : i = ((i.val % m : ℕ) : ZMod (2 * t)) +
        ((i.val / m : ℕ) : ZMod (2 * t)) * (m : ZMod (2 * t)) := by
      have hnat : i.val = i.val % m + (i.val / m) * m := (Nat.mod_add_div' i.val m).symm
      have hcast := congr_arg (Nat.cast : ℕ → ZMod (2 * t)) hnat
      simpa only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] using hcast
    have hstep := antiPeriodic_add_nat_mul α.2 (i.val / m) ((i.val % m : ℕ) : ZMod (2 * t))
    rw [← hdecomp] at hstep
    rw [hstep]
    have hsign := mem_signSeqs_iff.mp (mem_antiPeriodicSeqs_iff.mp α.2).1
      ((i.val % m : ℕ) : ZMod (2 * t))
    rcases hsign with h1 | hneg1
    · simp [h1]
    · simp [hneg1]

/-- For `1 ≤ t` and `m ∣ t`, `antiPeriodicSeqs t m` (`T_{2t, m}`) has exact cardinality `2 ^ m`. -/
theorem card_antiPeriodicSeqs {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    Nat.card (antiPeriodicSeqs t m) = 2 ^ m := by
  rw [← Nat.card_congr (boolFunEquivAntiPeriodicSeqs ht hm)]
  simp

/-- Minimal-period structure of anti-periodic sequences: every `α ∈ T_{2t, m}` (`1 ≤ t`, `m ∣ t`)
has minimal period `2 * m₀` for some `m₀ ∣ m` with `m / m₀` odd and `α ∈ T_{2t, m₀}`. -/
theorem minPeriod_dvd_and_odd_quot_of_mem_antiPeriodicSeqs {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t)
    {α : ZMod (2 * t) → ℤ} (hα : α ∈ antiPeriodicSeqs t m) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ m₀ ∣ m ∧ Odd (m / m₀) ∧ minPeriod α = 2 * m₀ ∧
      α ∈ antiPeriodicSeqs t m₀ := by
  have h2t : 1 ≤ 2 * t := by omega
  have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm ht
  have hα' := mem_antiPeriodicSeqs_iff.mp hα
  set d := minPeriod α
  have hd_pos : 1 ≤ d := minPeriod_pos h2t α
  have hd_per : IsPeriodicSeq d α := isPeriodicSeq_minPeriod h2t α
  have hd_dvd_2m : d ∣ 2 * m :=
    (minPeriod_dvd_iff h2t (by omega) (Nat.mul_dvd_mul_left 2 hm)).mpr
      (isPeriodicSeq_two_mul_of_mem_antiPeriodicSeqs hα)
  have hd_not_dvd_m : ¬ (d ∣ m) := by
    intro hdm
    have hper_m := isPeriodicSeq_iff.mp
      ((minPeriod_dvd_iff h2t hm_pos (hm.trans (dvd_mul_left t 2))).mp hdm)
    have h1 := hper_m 0
    have h2 := hα'.2 0
    have h0 : α 0 ≠ 0 := apply_ne_zero_of_mem_signSeqs hα'.1 0
    omega
  obtain ⟨q, hq⟩ := hd_dvd_2m
  have hodd_q : Odd q := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k, rfl⟩
    apply hd_not_dvd_m
    have hmul : 2 * m = 2 * (d * k) := by linarith
    exact ⟨k, mul_left_cancel₀ (by decide) hmul⟩
  have heven_d : Even d := by
    rw [← Nat.not_odd_iff_even]
    intro hodd_d
    have hodd_2m : Odd (2 * m) := hq ▸ hodd_d.mul hodd_q
    obtain ⟨u, hu⟩ := hodd_2m
    omega
  obtain ⟨m₀, hm₀_eq⟩ := heven_d
  have hd_eq : d = 2 * m₀ := by omega
  have hm₀_pos : 1 ≤ m₀ := by omega
  have hm_eq : m = m₀ * q := by nlinarith
  have hm₀_dvd : m₀ ∣ m := ⟨q, hm_eq⟩
  have hdiv_eq : m / m₀ = q := Nat.div_eq_of_eq_mul_right (by omega) hm_eq
  refine ⟨m₀, hm₀_pos, hm₀_dvd, hdiv_eq ▸ hodd_q, hd_eq, mem_antiPeriodicSeqs_iff.mpr ⟨hα'.1,
    fun i ↦ ?_⟩⟩
  obtain ⟨u, rfl⟩ := hodd_q
  have hm_cast : (m : ZMod (2 * t)) = (m₀ : ZMod (2 * t)) + (u : ℤ) * (d : ZMod (2 * t)) := by
    have hnat : m = m₀ + u * d := by nlinarith
    calc (m : ZMod (2 * t)) = ((m₀ + u * d : ℕ) : ZMod (2 * t)) := by rw [hnat]
      _ = (m₀ : ZMod (2 * t)) + (u : ℤ) * (d : ZMod (2 * t)) := by push_cast; ring
  have hstep := hα'.2 i
  rw [hm_cast, ← add_assoc, hd_per.add_int_mul] at hstep
  exact hstep

/-! ### Divisibility by `4`, Lemma 2.1, Corollary 2.2, and cyclic-shift lemmas -/

private lemma shift_antiPeriodic_even_len {N : ℕ} {α : ZMod N → ℤ}
    (hα : α ∈ signSeqs N) {s : ZMod N} (hs : ∀ i : ZMod N, α (i + s) = -α i) : Even N := by
  have hiter : ∀ b : ℕ, ∀ i : ZMod N, α (i + (b : ZMod N) * s) = (-1 : ℤ) ^ b * α i := fun b ↦ by
    induction b with
    | zero => intro i; simp
    | succ b ih =>
      intro i
      have hstep : i + ((b + 1 : ℕ) : ZMod N) * s = (i + (b : ZMod N) * s) + s := by
        push_cast; ring
      rw [hstep, hs, ih, pow_succ]
      ring
  have hN_step := hiter N 0
  rw [ZMod.natCast_self, zero_mul, add_zero] at hN_step
  have h0 : α 0 ≠ 0 := apply_ne_zero_of_mem_signSeqs hα 0
  rw [← Nat.not_odd_iff_even]
  intro hodd
  rw [hodd.neg_one_pow] at hN_step
  omega

/-- Every inert hyperbolic conjugacy class in `PSL(2, ℤ)` has minimal word length divisible by `4`
(`main.tex` Section 2, lines 318–331). -/
theorem four_dvd_conjWordLength_inert {c : ConjClasses PSL(2, ℤ)} (hc : c ∈ inertClasses) :
    4 ∣ conjWordLength c := by
  rcases mem_inertClasses_iff.mp hc with ⟨hc_hyp, hfix⟩
  obtain ⟨N, hN, α, hα, rfl⟩ := exists_abWord_of_isHyperbolicClass hc_hyp
  rw [conjPhiW_mk_abWord, eq_comm, ConjClasses.mk_eq_mk_iff_isConj] at hfix
  obtain ⟨k, hk⟩ := (isConj_abWord_iff hN hα (neg_mem_signSeqs hα)).mp hfix
  have hs : ∀ i : ZMod N, α (i + (-(k : ZMod N))) = -α i := fun i ↦ by
    have hi := congr_fun hk.symm i
    simpa [deltaShift_apply, sub_eq_add_neg] using hi
  obtain ⟨t, ht⟩ := shift_antiPeriodic_even_len hα hs
  rw [conjWordLength_mk_abWord hα]
  exact ⟨t, by omega⟩

/-- If `4` does not divide `k`, then `inertClassesExact k` (`ℐ_k`) is empty. -/
theorem inertClassesExact_eq_empty_of_not_four_dvd {k : ℕ} (hk : ¬ (4 ∣ k)) :
    inertClassesExact k = ∅ := by
  ext c
  simp only [mem_inertClassesExact_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hc hlen
  exact hk (hlen ▸ four_dvd_conjWordLength_inert hc)

/-- There are no inert hyperbolic conjugacy classes of minimal word length `0`. -/
@[simp]
theorem inertClassesExact_zero : inertClassesExact 0 = ∅ := by
  ext c
  simp only [mem_inertClassesExact_iff, conjWordLength_eq_zero_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro hc rfl
  exact not_isHyperbolicPSL_one ((isHyperbolicClass_mk 1).mp (mem_inertClasses_iff.mp hc).1)

private lemma exists_dvd_antiPeriodic_of_shift {t : ℕ} (ht : 1 ≤ t) {α : ZMod (2 * t) → ℤ}
    (hα : α ∈ signSeqs (2 * t)) {r : ℕ}
    (hr : ∀ i : ZMod (2 * t), α (i + (r : ZMod (2 * t))) = -α i) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ t ∧ m ∣ t ∧ α ∈ antiPeriodicSeqs t m := by
  set g := Nat.gcd r (2 * t)
  have hg_pos : 1 ≤ g :=
    Nat.pos_of_ne_zero (by intro hg0; have := Nat.gcd_eq_zero_iff.mp hg0; omega)
  have hg_dvd_2t : g ∣ 2 * t := Nat.gcd_dvd_right r (2 * t)
  have hiter_nat : ∀ b : ℕ, ∀ i : ZMod (2 * t),
      α (i + (b : ZMod (2 * t)) * (r : ZMod (2 * t))) = (-1 : ℤ) ^ b * α i := fun b ↦ by
    induction b with
    | zero => intro i; simp
    | succ b ih =>
      intro i
      have hstep : i + ((b + 1 : ℕ) : ZMod (2 * t)) * (r : ZMod (2 * t)) =
          (i + (b : ZMod (2 * t)) * (r : ZMod (2 * t))) + (r : ZMod (2 * t)) := by
        push_cast; ring
      rw [hstep, hr, ih, pow_succ]
      ring
  have hiter_int : ∀ b : ℤ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ i : ZMod (2 * t), α (i + (b : ZMod (2 * t)) * (r : ZMod (2 * t))) = ε * α i := fun b ↦ by
    cases b with
    | ofNat n =>
      refine ⟨(-1 : ℤ) ^ n, neg_one_pow_eq_one_or_neg_one n, fun i ↦ ?_⟩
      simpa using hiter_nat n i
    | negSucc n =>
      refine ⟨(-1 : ℤ) ^ (n + 1), neg_one_pow_eq_one_or_neg_one (n + 1), fun i ↦ ?_⟩
      set j : ZMod (2 * t) := i + (Int.negSucc n : ZMod (2 * t)) * (r : ZMod (2 * t))
      have hj : j + ((n + 1 : ℕ) : ZMod (2 * t)) * (r : ZMod (2 * t)) = i := by
        have hz : Int.negSucc n + (n + 1 : ℕ) = 0 := by omega
        have hcast := congr_arg (Int.cast : ℤ → ZMod (2 * t)) hz
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_zero] at hcast
        calc j + ((n + 1 : ℕ) : ZMod (2 * t)) * (r : ZMod (2 * t))
            = i + ((Int.negSucc n : ZMod (2 * t)) + ((n + 1 : ℕ) : ZMod (2 * t))) *
                (r : ZMod (2 * t)) := by simp only [j]; ring
          _ = i := by rw [hcast, zero_mul, add_zero]
      have hback := hiter_nat (n + 1) j
      rw [hj] at hback
      rw [hback, ← mul_assoc, ← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul]
      simp
  have hbez : (g : ZMod (2 * t)) =
      (r.gcdA (2 * t) : ZMod (2 * t)) * (r : ZMod (2 * t)) := by
    have hz : (g : ℤ) = r * r.gcdA (2 * t) + (2 * t : ℕ) * r.gcdB (2 * t) :=
      Nat.gcd_eq_gcd_ab r (2 * t)
    have hcast := congr_arg (Int.cast : ℤ → ZMod (2 * t)) hz
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero] at hcast
    calc (g : ZMod (2 * t)) = (r : ZMod (2 * t)) * (r.gcdA (2 * t) : ZMod (2 * t)) := hcast
      _ = (r.gcdA (2 * t) : ZMod (2 * t)) * (r : ZMod (2 * t)) := mul_comm _ _
  obtain ⟨ε, hε_pm, hε_eq⟩ := hiter_int (r.gcdA (2 * t))
  have hαg : ∀ i : ZMod (2 * t), α (i + (g : ZMod (2 * t))) = -α i := by
    rcases hε_pm with rfl | rfl
    · exfalso
      have hper_g : IsPeriodicSeq g α :=
        isPeriodicSeq_iff.mpr fun i ↦ by rw [hbez, hε_eq i, one_mul]
      obtain ⟨q, hq⟩ := Nat.gcd_dvd_left r (2 * t)
      have hper_r := hper_g.add_int_mul q 0
      have hrcast : (q : ZMod (2 * t)) * (g : ZMod (2 * t)) = (r : ZMod (2 * t)) := by
        have hnat : q * g = r := by rw [hq, mul_comm]
        have hcast := congr_arg (Nat.cast : ℕ → ZMod (2 * t)) hnat
        simpa [Nat.cast_mul] using hcast
      have hper_r' : α (0 + (q : ZMod (2 * t)) * (g : ZMod (2 * t))) = α 0 := by
        simpa only [Int.cast_natCast] using hper_r
      rw [hrcast] at hper_r'
      have hr0 := hr 0
      have h0 := apply_ne_zero_of_mem_signSeqs hα 0
      omega
    · intro i
      rw [hbez, hε_eq i]
      ring
  have hmem_g : α ∈ antiPeriodicSeqs t g := mem_antiPeriodicSeqs_iff.mpr ⟨hα, hαg⟩
  obtain ⟨w, hw⟩ := hg_dvd_2t
  have hw_step := antiPeriodic_add_nat_mul hmem_g w 0
  have hw_zero : (w : ZMod (2 * t)) * (g : ZMod (2 * t)) = 0 := by
    have hnat : w * g = 2 * t := by rw [hw, mul_comm]
    calc (w : ZMod (2 * t)) * (g : ZMod (2 * t))
        = ((w * g : ℕ) : ZMod (2 * t)) := by push_cast; rfl
      _ = 0 := by rw [hnat, ZMod.natCast_self]
  rw [hw_zero, add_zero] at hw_step
  have heven_w : Even w := by
    by_contra hnot
    have hodd_w : Odd w := Nat.not_even_iff_odd.mp hnot
    rw [hodd_w.neg_one_pow] at hw_step
    have h0 := apply_ne_zero_of_mem_signSeqs hα 0
    omega
  obtain ⟨u, rfl⟩ := heven_w
  have hg_dvd_t : g ∣ t := ⟨u, by
    have hmul : 2 * t = 2 * (g * u) := by linarith
    exact mul_left_cancel₀ (by decide) hmul⟩
  exact ⟨g, hg_pos, Nat.le_of_dvd ht hg_dvd_t, hg_dvd_t, hmem_g⟩

private lemma abWord_eq_pow_of_isPeriodicSeq {N M q : ℕ} (hM : 1 ≤ M) (hN : N = q * M)
    {α : ZMod N → ℤ} (hper : IsPeriodicSeq M α) :
    abWord N α = (abWord M (fun j : ZMod M ↦ α (j.val : ZMod N))) ^ q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [zero_mul] at hN
    subst hN
    simp [abWord_zero]
  · subst hN
    have : NeZero M := ⟨by omega⟩
    set β : ZMod M → ℤ := fun j ↦ α (j.val : ZMod (q * M))
    rw [abWord_pow]
    have : NeZero (q * M) := ⟨Nat.mul_ne_zero hq0 (by omega)⟩
    congr 1
    ext i
    have hi : i = (i.val : ZMod (q * M)) := (ZMod.natCast_zmod_val i).symm
    rw [hi, repeatSeq_natCast]
    dsimp [β]
    have hmod : ((i.val : ZMod M)).val = i.val % M := ZMod.val_natCast (n := M) i.val
    rw [hmod]
    have hdiv : (i.val : ZMod (q * M)) =
        ((i.val % M : ℕ) : ZMod (q * M)) + ((i.val / M : ℕ) : ℤ) * (M : ZMod (q * M)) := by
      have hnat : i.val = i.val % M + (i.val / M) * M := (Nat.mod_add_div' i.val M).symm
      have hcast := congr_arg (Nat.cast : ℕ → ZMod (q * M)) hnat
      simpa only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast] using hcast
    rw [hdiv, hper.add_int_mul]

/-- **Lemma 2.1** (`\label{2.1}`, `main.tex` lines 333–355): if an `(AB)`-word `abWord (2 * t) α`
(`1 ≤ t`, `α ∈ signSeqs (2 * t)`) represents an inert conjugacy class in `ℐ_{4t}`, then there
exists a divisor `m ∣ t` (`1 ≤ m ≤ t`) such that `α ∈ T_{2t, m}`, `α` has period `2 * m`, and
`abWord (2 * t) α` is the `(t / m)`-th power of an `(AB)`-word of block length `2 * m`. -/
theorem lemma_2_1_inert_antiPeriodic {t : ℕ} (ht : 1 ≤ t) {α : ZMod (2 * t) → ℤ}
    (hα : α ∈ signSeqs (2 * t))
    (hinert : ConjClasses.mk (abWord (2 * t) α) ∈ inertClassesExact (4 * t)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ t ∧ m ∣ t ∧ α ∈ antiPeriodicSeqs t m ∧ IsPeriodicSeq (2 * m) α ∧
      ∃ β ∈ signSeqs (2 * m), abWord (2 * t) α = (abWord (2 * m) β) ^ (t / m) := by
  have h2t : 1 ≤ 2 * t := by omega
  have : NeZero (2 * t) := ⟨by omega⟩
  have hfix : conjPhiW (ConjClasses.mk (abWord (2 * t) α)) = ConjClasses.mk (abWord (2 * t) α) :=
    (mem_inertClasses_iff.mp (mem_inertClassesExact_iff.mp hinert).1).2
  rw [conjPhiW_mk_abWord, eq_comm, ConjClasses.mk_eq_mk_iff_isConj] at hfix
  obtain ⟨k, hk⟩ := (isConj_abWord_iff h2t hα (neg_mem_signSeqs hα)).mp hfix
  set r := (-(k : ZMod (2 * t))).val
  have hr : ∀ i : ZMod (2 * t), α (i + (r : ZMod (2 * t))) = -α i := fun i ↦ by
    have hi := congr_fun hk.symm i
    have hrcast : (r : ZMod (2 * t)) = -(k : ZMod (2 * t)) := ZMod.natCast_zmod_val _
    rw [hrcast, ← sub_eq_add_neg]
    simpa [deltaShift_apply] using hi
  obtain ⟨m, hm1, hmt, hmdvd, hαm⟩ := exists_dvd_antiPeriodic_of_shift ht hα hr
  have hper : IsPeriodicSeq (2 * m) α := isPeriodicSeq_two_mul_of_mem_antiPeriodicSeqs hαm
  refine ⟨m, hm1, hmt, hmdvd, hαm, hper, fun j ↦ α (j.val : ZMod (2 * t)),
    mem_signSeqs_iff.mpr fun j ↦ mem_signSeqs_iff.mp hα (j.val : ZMod (2 * t)), ?_⟩
  have hmul : 2 * t = (t / m) * (2 * m) := by
    have htm : (t / m) * m = t := Nat.div_mul_cancel hmdvd
    linarith
  exact abWord_eq_pow_of_isPeriodicSeq (by omega) hmul hper

/-- Converse of Lemma 2.1: for `1 ≤ t` and every `α ∈ inertSeqSet t`, `[abWord (2 * t) α]` belongs
to `inertClassesExact (4 * t)` (`ℐ_{4t}`). -/
theorem mk_abWord_mem_inertClassesExact_of_mem_inertSeqSet {t : ℕ} (ht : 1 ≤ t)
    {α : ZMod (2 * t) → ℤ} (hα : α ∈ inertSeqSet t) :
    ConjClasses.mk (abWord (2 * t) α) ∈ inertClassesExact (4 * t) := by
  obtain ⟨m, _, hαm⟩ := (mem_inertSeqSet_iff_dvd ht).mp hα
  have hαm' := mem_antiPeriodicSeqs_iff.mp hαm
  have h2t : 1 ≤ 2 * t := by omega
  refine mem_inertClassesExact_iff.mpr ⟨mem_inertClasses_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [isHyperbolicClass_mk, isHyperbolicPSL_abWord_iff h2t hαm'.1]
    refine ⟨0, (m : ZMod (2 * t)), ?_⟩
    have hm0 := hαm'.2 0
    rw [zero_add] at hm0
    have h0 := apply_ne_zero_of_mem_signSeqs hαm'.1 0
    omega
  · rw [conjPhiW_mk_abWord, ConjClasses.mk_eq_mk_iff_isConj]
    have hshift : deltaShift (m : ℤ) α = -α := by
      ext i
      have hi := hαm'.2 (i - (m : ZMod (2 * t)))
      rw [sub_add_cancel] at hi
      simp only [deltaShift_apply, Pi.neg_apply, Int.cast_natCast]
      omega
    exact hshift ▸ (isConj_abWord_deltaShift (2 * t) (m : ℤ) α).symm
  · rw [conjWordLength_mk_abWord hαm'.1]
    ring

/-- Exact characterization of `inertClassesExact (4 * t)` (`1 ≤ t`) as conjugacy classes of words
`abWord (2 * t) α` with `α ∈ inertSeqSet t`. -/
theorem mem_inertClassesExact_four_mul_iff {t : ℕ} (ht : 1 ≤ t) {c : ConjClasses PSL(2, ℤ)} :
    c ∈ inertClassesExact (4 * t) ↔
      ∃ α ∈ inertSeqSet t, c = ConjClasses.mk (abWord (2 * t) α) := by
  refine ⟨fun hc ↦ ?_, fun ⟨α, hα, hceq⟩ ↦
    hceq ▸ mk_abWord_mem_inertClassesExact_of_mem_inertSeqSet ht hα⟩
  have hc' := mem_inertClassesExact_iff.mp hc
  obtain ⟨N, _, α, hα, rfl⟩ :=
    exists_abWord_of_isHyperbolicClass (mem_inertClasses_iff.mp hc'.1).1
  have hlen := hc'.2
  rw [conjWordLength_mk_abWord hα] at hlen
  have hN : N = 2 * t := by omega
  subst hN
  obtain ⟨m, _, _, hmdvd, hαm, _, _⟩ := lemma_2_1_inert_antiPeriodic ht hα hc
  exact ⟨α, (mem_inertSeqSet_iff_dvd ht).mpr ⟨m, hmdvd, hαm⟩, rfl⟩

/-- **Corollary 2.2** (`\label{2.2}`, `main.tex` lines 456–459): if `[abWord (2 * t) α]` is
primitive hyperbolic and `α ∈ T_{2t, m}` for a divisor `m ∣ t` (`1 ≤ t`), then `m = t`. -/
theorem cor_2_2_primitive_inert_eq {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t)
    {α : ZMod (2 * t) → ℤ} (hα : α ∈ antiPeriodicSeqs t m)
    (hprim : IsPrimitiveHyperbolicClass (ConjClasses.mk (abWord (2 * t) α))) : m = t := by
  have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm ht
  by_contra hne
  have hq_ge : 2 ≤ t / m := by
    obtain ⟨q, hq⟩ := hm
    have hdiv : t / m = q := Nat.div_eq_of_eq_mul_right hm_pos hq
    rcases q with _ | _ | q'
    · rw [mul_zero] at hq; omega
    · simp only [Nat.zero_add, mul_one] at hq; exact absurd hq.symm hne
    · omega
  have hmul : 2 * t = (t / m) * (2 * m) := by
    have htm : (t / m) * m = t := Nat.div_mul_cancel hm
    linarith
  have hpow := abWord_eq_pow_of_isPeriodicSeq (by omega : 1 ≤ 2 * m) hmul
    (isPeriodicSeq_two_mul_of_mem_antiPeriodicSeqs hα)
  exact (isPrimitiveHyperbolic_iff.mp ((isPrimitiveHyperbolicClass_mk _).mp hprim)).2
    (abWord (2 * m) (fun j ↦ α (j.val : ZMod (2 * t)))) (t / m) hq_ge hpow.symm

/-- Cyclic shifts `δ^k` preserve `antiPeriodicSeqs t m` (`T_{2t, m}`). -/
theorem deltaShift_mem_antiPeriodicSeqs {t m : ℕ} (k : ℤ) {α : ZMod (2 * t) → ℤ}
    (hα : α ∈ antiPeriodicSeqs t m) : deltaShift k α ∈ antiPeriodicSeqs t m := by
  have hα' := mem_antiPeriodicSeqs_iff.mp hα
  refine mem_antiPeriodicSeqs_iff.mpr ⟨(mem_signSeqs_deltaShift_iff k).mpr hα'.1, fun i ↦ ?_⟩
  simp only [deltaShift_apply]
  have harg : i + (m : ZMod (2 * t)) - k = (i - k) + (m : ZMod (2 * t)) := by ring
  rw [harg, hα'.2]

/-- Cyclic-shift invariance equivalence for `antiPeriodicSeqs t m`. -/
@[grind =]
theorem mem_antiPeriodicSeqs_deltaShift_iff {t m : ℕ} (k : ℤ) {α : ZMod (2 * t) → ℤ} :
    deltaShift k α ∈ antiPeriodicSeqs t m ↔ α ∈ antiPeriodicSeqs t m := by
  refine ⟨fun h ↦ ?_, deltaShift_mem_antiPeriodicSeqs k⟩
  have h' := deltaShift_mem_antiPeriodicSeqs (-k) h
  rwa [← deltaShift_add, neg_add_cancel, deltaShift_zero] at h'

/-- First unnumbered cyclic-shift lemma (`main.tex` lines 479–482): for `1 ≤ t`, `k : ℤ`, and
`α ∈ X_{2t}`, `δ^k(α) ∈ T_{2t}` if and only if there exists `m ∣ t` such that
`α(i - k) = -α(m + i - k)` for all `i`. -/
theorem deltaShift_mem_inertSeqSet_iff {t : ℕ} (ht : 1 ≤ t) (k : ℤ) {α : ZMod (2 * t) → ℤ}
    (hα : α ∈ signSeqs (2 * t)) :
    deltaShift k α ∈ inertSeqSet t ↔
      ∃ m : ℕ, m ∣ t ∧ ∀ i : ZMod (2 * t), α (i - k) = -α ((m : ZMod (2 * t)) + i - k) := by
  rw [mem_inertSeqSet_iff_dvd ht]
  refine ⟨fun ⟨m, hm, hδ⟩ ↦ ⟨m, hm, fun i ↦ ?_⟩, fun ⟨m, hm, hall⟩ ↦ ⟨m, hm, ?_⟩⟩
  · have hi := (mem_antiPeriodicSeqs_iff.mp hδ).2 i
    simp only [deltaShift_apply] at hi
    rw [show (m : ZMod (2 * t)) + i - k = i + (m : ZMod (2 * t)) - k by ring, hi, neg_neg]
  · refine mem_antiPeriodicSeqs_iff.mpr ⟨(mem_signSeqs_deltaShift_iff k).mpr hα, fun i ↦ ?_⟩
    simp only [deltaShift_apply]
    have hi := hall i
    rw [show i + (m : ZMod (2 * t)) - k = (m : ZMod (2 * t)) + i - k by ring]
    omega

/-- Second unnumbered cyclic-shift lemma (`main.tex` lines 487–489): `inertSeqSet t` (`T_{2t}`)
is closed under `δ^k` for all `k : ℤ`. -/
theorem deltaShift_mem_inertSeqSet {t : ℕ} (k : ℤ) {α : ZMod (2 * t) → ℤ}
    (hα : α ∈ inertSeqSet t) : deltaShift k α ∈ inertSeqSet t := by
  obtain ⟨m, hm, hαm⟩ := mem_inertSeqSet_iff.mp hα
  exact mem_inertSeqSet_iff.mpr ⟨m, hm, deltaShift_mem_antiPeriodicSeqs k hαm⟩

/-- Cyclic-shift invariance equivalence for `inertSeqSet t`. -/
@[grind =]
theorem mem_inertSeqSet_deltaShift_iff {t : ℕ} (k : ℤ) {α : ZMod (2 * t) → ℤ} :
    deltaShift k α ∈ inertSeqSet t ↔ α ∈ inertSeqSet t := by
  refine ⟨fun h ↦ ?_, deltaShift_mem_inertSeqSet k⟩
  have h' := deltaShift_mem_inertSeqSet (-k) h
  rwa [← deltaShift_add, neg_add_cancel, deltaShift_zero] at h'

end Papers.arxiv_2602_19176
