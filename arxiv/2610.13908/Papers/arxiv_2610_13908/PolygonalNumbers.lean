module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Counting with Hiccup
   Sequences", arXiv:2610.13908, https://arxiv.org/abs/2610.13908v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Papers.arxiv_2610_13908.Basic

/-!
# Polygonal Numbers, Iterated Complements, and Dispersions of Hiccup Sequences

This module formalizes Section 5 of Benoît Cloitre, *Counting with Hiccup Sequences*
(`arXiv:2610.13908v1`), connecting the standard $(0, q + 2, 1, 2)$-hiccup family $a_q$, its
missing-value enumeration $c_q$, and its missing-value counting function $C_q$ to $(q + 2)$-gonal
numbers, Kimberling–Brown partial complements, Cloitre's nested polygonal-counting recurrence, and
two-dimensional dispersions.

## Main declarations

* `HiccupSequence.polygonalSeq`, `HiccupSequence.polygonalSeq_eq_polygonalNumber`: the $0$-indexed
  $(q + 2)$-gonal sequence $P_q(m) = q \binom{m + 1}{2} + m + 1$ and its bridge to
  `Nat.polygonalNumber`.
* `HiccupSequence.kbPolygonalCompl`, `HiccupSequence.kbPolygonalCompl_sub`,
  `HiccupSequence.intCast_kbPolygonalCompl_sub`: the Kimberling–Brown sequence $\widehat{P}_q$ and
  its ceiling gap formula $\widehat{P}_q(m) - \widehat{P}_q(m - 1) = \lceil m / q \rceil$.
* `HiccupSequence.seqCompl`, `HiccupSequence.partialCompl`: the $1$-indexed complementary
  enumeration $r^*$ of $\mathbb{N}_{\ge 1} \setminus \mathrm{im}(r)$ and the $0$-indexed first
  partial complement $\mathcal{T}(r)$.
* `HiccupSequence.hiccupCompl_eq_kbPolygonalCompl`,
  `HiccupSequence.stdHiccupSeq_eq_seqCompl_kbPolygonalCompl`,
  `HiccupSequence.partialCompl_polygonalSeq`: identifications $c_q(j) = \widehat{P}_q(j - 1)$,
  $a_q = \widehat{P}_q^*$, and $\mathcal{T}(P_q) = \widehat{P}_q$.
* `HiccupSequence.hiccupComplCount_iterate_stdHiccupSeq`, `HiccupSequence.iterate_stdHiccupSeq_eq`,
  `HiccupSequence.iterate_stdHiccupSeq_one`, `HiccupSequence.partialCompl_kbPolygonalCompl`: closed
  formulas for iterates $a_q^{\circ t}(n)$, the orbit identity $a_q^{\circ t}(1) = P_q(t)$, and the
  inverse partial-complement identity $\mathcal{T}(\widehat{P}_q) = P_q$.
* `HiccupSequence.shiftedPolygonal`, `HiccupSequence.polygonalCount`,
  `HiccupSequence.cloitreIterFun`: the shifted $(q + 2)$-gonal sequence $\Pi_q(k)$, polygonal count
  $h_q(n)$, and difference function $f_q(n) = n - h_q(n)$, together with its quadratic floor
  formula, Cloitre's nested recurrence, repetition characterization, $q$-fold iterate identities,
  lattice-point counting formulas, and generalized Connell sequence formula `genConnellSeq_eq`.
* `HiccupSequence.nonPolygonalSeq`, `HiccupSequence.iterate_nonPolygonalSeq_eq`: the enumeration
  $b_q = P_q^*$ of non-$(q + 2)$-gonal positive integers and the identity
  $b_q^{\circ q}(n) = a_q(n) - 1$.
* `HiccupSequence.hiccupDispersion`, `HiccupSequence.existsUnique_hiccupDispersion`,
  `HiccupSequence.hiccupDispersionEquiv`, `HiccupSequence.stdHiccupSeq_hiccupDispersion`,
  `HiccupSequence.hiccupPairRank`, `HiccupSequence.hiccupPairRank_eq`,
  `HiccupSequence.stdHiccupSeq_hiccupPairRank`: the dispersion array $\mathcal{D}_q(j, t)$ and
  weighted-lexicographic pair rank $R_q(u, v)$.

## Source correspondence

* Section 5.1: `HiccupSequence.polygonalSeq`,
  `HiccupSequence.polygonalSeq_eq_polygonalNumber`, `HiccupSequence.kbPolygonalCompl`,
  `HiccupSequence.kbPolygonalCompl_sub`, `HiccupSequence.intCast_kbPolygonalCompl_sub`,
  `HiccupSequence.intCast_kbPolygonalCompl_sub_eq_floor`, `HiccupSequence.seqCompl`,
  `HiccupSequence.partialCompl`, `HiccupSequence.hiccupCompl_eq_kbPolygonalCompl`,
  `HiccupSequence.stdHiccupSeq_eq_seqCompl_kbPolygonalCompl`,
  `HiccupSequence.partialCompl_polygonalSeq`,
  `HiccupSequence.hiccupComplCount_iterate_stdHiccupSeq`, `HiccupSequence.iterate_stdHiccupSeq_eq`,
  `HiccupSequence.iterate_stdHiccupSeq_one`, `HiccupSequence.partialCompl_kbPolygonalCompl`.
* Section 5.2:
  `HiccupSequence.shiftedPolygonal`, `HiccupSequence.shiftedPolygonal_eq_polygonalNumber`,
  `HiccupSequence.shiftedPolygonal_succ_eq_polygonalSeq`, `HiccupSequence.polygonalCount`,
  `HiccupSequence.cloitreIterFun`, `HiccupSequence.intCast_cloitreIterFun_eq_sub_floor`,
  `HiccupSequence.cloitreIterFun_one`, `HiccupSequence.intCast_cloitreIterFun_succ`,
  `HiccupSequence.cloitreIterFun_succ_eq`, `HiccupSequence.cloitreIterFun_succ_eq_iff`,
  `HiccupSequence.cloitreIterFun_succ_eq_iff_iterate`, `HiccupSequence.iterate_cloitreIterFun_eq`,
  `HiccupSequence.stdHiccupSeq_eq_sub_iterate_cloitreIterFun`, `HiccupSequence.nonPolygonalSeq`,
  `HiccupSequence.iterate_nonPolygonalSeq_eq`, `HiccupSequence.cloitreIterFun_eq_natCard`,
  `HiccupSequence.sum_cloitreIterFun_eq_natCard`, `HiccupSequence.genConnellSeq`,
  `HiccupSequence.genConnellSeq_eq`.
* Section 5.3: `HiccupSequence.hiccupDispersion`,
  `HiccupSequence.hiccupDispersion_inj`, `HiccupSequence.existsUnique_hiccupDispersion`,
  `HiccupSequence.hiccupDispersionEquiv`, `HiccupSequence.stdHiccupSeq_hiccupDispersion`,
  `HiccupSequence.hiccupPairRank`, `HiccupSequence.hiccupPairRank_eq`,
  `HiccupSequence.hiccupPairRank_eq_hiccupDispersion`,
  `HiccupSequence.hiccupDispersion_eq_hiccupPairRank`, `HiccupSequence.stdHiccupSeq_hiccupPairRank`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HiccupSequence

open PaperLib

/-! ### Subsection 5.1: Partial Complements and Iterates -/

/-- The $0$-indexed $(q + 2)$-gonal sequence $P_q(m) = q \binom{m + 1}{2} + m + 1$, starting at
$P_q(0) = 1$. -/
def polygonalSeq (q m : ℕ) : ℕ :=
  q * (m + 1).choose 2 + m + 1

theorem polygonalSeq_def (q m : ℕ) :
    polygonalSeq q m = q * (m + 1).choose 2 + m + 1 := rfl

@[simp, grind =]
theorem polygonalSeq_zero (q : ℕ) : polygonalSeq q 0 = 1 := by
  simp [polygonalSeq]

/-- At index $1$, the $(q + 2)$-gonal sequence takes the value $q + 2$. -/
theorem polygonalSeq_one (q : ℕ) : polygonalSeq q 1 = q + 2 := by
  simp [polygonalSeq]

/-- Bridge identifying the $0$-indexed $(q + 2)$-gonal sequence $P_q(m)$ with the $(m + 1)$-st
ordinary $(q + 2)$-gonal number `Nat.polygonalNumber (q + 2) (m + 1)`. -/
theorem polygonalSeq_eq_polygonalNumber (q m : ℕ) :
    polygonalSeq q m = Nat.polygonalNumber (q + 2) (m + 1) := by
  rw [polygonalSeq_def, Nat.polygonalNumber_def, Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  ring

/-- Step recurrence $P_q(m + 1) = P_q(m) + q (m + 1) + 1$ for the $(q + 2)$-gonal sequence. -/
theorem polygonalSeq_succ (q m : ℕ) :
    polygonalSeq q (m + 1) = polygonalSeq q m + q * (m + 1) + 1 := by
  simp only [polygonalSeq, Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
  ring

/-- Every term of `polygonalSeq` is at least $m + 1$. -/
theorem le_polygonalSeq (q m : ℕ) : m + 1 ≤ polygonalSeq q m := by
  rw [polygonalSeq_def]
  omega

/-- Every term of `polygonalSeq` is positive. -/
theorem one_le_polygonalSeq (q m : ℕ) : 1 ≤ polygonalSeq q m := by
  have hle := le_polygonalSeq q m
  omega

/-- For every $q \in \mathbb{N}$, `polygonalSeq q` is strictly increasing. -/
theorem strictMono_polygonalSeq (q : ℕ) : StrictMono (polygonalSeq q) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [polygonalSeq_succ]
  omega

/-- Kimberling–Brown complementary polygonal sequence $\widehat{P}_q$, defined recursively by
$\widehat{P}_q(0) = 1$ and $\widehat{P}_q(m + 1) = \widehat{P}_q(m) + \lfloor (m + q) / q \rfloor$.
-/
def kbPolygonalCompl (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => kbPolygonalCompl q m + (m + q) / q

@[simp, grind =]
theorem kbPolygonalCompl_zero (q : ℕ) : kbPolygonalCompl q 0 = 1 := rfl

@[simp, grind =]
theorem kbPolygonalCompl_succ (q m : ℕ) :
    kbPolygonalCompl q (m + 1) = kbPolygonalCompl q m + (m + q) / q := rfl

/-- Natural-number gap formula $\widehat{P}_q(m) - \widehat{P}_q(m - 1) = \lfloor (m + q - 1) / q
\rfloor$ for $q, m \ge 1$. -/
theorem kbPolygonalCompl_sub {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    kbPolygonalCompl q m - kbPolygonalCompl q (m - 1) = (m + q - 1) / q := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hpos : 0 < (k + q) / q := Nat.div_pos (by omega) hq
  rw [kbPolygonalCompl_succ, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  congr 1
  omega

/-- Identification of the $1$-indexed missing-value sequence $c_q(j)$ of $a_q$ with the shifted
Kimberling–Brown sequence $\widehat{P}_q(j - 1)$ for $q, j \ge 1$. -/
theorem hiccupCompl_eq_kbPolygonalCompl {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    hiccupCompl q j = kbPolygonalCompl q (j - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hiccupCompl_succ_eq hq (by omega), ih (by omega), kbPolygonalCompl_succ]
    congr 2
    omega

/-- Rational ceiling gap formula $\widehat{P}_q(m) - \widehat{P}_q(m - 1) = \lceil m / q \rceil$
in $\mathbb{Z}$ for $q, m \ge 1$. -/
theorem intCast_kbPolygonalCompl_sub {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (kbPolygonalCompl q m : ℤ) - kbPolygonalCompl q (m - 1) = ⌈(m : ℚ) / q⌉ := by
  have h1 : kbPolygonalCompl q m = hiccupCompl q (m + 1) := by
    simpa using (hiccupCompl_eq_kbPolygonalCompl hq (j := m + 1) (by omega)).symm
  have h2 : kbPolygonalCompl q (m - 1) = hiccupCompl q m :=
    (hiccupCompl_eq_kbPolygonalCompl hq hm).symm
  rw [h1, h2]
  exact intCast_hiccupCompl_succ_sub hq hm

/-- Rational floor gap formula $\widehat{P}_q(m) - \widehat{P}_q(m - 1) =
\lfloor (m + q - 1) / q \rfloor$ in $\mathbb{Z}$ for $q, m \ge 1$. -/
theorem intCast_kbPolygonalCompl_sub_eq_floor {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (kbPolygonalCompl q m : ℤ) - kbPolygonalCompl q (m - 1) = ⌊((m : ℚ) + q - 1) / q⌋ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [kbPolygonalCompl_succ, Nat.add_sub_cancel, Nat.cast_add, add_sub_cancel_left]
  symm
  rw [Int.floor_eq_iff]
  have hq_pos : (0 : ℚ) < q := by positivity
  rw [le_div_iff₀ hq_pos, div_lt_iff₀ hq_pos]
  have hlo : ((k + q) / q) * q ≤ k + q := Nat.div_mul_le_self (k + q) q
  have hhi : k + q < ((k + q) / q + 1) * q := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (k + q) hq
  have hlo' : ((((k + q) / q : ℕ) : ℚ)) * q ≤ (k : ℚ) + 1 + q - 1 := by
    have hcast : ((((k + q) / q * q : ℕ) : ℚ)) ≤ ((k + q : ℕ) : ℚ) := by exact_mod_cast hlo
    push_cast at hcast
    linarith
  have hhi' : (k : ℚ) + 1 + q - 1 < ((((k + q) / q : ℕ) : ℚ) + 1) * q := by
    have hcast : ((k + q : ℕ) : ℚ) < ((((k + q) / q + 1) * q : ℕ) : ℚ) := by exact_mod_cast hhi
    push_cast at hcast
    linarith
  push_cast
  exact ⟨hlo', hhi'⟩

/-- The $1$-indexed increasing enumeration $r^*$ of positive integers outside the range of a
$0$-indexed sequence $r : \mathbb{N} \to \mathbb{N}$ (mapping $0 \mapsto 0$). -/
noncomputable def seqCompl (r : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth (fun k ↦ 1 ≤ k ∧ k ∉ Set.range r) (n - 1)

theorem seqCompl_def (r : ℕ → ℕ) (n : ℕ) :
    seqCompl r n = if n = 0 then 0 else Nat.nth (fun k ↦ 1 ≤ k ∧ k ∉ Set.range r) (n - 1) := rfl

@[simp, grind =]
theorem seqCompl_zero (r : ℕ → ℕ) : seqCompl r 0 = 0 := rfl

/-- Evaluation of `seqCompl r n` at positive indices $n \ge 1$. -/
theorem seqCompl_of_one_le (r : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    seqCompl r n = Nat.nth (fun k ↦ 1 ≤ k ∧ k ∉ Set.range r) (n - 1) := by
  have hn0 : n ≠ 0 := by omega
  simp [seqCompl_def, hn0]

private lemma eq_seqCompl_of_strictMonoOn_of_image {r s : ℕ → ℕ}
    (hmono : StrictMonoOn s (Set.Ici 1))
    (himg : s '' Set.Ici 1 = {k : ℕ | 1 ≤ k ∧ k ∉ Set.range r}) :
    ∀ {n : ℕ}, 1 ≤ n → s n = seqCompl r n := by
  have hs_mono : StrictMono (fun i ↦ s (i + 1)) := fun a b hab ↦
    hmono (by simp) (by simp) (by omega)
  have hs_range : Set.range (fun i ↦ s (i + 1)) = {k : ℕ | 1 ≤ k ∧ k ∉ Set.range r} := by
    rw [← himg]
    ext k
    simp only [Set.mem_range, Set.mem_image, Set.mem_Ici]
    exact ⟨fun ⟨i, hk⟩ ↦ ⟨i + 1, by omega, hk⟩,
      fun ⟨n, hn, hk⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩⟩
  have hinf : ({k : ℕ | 1 ≤ k ∧ k ∉ Set.range r} : Set ℕ).Infinite := by
    rw [← hs_range]
    exact Set.infinite_range_of_injective hs_mono.injective
  have hnth_mono : StrictMono (Nat.nth (fun k ↦ 1 ≤ k ∧ k ∉ Set.range r)) :=
    Nat.nth_strictMono hinf
  have hnth_range :
      Set.range (Nat.nth (fun k ↦ 1 ≤ k ∧ k ∉ Set.range r)) =
        {k : ℕ | 1 ≤ k ∧ k ∉ Set.range r} :=
    Nat.range_nth_of_infinite hinf
  have hfun_eq : (fun i ↦ s (i + 1)) = Nat.nth (fun k ↦ 1 ≤ k ∧ k ∉ Set.range r) :=
    StrictMono.range_inj_of_wellFoundedLT hs_mono hnth_mono |>.mp (hs_range.trans hnth_range.symm)
  intro n hn
  rw [seqCompl_of_one_le r hn, ← congrFun hfun_eq (n - 1), Nat.sub_add_cancel hn]

/-- Identification $a_q(n) = \widehat{P}_q^*(n)$ of the standard $(0, q + 2, 1, 2)$-hiccup sequence
with the complementary enumeration of the Kimberling–Brown sequence $\widehat{P}_q$ for $q, n \ge
1$. -/
theorem stdHiccupSeq_eq_seqCompl_kbPolygonalCompl {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    stdHiccupSeq q n = seqCompl (kbPolygonalCompl q) n := by
  have hrange_kb : Set.range (kbPolygonalCompl q) = hiccupMissingSet 0 (q + 2) 1 2 := by
    rw [← image_hiccupCompl_Ici_one hq]
    ext k
    simp only [Set.mem_range, Set.mem_image, Set.mem_Ici]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega,
        by rw [hiccupCompl_eq_kbPolygonalCompl hq (by omega), Nat.add_sub_cancel, hm]⟩,
      fun ⟨j, hj, hj_eq⟩ ↦ ⟨j - 1,
        by rw [← hiccupCompl_eq_kbPolygonalCompl hq hj, hj_eq]⟩⟩
  have himg :
      stdHiccupSeq q '' Set.Ici 1 = {k : ℕ | 1 ≤ k ∧ k ∉ Set.range (kbPolygonalCompl q)} := by
    rw [hrange_kb]
    ext k
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_ofPred, mem_hiccupMissingSet_iff,
      mem_hiccupRange_iff, ← stdHiccupSeq_def]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨one_le_stdHiccupSeq hi, fun h ↦ h.2 ⟨i, hi, rfl⟩⟩
    · rintro ⟨hk1, hnot⟩
      by_contra hmem
      exact hnot ⟨hk1, hmem⟩
  exact eq_seqCompl_of_strictMonoOn_of_image (strictMonoOn_stdHiccupSeq q) himg hn

/-- Function-level equality $a_q = \widehat{P}_q^*$ for $q \ge 1$. -/
theorem stdHiccupSeq_eq_seqCompl_kbPolygonalCompl_fun {q : ℕ} (hq : 1 ≤ q) :
    stdHiccupSeq q = seqCompl (kbPolygonalCompl q) := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact stdHiccupSeq_eq_seqCompl_kbPolygonalCompl hq (by omega)

/-- The $0$-indexed first partial complement $\mathcal{T}(r)$ of a sequence $r : \mathbb{N} \to
\mathbb{N}$, defined by $u_0 = 1$ and $u_{m + 1} = r^*(u_m)$. -/
noncomputable def partialCompl (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => seqCompl r (partialCompl r m)

@[simp, grind =]
theorem partialCompl_zero (r : ℕ → ℕ) : partialCompl r 0 = 1 := rfl

@[simp, grind =]
theorem partialCompl_succ (r : ℕ → ℕ) (m : ℕ) :
    partialCompl r (m + 1) = seqCompl r (partialCompl r m) := rfl

/-- The $m$-th term of `partialCompl r` equals the $m$-fold iterate $(r^*)^{\circ m}(1)$. -/
theorem partialCompl_eq_iterate_seqCompl (r : ℕ → ℕ) (m : ℕ) :
    partialCompl r m = (seqCompl r)^[m] 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [partialCompl_succ, ih, Function.iterate_succ_apply']

/-- Kimberling–Brown's forward partial-complement relation $\mathcal{T}(P_q) = \widehat{P}_q$ for
$q \ge 1$. -/
theorem partialCompl_polygonalSeq {q : ℕ} (hq : 1 ≤ q) :
    partialCompl (polygonalSeq q) = kbPolygonalCompl q := by
  classical
  let p : ℕ → Prop := fun k ↦ 1 ≤ k ∧ k ∉ Set.range (polygonalSeq q)
  have hstep : ∀ m : ℕ, seqCompl (polygonalSeq q) (kbPolygonalCompl q m) =
      kbPolygonalCompl q (m + 1) := by
    intro m
    let s := m / q
    let r := m % q
    have hr_lt : r < q := Nat.mod_lt m hq
    have hm_eq : m = q * s + r := (Nat.div_add_mod m q).symm
    have hkb_m : kbPolygonalCompl q m = 1 + q * (s + 1).choose 2 + r * (s + 1) := by
      have hc_eq : kbPolygonalCompl q m = hiccupCompl q (m + 1) := by
        simpa using (hiccupCompl_eq_kbPolygonalCompl hq (j := m + 1) (by omega)).symm
      rw [hc_eq, hiccupCompl_eq_closed hq (by omega) (by simpa using hm_eq) hr_lt,
        Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm s (s + 1)]
    have hquot : (m + q) / q = s + 1 := by
      have heq : m + q = r + q * (s + 1) := by rw [hm_eq]; ring
      rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr_lt, zero_add]
    have hkb_succ : kbPolygonalCompl q (m + 1) = 1 + q * (s + 1).choose 2 + (r + 1) * (s + 1) := by
      rw [kbPolygonalCompl_succ, hkb_m, hquot]; ring
    set N := kbPolygonalCompl q (m + 1)
    have hPs_lt : polygonalSeq q s < N := by
      rw [polygonalSeq_def, hkb_succ]
      have hmul : s + 1 ≤ (r + 1) * (s + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hN_lt_Ps1 : N < polygonalSeq q (s + 1) := by
      rw [polygonalSeq_succ, polygonalSeq_def, hkb_succ]
      have hmul : (r + 1) * (s + 1) ≤ q * (s + 1) := Nat.mul_le_mul_right _ (by omega)
      linarith
    have hpN : p N := ⟨by omega, fun ⟨k, hk_eq⟩ ↦ by
      rcases le_or_gt k s with hks | hks
      · have hle := (strictMono_polygonalSeq q).monotone hks; omega
      · have hle := (strictMono_polygonalSeq q).monotone (by omega : s + 1 ≤ k); omega⟩
    have hkb_pos : 1 ≤ kbPolygonalCompl q m := by rw [hkb_m]; omega
    have hcnt : Nat.count p N = kbPolygonalCompl q m - 1 := by
      rw [Nat.count_eq_card_filter_range]
      let A := (Finset.Icc 1 (N - 1)).filter (· ∈ Set.range (polygonalSeq q))
      let B := (Finset.Icc 1 (N - 1)).filter (· ∉ Set.range (polygonalSeq q))
      have hB_eq : (Finset.range N).filter p = B := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, p, B]
        exact ⟨fun ⟨hkN, hk1, hnot⟩ ↦ ⟨⟨hk1, by omega⟩, hnot⟩,
          fun ⟨⟨hk1, hkN⟩, hnot⟩ ↦ ⟨by omega, hk1, hnot⟩⟩
      have hA_eq : A = (Finset.range (s + 1)).image (polygonalSeq q) := by
        ext k; simp only [A, Finset.mem_filter, Finset.mem_Icc, Set.mem_range, Finset.mem_image,
          Finset.mem_range]
        refine ⟨fun ⟨⟨_, hkN⟩, j, hj_eq⟩ ↦ ⟨j, ?_, hj_eq⟩, fun ⟨j, hj, hj_eq⟩ ↦ ?_⟩
        · by_contra! hgt; have hle := (strictMono_polygonalSeq q).monotone hgt; omega
        · subst hj_eq; have hle := (strictMono_polygonalSeq q).monotone (by omega : j ≤ s)
          exact ⟨⟨one_le_polygonalSeq q j, by omega⟩, j, rfl⟩
      have hcardA : A.card = s + 1 := by
        rw [hA_eq, Finset.card_image_of_injective _ (strictMono_polygonalSeq q).injective,
          Finset.card_range]
      have hsum := Finset.card_filter_add_card_filter_not
        (s := Finset.Icc 1 (N - 1)) (p := (· ∈ Set.range (polygonalSeq q)))
      change A.card + B.card = (Finset.Icc 1 (N - 1)).card at hsum
      have hN_eq : N = kbPolygonalCompl q m + (s + 1) := by
        dsimp only [N]; rw [kbPolygonalCompl_succ, hquot]
      rw [Nat.card_Icc, hcardA] at hsum; rw [hB_eq]; omega
    rw [seqCompl_of_one_le _ hkb_pos, ← hcnt]
    exact Nat.nth_count hpN
  funext m; induction m with
  | zero => rfl
  | succ m ih => rw [partialCompl_succ, ih, hstep]

/-- Every iterate $(a_q)^{\circ t}(n)$ starting from $n \ge 1$ is at least $1$. -/
theorem one_le_iterate_stdHiccupSeq {q n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    1 ≤ (stdHiccupSeq q)^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact one_le_stdHiccupSeq ih

/-- Complement-count invariant for iterates of $a_q$: for $q, n \ge 1$ and $t \ge 0$,
$C_q(a_q^{\circ t}(n)) = C_q(n) + q t$. -/
theorem hiccupComplCount_iterate_stdHiccupSeq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (t : ℕ) :
    hiccupComplCount q ((stdHiccupSeq q)^[t] n) = hiccupComplCount q n + q * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', hiccupComplCount_stdHiccupSeq hq
      (one_le_iterate_stdHiccupSeq hn t), ih]
    ring

/-- Closed formula for all iterates of $a_q$: for $q, n \ge 1$ and $t \ge 0$,
$a_q^{\circ t}(n) = n + t C_q(n) + q \binom{t + 1}{2}$. -/
theorem iterate_stdHiccupSeq_eq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (t : ℕ) :
    (stdHiccupSeq q)^[t] n = n + t * hiccupComplCount q n + q * (t + 1).choose 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', stdHiccupSeq_eq_add_hiccupComplCount hq
      (one_le_iterate_stdHiccupSeq hn t), hiccupComplCount_iterate_stdHiccupSeq hq hn t, ih]
    simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
    ring

/-- For $q \ge 1$ and $t \ge 0$, the $t$-th iterate of $a_q$ at $1$ is the $t$-th $(q + 2)$-gonal
number $P_q(t)$. -/
theorem iterate_stdHiccupSeq_one {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    (stdHiccupSeq q)^[t] 1 = polygonalSeq q t := by
  rw [iterate_stdHiccupSeq_eq hq le_rfl t, hiccupComplCount_of_le hq (by omega), polygonalSeq_def]
  ring

/-- Inverse partial-complement identity $\mathcal{T}(\widehat{P}_q) = P_q$ for $q \ge 1$. -/
theorem partialCompl_kbPolygonalCompl {q : ℕ} (hq : 1 ≤ q) :
    partialCompl (kbPolygonalCompl q) = polygonalSeq q := by
  funext t
  rw [partialCompl_eq_iterate_seqCompl, ← stdHiccupSeq_eq_seqCompl_kbPolygonalCompl_fun hq,
    iterate_stdHiccupSeq_one hq]

/-- Verification of the first six terms of the orbit of $1$ under $a_1$ (triangular numbers). -/
theorem map_iterate_stdHiccupSeq_one_one :
    [0, 1, 2, 3, 4, 5].map (fun t ↦ (stdHiccupSeq 1)^[t] 1) = [1, 3, 6, 10, 15, 21] := by
  rw [show (fun t ↦ (stdHiccupSeq 1)^[t] 1) = polygonalSeq 1 from
    funext (iterate_stdHiccupSeq_one le_rfl)]
  decide

/-- Verification of the first six terms of the orbit of $1$ under $a_2$ (square numbers). -/
theorem map_iterate_stdHiccupSeq_two_one :
    [0, 1, 2, 3, 4, 5].map (fun t ↦ (stdHiccupSeq 2)^[t] 1) = [1, 4, 9, 16, 25, 36] := by
  rw [show (fun t ↦ (stdHiccupSeq 2)^[t] 1) = polygonalSeq 2 from
    funext (iterate_stdHiccupSeq_one (by decide))]
  decide

/-- Verification of the first six terms of the orbit of $1$ under $a_3$ (pentagonal numbers). -/
theorem map_iterate_stdHiccupSeq_three_one :
    [0, 1, 2, 3, 4, 5].map (fun t ↦ (stdHiccupSeq 3)^[t] 1) = [1, 5, 12, 22, 35, 51] := by
  rw [show (fun t ↦ (stdHiccupSeq 3)^[t] 1) = polygonalSeq 3 from
    funext (iterate_stdHiccupSeq_one (by decide))]
  decide

/-- Verification of the first six terms of the orbit of $1$ under $a_4$ (hexagonal numbers). -/
theorem map_iterate_stdHiccupSeq_four_one :
    [0, 1, 2, 3, 4, 5].map (fun t ↦ (stdHiccupSeq 4)^[t] 1) = [1, 6, 15, 28, 45, 66] := by
  rw [show (fun t ↦ (stdHiccupSeq 4)^[t] 1) = polygonalSeq 4 from
    funext (iterate_stdHiccupSeq_one (by decide))]
  decide

/-! ### Subsection 5.2: Iteration and Cloitre's Nested Recurrence -/

/-- The shifted $(q + 2)$-gonal sequence $\Pi_q(k) = q \binom{k}{2} + k$ ($k \ge 0$), starting at
$\Pi_q(0) = 0$ and $\Pi_q(1) = 1$. -/
def shiftedPolygonal (q k : ℕ) : ℕ :=
  q * k.choose 2 + k

theorem shiftedPolygonal_def (q k : ℕ) :
    shiftedPolygonal q k = q * k.choose 2 + k := rfl

@[simp, grind =]
theorem shiftedPolygonal_zero (q : ℕ) : shiftedPolygonal q 0 = 0 := by
  simp [shiftedPolygonal]

@[simp, grind =]
theorem shiftedPolygonal_one (q : ℕ) : shiftedPolygonal q 1 = 1 := by
  simp [shiftedPolygonal]

/-- Bridge identifying $\Pi_q(k)$ with the ordinary $(q + 2)$-gonal number
`Nat.polygonalNumber (q + 2) k`. -/
theorem shiftedPolygonal_eq_polygonalNumber (q k : ℕ) :
    shiftedPolygonal q k = Nat.polygonalNumber (q + 2) k := by
  rw [shiftedPolygonal_def, Nat.polygonalNumber_def, Nat.choose_two_right, Nat.add_sub_cancel]

/-- Shifting the index of $\Pi_q$ by $1$ yields the $0$-indexed $(q + 2)$-gonal sequence $P_q$. -/
theorem shiftedPolygonal_succ_eq_polygonalSeq (q k : ℕ) :
    shiftedPolygonal q (k + 1) = polygonalSeq q k := rfl

/-- For $k \ge 1$, $\Pi_q(k) = P_q(k - 1)$. -/
theorem shiftedPolygonal_eq_polygonalSeq_sub_one {q k : ℕ} (hk : 1 ≤ k) :
    shiftedPolygonal q k = polygonalSeq q (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rfl

/-- Step recurrence $\Pi_q(k + 1) = \Pi_q(k) + q k + 1$ for $k \ge 0$. -/
theorem shiftedPolygonal_succ (q k : ℕ) :
    shiftedPolygonal q (k + 1) = shiftedPolygonal q k + q * k + 1 := by
  rcases k with _ | m
  · simp [shiftedPolygonal]
  · simpa [shiftedPolygonal_succ_eq_polygonalSeq] using polygonalSeq_succ q m

/-- Lower bound $\Pi_q(k) \ge k$ for all $q, k \in \mathbb{N}$. -/
theorem le_shiftedPolygonal (q k : ℕ) : k ≤ shiftedPolygonal q k := by
  rw [shiftedPolygonal_def]
  omega

/-- For every $q \in \mathbb{N}$, `shiftedPolygonal q` is strictly increasing. -/
theorem strictMono_shiftedPolygonal (q : ℕ) : StrictMono (shiftedPolygonal q) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [shiftedPolygonal_succ]
  omega

/-- Decidability of testing whether $m$ is a positive-index $(q + 2)$-gonal number $\Pi_q(k)$
($k \ge 1$) by bounded search over $1, \ldots, m$. -/
instance instDecidableExistsShiftedPolygonal (q m : ℕ) :
    Decidable (∃ k ≥ 1, m = shiftedPolygonal q k) :=
  decidable_of_iff
    (((List.range' 1 m).any fun k ↦ decide (m = shiftedPolygonal q k)) = true)
    (by
      simp only [List.any_eq_true, List.mem_range'_1, decide_eq_true_eq]
      refine ⟨fun ⟨k, hk, heq⟩ ↦ ⟨k, hk.1, heq⟩, fun ⟨k, hk, heq⟩ ↦ ⟨k, ⟨hk, ?_⟩, heq⟩⟩
      have hle := le_shiftedPolygonal q k
      omega)

/-- Counting function $h_q(n) = \#\{k \ge 1 : \Pi_q(k) < n\}$ of positive-index $(q + 2)$-gonal
numbers strictly less than $n$. -/
noncomputable def polygonalCount (q n : ℕ) : ℕ :=
  Nat.card {k : ℕ | 1 ≤ k ∧ shiftedPolygonal q k < n}

theorem polygonalCount_def (q n : ℕ) :
    polygonalCount q n = Nat.card {k : ℕ | 1 ≤ k ∧ shiftedPolygonal q k < n} := rfl

/-- Cloitre's polygonal-difference function $f_q(n) = n - h_q(n)$. -/
noncomputable def cloitreIterFun (q n : ℕ) : ℕ :=
  n - polygonalCount q n

theorem cloitreIterFun_def (q n : ℕ) :
    cloitreIterFun q n = n - polygonalCount q n := rfl

/-- Representation of `polygonalCount q n` as the cardinality of a filtered `Finset.Icc 1 n`. -/
theorem polygonalCount_eq_card_filter (q n : ℕ) :
    polygonalCount q n = ((Finset.Icc 1 n).filter (fun k ↦ shiftedPolygonal q k < n)).card := by
  rw [polygonalCount_def]
  let s := (Finset.Icc 1 n).filter (fun k ↦ shiftedPolygonal q k < n)
  have heq : {k : ℕ | 1 ≤ k ∧ shiftedPolygonal q k < n} ≃ {k // k ∈ s} :=
    Equiv.subtypeEquivRight fun k ↦ by
      change (1 ≤ k ∧ shiftedPolygonal q k < n) ↔ k ∈ s
      simp only [s, Finset.mem_filter, Finset.mem_Icc]
      have hle := le_shiftedPolygonal q k
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

@[simp, grind =]
theorem polygonalCount_zero (q : ℕ) : polygonalCount q 0 = 0 := by
  simp [polygonalCount_eq_card_filter]

@[simp, grind =]
theorem polygonalCount_one (q : ℕ) : polygonalCount q 1 = 0 := by
  rw [polygonalCount_eq_card_filter]
  have hfilt : (Finset.Icc 1 1).filter (fun k ↦ shiftedPolygonal q k < 1) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; have hle := le_shiftedPolygonal q k; omega
  rw [hfilt]; rfl

@[simp, grind =]
theorem cloitreIterFun_zero (q : ℕ) : cloitreIterFun q 0 = 0 := by simp [cloitreIterFun]

/-- Initial value $f_q(1) = 1$. -/
@[simp, grind =]
theorem cloitreIterFun_one (q : ℕ) : cloitreIterFun q 1 = 1 := by simp [cloitreIterFun]

/-- On the half-open interval $(\Pi_q(k), \Pi_q(k + 1)]$, the counting function $h_q$ takes the
constant value $k$. -/
theorem polygonalCount_eq_of_mem_Ioc {q n k : ℕ}
    (hlo : shiftedPolygonal q k < n) (hhi : n ≤ shiftedPolygonal q (k + 1)) :
    polygonalCount q n = k := by
  rw [polygonalCount_eq_card_filter]
  have hfilt : (Finset.Icc 1 n).filter (fun j ↦ shiftedPolygonal q j < n) = Finset.Icc 1 k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hj1, _⟩, hjn⟩ ↦ ⟨hj1, ?_⟩, fun ⟨hj1, hjk⟩ ↦ ?_⟩
    · by_contra! hgt
      have hmono := (strictMono_shiftedPolygonal q).monotone (by omega : k + 1 ≤ j); omega
    · have hmono := (strictMono_shiftedPolygonal q).monotone hjk
      have hj_le := le_shiftedPolygonal q j; exact ⟨⟨hj1, by omega⟩, by omega⟩
  rw [hfilt, Nat.card_Icc]; omega

private lemma polygonalCount_bounds {q n : ℕ} (hn : 1 ≤ n) :
    shiftedPolygonal q (polygonalCount q n) < n ∧
      n ≤ shiftedPolygonal q (polygonalCount q n + 1) := by
  classical
  have hex : ∃ m, n ≤ shiftedPolygonal q (m + 1) :=
    ⟨n, le_trans (by omega) (le_shiftedPolygonal q (n + 1))⟩
  let k := Nat.find hex
  have hk_hi : n ≤ shiftedPolygonal q (k + 1) := Nat.find_spec hex
  have hk_lo : shiftedPolygonal q k < n := by
    rcases eq_or_ne k 0 with hk0 | hk0
    · rw [hk0, shiftedPolygonal_zero]; omega
    · have hmin := Nat.find_min hex (m := k - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hmin; omega
  rw [polygonalCount_eq_of_mem_Ioc hk_lo hk_hi]; exact ⟨hk_lo, hk_hi⟩

/-- For $n \ge 1$, $\Pi_q(h_q(n)) < n$. -/
theorem shiftedPolygonal_polygonalCount_lt {q n : ℕ} (hn : 1 ≤ n) :
    shiftedPolygonal q (polygonalCount q n) < n :=
  (polygonalCount_bounds hn).1

/-- For every $q, n \in \mathbb{N}$, $n \le \Pi_q(h_q(n) + 1)$. -/
theorem le_shiftedPolygonal_polygonalCount_succ (q n : ℕ) :
    n ≤ shiftedPolygonal q (polygonalCount q n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (polygonalCount_bounds (by omega)).2

/-- For $n \ge 1$, $h_q(n) < n$. -/
theorem polygonalCount_lt_self {q n : ℕ} (hn : 1 ≤ n) : polygonalCount q n < n :=
  lt_of_le_of_lt (le_shiftedPolygonal q _) (shiftedPolygonal_polygonalCount_lt hn)

/-- For every $q, n \in \mathbb{N}$, $h_q(n) \le n$. -/
theorem polygonalCount_le_self (q n : ℕ) : polygonalCount q n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (polygonalCount_lt_self (by omega)).le

/-- For $n \ge 1$, $f_q(n) \ge 1$. -/
theorem one_le_cloitreIterFun {q n : ℕ} (hn : 1 ≤ n) : 1 ≤ cloitreIterFun q n := by
  have hlt := polygonalCount_lt_self (q := q) hn; rw [cloitreIterFun_def]; omega

/-- On $(\Pi_q(k), \Pi_q(k + 1)]$, $f_q(n) = n - k$. -/
theorem cloitreIterFun_eq_of_mem_Ioc {q n k : ℕ}
    (hlo : shiftedPolygonal q k < n) (hhi : n ≤ shiftedPolygonal q (k + 1)) :
    cloitreIterFun q n = n - k := by
  rw [cloitreIterFun_def, polygonalCount_eq_of_mem_Ioc hlo hhi]

private lemma sq_shiftedPolygonal_real (q m : ℕ) :
    (2 * (q : ℝ) * (m : ℝ) - ((q : ℝ) - 2)) ^ 2 =
      ((q : ℝ) - 2) ^ 2 + 8 * (q : ℝ) * (shiftedPolygonal q m : ℝ) := by
  have h2 : 2 * shiftedPolygonal q m = q * (m * (m - 1)) + 2 * m := by
    rw [shiftedPolygonal_def, Nat.choose_two_right]
    have heven : 2 ∣ m * (m - 1) := by
      rcases m with _ | k
      · exact dvd_zero 2
      · simpa [Nat.add_sub_cancel, mul_comm] using (Nat.even_mul_succ_self k).two_dvd
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc, Nat.mul_div_cancel' heven]
  have h2r : 2 * (shiftedPolygonal q m : ℝ) =
      (q : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) + 2 * (m : ℝ) := by
    have hcast : ((2 * shiftedPolygonal q m : ℕ) : ℝ) =
        ((q * (m * (m - 1)) + 2 * m : ℕ) : ℝ) := by exact_mod_cast h2
    rcases m with _ | k
    · simp
    · push_cast at hcast ⊢; linarith
  have h4 : 8 * (q : ℝ) * (shiftedPolygonal q m : ℝ) =
      4 * (q : ℝ) * (2 * (shiftedPolygonal q m : ℝ)) := by ring
  rw [h4, h2r]; ring

/-- Explicit floor formula for the polygonal counting function $h_q(n)$ ($q, n \ge 1$). -/
theorem intCast_polygonalCount_eq_floor {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (polygonalCount q n : ℤ) =
      ⌊((q : ℝ) - 2 + Real.sqrt (((q : ℝ) - 2) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1))) /
        (2 * (q : ℝ))⌋ := by
  have hlt_pc := shiftedPolygonal_polygonalCount_lt (q := q) hn
  have hle_pc := le_shiftedPolygonal_polygonalCount_succ q n
  set k := polygonalCount q n
  set D : ℝ := ((q : ℝ) - 2) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1)
  have hq_pos : (0 : ℝ) < q := by positivity
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hk_lo_r : (shiftedPolygonal q k : ℝ) ≤ (n : ℝ) - 1 := by
    have hc : (shiftedPolygonal q k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rwa [Nat.cast_sub hn, Nat.cast_one] at hc
  have hk_hi_r : (n : ℝ) - 1 < (shiftedPolygonal q (k + 1) : ℝ) := by
    have hc : ((n - 1 : ℕ) : ℝ) < (shiftedPolygonal q (k + 1) : ℝ) := by exact_mod_cast (by omega)
    rwa [Nat.cast_sub hn, Nat.cast_one] at hc
  have hsq_lo : (2 * (q : ℝ) * (k : ℝ) - ((q : ℝ) - 2)) ^ 2 ≤ D := by
    rw [sq_shiftedPolygonal_real]; dsimp only [D]; nlinarith
  have hsq_hi : D < (2 * (q : ℝ) * ((k : ℝ) + 1) - ((q : ℝ) - 2)) ^ 2 := by
    have hcast_k1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [← hcast_k1, sq_shiftedPolygonal_real]; dsimp only [D]; nlinarith
  have hsqrt_lo : 2 * (q : ℝ) * (k : ℝ) - ((q : ℝ) - 2) ≤ Real.sqrt D :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hsq_lo)
  have hpos_rhs : 0 < 2 * (q : ℝ) * ((k : ℝ) + 1) - ((q : ℝ) - 2) := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hsqrt_hi := (Real.sqrt_lt' hpos_rhs).mpr hsq_hi
  symm; rw [Int.floor_eq_iff]; push_cast
  rw [le_div_iff₀ h2q_pos, div_lt_iff₀ h2q_pos]; exact ⟨by linarith, by linarith⟩

/-- Explicit quadratic floor formula for $f_q(n)$ ($q, n \ge 1$):
$f_q(n) = n - \lfloor (q - 2 + \sqrt{(q - 2)^2 + 8 q (n - 1)}) / (2 q) \rfloor$. -/
theorem intCast_cloitreIterFun_eq_sub_floor {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (cloitreIterFun q n : ℤ) =
      (n : ℤ) -
        ⌊((q : ℝ) - 2 + Real.sqrt (((q : ℝ) - 2) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1))) /
          (2 * (q : ℝ))⌋ := by
  rw [cloitreIterFun_def, Int.ofNat_sub (polygonalCount_le_self q n),
    intCast_polygonalCount_eq_floor hq hn]

private lemma polygonalCount_succ_of_eq {q n k : ℕ} (hn_eq : n = shiftedPolygonal q k) :
    polygonalCount q (n + 1) = k :=
  polygonalCount_eq_of_mem_Ioc (by omega) (by rw [hn_eq, shiftedPolygonal_succ]; omega)

private lemma cloitreIterFun_succ_cases {q n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℕ, 1 ≤ k ∧ n = shiftedPolygonal q k ∧ cloitreIterFun q (n + 1) = cloitreIterFun q n) ∨
      ((¬ ∃ k : ℕ, 1 ≤ k ∧ n = shiftedPolygonal q k) ∧
        cloitreIterFun q (n + 1) = cloitreIterFun q n + 1) := by
  let k := polygonalCount q n
  have hk_lo : shiftedPolygonal q k < n := shiftedPolygonal_polygonalCount_lt hn
  have hk_hi : n ≤ shiftedPolygonal q (k + 1) := le_shiftedPolygonal_polygonalCount_succ q n
  rcases eq_or_lt_of_le hk_hi with hn_eq | hn_lt
  · refine Or.inl ⟨k + 1, by omega, hn_eq, ?_⟩
    rw [cloitreIterFun_def, cloitreIterFun_def, polygonalCount_succ_of_eq hn_eq]
    change n + 1 - (k + 1) = n - k; omega
  · refine Or.inr ⟨fun ⟨j, _, hj_eq⟩ ↦ ?_, ?_⟩
    · subst hj_eq; rcases le_or_gt j k with hjk | hjk
      · have hle := (strictMono_shiftedPolygonal q).monotone hjk; omega
      · have hle := (strictMono_shiftedPolygonal q).monotone (by omega : k + 1 ≤ j); omega
    · have hkle : k < n := lt_of_le_of_lt (le_shiftedPolygonal q k) hk_lo
      rw [cloitreIterFun_def, cloitreIterFun_def,
        polygonalCount_eq_of_mem_Ioc (k := k) (by omega) (by omega)]
      change n + 1 - k = n - k + 1; omega

/-- For every $q \in \mathbb{N}$, `cloitreIterFun q` is monotone nondecreasing. -/
theorem monotone_cloitreIterFun (q : ℕ) : Monotone (cloitreIterFun q) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases cloitreIterFun_succ_cases (q := q) (n := n) (by omega) with
      ⟨_, _, _, heq⟩ | ⟨_, heq⟩ <;> omega

/-- Repetition criterion in terms of the orbit of $1$ under $a_q$: for $q, n \ge 1$,
$f_q(n + 1) = f_q(n)$ if and only if $n = a_q^{\circ (k - 1)}(1)$ for some $k \ge 1$. -/
theorem cloitreIterFun_succ_eq_iff_iterate {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    cloitreIterFun q (n + 1) = cloitreIterFun q n ↔
      ∃ k : ℕ, 1 ≤ k ∧ n = (stdHiccupSeq q)^[k - 1] 1 := by
  rcases cloitreIterFun_succ_cases (q := q) hn with ⟨k, hk1, hn_eq, heq⟩ | ⟨hnot, heq⟩
  · refine ⟨fun _ ↦ ⟨k, hk1, ?_⟩, fun _ ↦ heq⟩
    rw [iterate_stdHiccupSeq_one hq, ← shiftedPolygonal_eq_polygonalSeq_sub_one hk1, hn_eq]
  · refine ⟨fun h ↦ by rw [heq] at h; omega, ?_⟩
    rintro ⟨k, hk1, hk_eq⟩
    rw [iterate_stdHiccupSeq_one hq, ← shiftedPolygonal_eq_polygonalSeq_sub_one hk1] at hk_eq
    exact absurd ⟨k, hk1, hk_eq⟩ hnot

/-- Repetition criterion for $f_q$: for $q, n \ge 1$, $f_q(n + 1) = f_q(n)$ if and only if
$n = \Pi_q(k)$ for some $k \ge 1$. -/
theorem cloitreIterFun_succ_eq_iff {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    cloitreIterFun q (n + 1) = cloitreIterFun q n ↔
      ∃ k : ℕ, 1 ≤ k ∧ n = shiftedPolygonal q k := by
  rw [cloitreIterFun_succ_eq_iff_iterate hq hn]
  refine ⟨fun ⟨k, hk1, hk_eq⟩ ↦ ⟨k, hk1, ?_⟩, fun ⟨k, hk1, hk_eq⟩ ↦ ⟨k, hk1, ?_⟩⟩
  · rwa [iterate_stdHiccupSeq_one hq, ← shiftedPolygonal_eq_polygonalSeq_sub_one hk1] at hk_eq
  · rwa [iterate_stdHiccupSeq_one hq, ← shiftedPolygonal_eq_polygonalSeq_sub_one hk1]

private lemma iterate_cloitreIterFun_block {q n k r : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hn_eq : n = shiftedPolygonal q k + 1 + r) (hr : r ≤ q * k) :
    (cloitreIterFun q)^[q] n = n - q * (k - 1) - min q (r / k + 1) := by
  set ℓ := min q (r / k + 1)
  have hℓ_le_q : ℓ ≤ q := Nat.min_le_left _ _
  have hℓ_le_rk : ℓ ≤ r / k + 1 := Nat.min_le_right _ _
  have hℓ_pos : 1 ≤ ℓ := le_min hq (Nat.le_add_left 1 _)
  have hphase1 : ∀ t ≤ ℓ, (cloitreIterFun q)^[t] n = n - t * k := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_le_rk : t ≤ r / k := by omega
      have htk_le_r : t * k ≤ r :=
        le_trans (Nat.mul_le_mul_right k ht_le_rk) (Nat.div_mul_le_self r k)
      have hu_lo : shiftedPolygonal q k < n - t * k := by omega
      have hu_hi : n - t * k ≤ shiftedPolygonal q (k + 1) := by
        rw [shiftedPolygonal_succ]
        omega
      rw [Function.iterate_succ_apply', ih (by omega), cloitreIterFun_eq_of_mem_Ioc hu_lo hu_hi]
      rw [Nat.add_one_mul, Nat.sub_sub]
  rcases eq_or_lt_of_le hℓ_le_q with hℓ_eq | hℓ_lt
  · nth_rw 2 [← hℓ_eq]
    rw [hphase1 ℓ le_rfl, ← hℓ_eq]
    have hmul : ℓ * k = ℓ * (k - 1) + ℓ := by
      nth_rw 1 [show k = (k - 1) + 1 by omega]
      ring
    rw [hmul, Nat.sub_add_eq]
  · have hℓ_val : ℓ = r / k + 1 := min_eq_right (by omega)
    have hr_lt_ℓk : r < ℓ * k := by
      rw [hℓ_val, Nat.mul_comm]
      exact Nat.lt_mul_div_succ r hk
    have hℓk_le : ℓ * k ≤ r + k := by
      rw [hℓ_val, Nat.add_one_mul]
      have hdiv := Nat.div_mul_le_self r k
      omega
    have hSk : shiftedPolygonal q k = shiftedPolygonal q (k - 1) + q * (k - 1) + 1 := by
      simpa [Nat.sub_add_cancel hk] using shiftedPolygonal_succ q (k - 1)
    have hphase2 : ∀ s ≤ q - ℓ,
        (cloitreIterFun q)^[ℓ + s] n = n - ℓ * k - s * (k - 1) := by
      intro s hs
      induction s with
      | zero => simpa using hphase1 ℓ le_rfl
      | succ s ih =>
        have hs1_le_q : s + 1 ≤ q := by omega
        have hmul_le : (s + 1) * (k - 1) ≤ q * (k - 1) := Nat.mul_le_mul_right _ hs1_le_q
        have hu_lo : shiftedPolygonal q (k - 1) < n - ℓ * k - s * (k - 1) := by
          have hs_mul : s * (k - 1) + (k - 1) = (s + 1) * (k - 1) := by ring
          omega
        have hu_hi : n - ℓ * k - s * (k - 1) ≤ shiftedPolygonal q (k - 1 + 1) := by
          rw [Nat.sub_add_cancel hk]
          omega
        rw [show ℓ + (s + 1) = (ℓ + s) + 1 by omega, Function.iterate_succ_apply',
          ih (by omega), cloitreIterFun_eq_of_mem_Ioc hu_lo hu_hi]
        rw [Nat.add_one_mul, Nat.sub_sub]
    have hfinal := hphase2 (q - ℓ) le_rfl
    rw [Nat.add_sub_cancel' hℓ_le_q] at hfinal
    rw [hfinal]
    have hsum_sub : ℓ * k + (q - ℓ) * (k - 1) = q * (k - 1) + ℓ := by
      have h1 : ℓ * k = ℓ * (k - 1) + ℓ := by
        nth_rw 1 [show k = (k - 1) + 1 by omega]
        ring
      have h2 : ℓ * (k - 1) + (q - ℓ) * (k - 1) = q * (k - 1) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hℓ_le_q]
      omega
    rw [Nat.sub_sub, hsum_sub, ← Nat.sub_sub]

/-- Every iterate $(f_q)^{\circ t}(1)$ starting from $1$ equals $1$. -/
theorem iterate_cloitreIterFun_one (q t : ℕ) : (cloitreIterFun q)^[t] 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, cloitreIterFun_one]

/-- Every iterate $(f_q)^{\circ t}(n)$ starting from $n \ge 1$ is at least $1$. -/
theorem one_le_iterate_cloitreIterFun {q n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    1 ≤ (cloitreIterFun q)^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact one_le_cloitreIterFun ih

/-- Exact expression for the $q$-fold iterate of $f_q$ in terms of $C_q$: for $q, n \ge 1$,
$f_q^{\circ q}(n) = n + 1 - C_q(n)$. -/
theorem iterate_cloitreIterFun_eq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (cloitreIterFun q)^[q] n = n + 1 - hiccupComplCount q n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [iterate_cloitreIterFun_one, hiccupComplCount_of_le hq (by omega)]
  · let k := polygonalCount q n
    have hk_lo : shiftedPolygonal q k < n := shiftedPolygonal_polygonalCount_lt hn
    have hk_hi : n ≤ shiftedPolygonal q (k + 1) := le_shiftedPolygonal_polygonalCount_succ q n
    have hk1 : 1 ≤ k := by
      by_contra! hk0; have h1 : n ≤ 1 := by simpa [show k = 0 by omega] using hk_hi
      omega
    let r := n - (shiftedPolygonal q k + 1)
    have hn_eq : n = shiftedPolygonal q k + 1 + r := by omega
    have hr_le : r ≤ q * k := by rw [shiftedPolygonal_succ] at hk_hi; omega
    have hiter := iterate_cloitreIterFun_block hq hk1 hn_eq hr_le
    set ℓ := min q (r / k + 1)
    have hℓ_pos : 1 ≤ ℓ := le_min hq (Nat.le_add_left 1 _)
    have hℓ_le_q : ℓ ≤ q := Nat.min_le_left _ _
    have hc_prog : ∀ t ≤ q,
        hiccupCompl q (q * (k - 1) + 1 + t) = 1 + q * k.choose 2 + t * k := by
      intro t ht
      rcases lt_or_eq_of_le ht with ht_lt | ht_eq
      · have heq := hiccupCompl_eq_closed hq (j := q * (k - 1) + 1 + t) (m := k - 1) (r := t)
          (by omega) (by omega) ht_lt
        rw [heq, Nat.choose_two_right, Nat.sub_add_cancel hk1, Nat.mul_comm k (k - 1)]
      · rw [ht_eq]
        have hqk : q * (k - 1) + 1 + q = q * k + 1 := by
          nth_rw 2 [show k = (k - 1) + 1 by omega]; ring
        have heq := hiccupCompl_eq_closed hq (j := q * k + 1) (m := k) (r := 0)
          (by omega) (by omega) hq
        rw [hqk, heq, zero_mul, add_zero]
        have htri : k * (k + 1) / 2 = k.choose 2 + k := by
          have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
            simp [Nat.choose_succ_succ, Nat.add_comm]
          rw [← hchoose, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
        rw [htri, Nat.mul_add]; ring
    let j := q * (k - 1) + 1 + ℓ
    have hj1 : 1 ≤ j := by dsimp only [j]; omega
    have hcj_le : hiccupCompl q j ≤ n := by
      dsimp only [j]; rw [hc_prog ℓ hℓ_le_q]
      have hℓ_le_rk : ℓ ≤ r / k + 1 := Nat.min_le_right _ _
      have hmul : (ℓ - 1) * k ≤ r :=
        le_trans (Nat.mul_le_mul_right k (by omega : ℓ - 1 ≤ r / k)) (Nat.div_mul_le_self r k)
      have hsplit : ℓ * k = (ℓ - 1) * k + k := by nth_rw 1 [show ℓ = (ℓ - 1) + 1 by omega]; ring
      rw [hn_eq, shiftedPolygonal_def]; omega
    have hn_lt_cj1 : n < hiccupCompl q (j + 1) := by
      rcases lt_or_eq_of_le hℓ_le_q with hℓ_lt | hℓ_eq
      · have hℓ_val : ℓ = r / k + 1 := min_eq_right (by omega)
        have hr_lt : r < ℓ * k := by rw [hℓ_val, Nat.mul_comm]; exact Nat.lt_mul_div_succ r hk1
        have hj1_eq : j + 1 = q * (k - 1) + 1 + (ℓ + 1) := by dsimp only [j]; omega
        rw [hj1_eq, hc_prog (ℓ + 1) (by omega), hn_eq, shiftedPolygonal_def]
        have hmul : (ℓ + 1) * k = ℓ * k + k := by ring
        omega
      · have hj_qk : j = q * k + 1 := by
          dsimp only [j]; rw [hℓ_eq]; nth_rw 2 [show k = (k - 1) + 1 by omega]; ring
        have hcj_qk : hiccupCompl q (q * k + 1) = 1 + q * k.choose 2 + q * k := by
          have hqk : q * k + 1 = q * (k - 1) + 1 + q := by
            nth_rw 1 [show k = (k - 1) + 1 by omega]; ring
          rw [hqk, hc_prog q le_rfl]
        have hquot : (q * k + 1 + q - 1) / q = k + 1 := by
          have hnum : q * k + 1 + q - 1 = q * (k + 1) := by
            have hmul : q * (k + 1) = q * k + q := by ring
            omega
          rw [hnum, Nat.mul_div_right _ hq]
        rw [hj_qk, hiccupCompl_succ_eq hq (by omega), hcj_qk, hquot]
        have hSk1 : shiftedPolygonal q (k + 1) = q * k.choose 2 + k + q * k + 1 := by
          rw [shiftedPolygonal_succ, shiftedPolygonal_def]
        omega
    have hCq_eq : hiccupComplCount q n = j := by
      have h1 := (le_hiccupComplCount_iff hq hj1).mpr hcj_le
      have h2 := (hiccupComplCount_lt_iff hq (by omega)).mpr hn_lt_cj1; omega
    have hCq_le : hiccupComplCount q n ≤ n := hiccupComplCount_le_self q n
    rw [hiter, hCq_eq]; dsimp only [j] at hCq_eq hCq_le ⊢; omega

/-- For $q, n \ge 1$, the $q$-th iterate $f_q^{\circ q}(n)$ is at most $n$. -/
theorem iterate_cloitreIterFun_le_self {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (cloitreIterFun q)^[q] n ≤ n := by
  rw [iterate_cloitreIterFun_eq hq hn]; have h1 := one_le_hiccupComplCount hq hn; omega

/-- Representation of the standard hiccup sequence $a_q$ in terms of the $q$-fold iterate of $f_q$:
for $q, n \ge 1$, $a_q(n) = 2 n + q + 1 - f_q^{\circ q}(n)$. -/
theorem stdHiccupSeq_eq_sub_iterate_cloitreIterFun {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    stdHiccupSeq q n = 2 * n + q + 1 - (cloitreIterFun q)^[q] n := by
  rw [stdHiccupSeq_eq_add_hiccupComplCount hq hn, iterate_cloitreIterFun_eq hq hn]
  have h1 := one_le_hiccupComplCount hq hn; have hle := hiccupComplCount_le_self q n; omega

/-- Key polygonal-count shift identity $h_q(f_q^{\circ q}(n)) + 1 = h_q(n + 1)$ for $q, n \ge 1$. -/
theorem polygonalCount_iterate_cloitreIterFun {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    polygonalCount q ((cloitreIterFun q)^[q] n) + 1 = polygonalCount q (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [iterate_cloitreIterFun_one, polygonalCount_one]
    have h2 : polygonalCount q 2 = 1 :=
      polygonalCount_eq_of_mem_Ioc (by simp) (by rw [shiftedPolygonal_succ]; simp)
    rw [h2]
  · let k := polygonalCount q n
    have hk_lo : shiftedPolygonal q k < n := shiftedPolygonal_polygonalCount_lt hn
    have hk_hi : n ≤ shiftedPolygonal q (k + 1) := le_shiftedPolygonal_polygonalCount_succ q n
    have hk1 : 1 ≤ k := by
      by_contra! hk0; have h1 : n ≤ 1 := by simpa [show k = 0 by omega] using hk_hi
      omega
    let r := n - (shiftedPolygonal q k + 1)
    have hn_eq : n = shiftedPolygonal q k + 1 + r := by omega
    have hr_le : r ≤ q * k := by rw [shiftedPolygonal_succ] at hk_hi; omega
    have hiter := iterate_cloitreIterFun_block hq hk1 hn_eq hr_le
    set ℓ := min q (r / k + 1)
    have hSk : shiftedPolygonal q k = shiftedPolygonal q (k - 1) + q * (k - 1) + 1 := by
      simpa [Nat.sub_add_cancel hk1] using shiftedPolygonal_succ q (k - 1)
    rcases eq_or_lt_of_le hk_hi with hn_top | hn_lt
    · have hr_top : r = q * k := by rw [shiftedPolygonal_succ] at hn_top; omega
      have hℓ_top : ℓ = q := by
        dsimp only [ℓ]; rw [hr_top, Nat.mul_div_left _ hk1]; exact min_eq_left (by omega)
      have hu_eq : (cloitreIterFun q)^[q] n = shiftedPolygonal q k + 1 := by
        rw [hiter, hn_eq, hr_top, hℓ_top]
        have hqk : q * k = q * (k - 1) + q := by nth_rw 1 [show k = (k - 1) + 1 by omega]; ring
        omega
      have hc_u : polygonalCount q ((cloitreIterFun q)^[q] n) = k := by
        rw [hu_eq]
        exact polygonalCount_eq_of_mem_Ioc (by omega) (by rw [shiftedPolygonal_succ]; omega)
      rw [hc_u, polygonalCount_succ_of_eq hn_top]
    · have hr_lt : r < q * k := by rw [shiftedPolygonal_succ] at hn_lt; omega
      have hℓ_le_r1 : ℓ ≤ r + 1 :=
        le_trans (Nat.min_le_right _ _) (Nat.add_le_add_right (Nat.div_le_self r k) 1)
      have hℓ_le_q : ℓ ≤ q := Nat.min_le_left _ _
      have hu_lo : shiftedPolygonal q (k - 1) < (cloitreIterFun q)^[q] n := by
        rw [hiter, hn_eq, hSk]; omega
      have hu_hi : (cloitreIterFun q)^[q] n ≤ shiftedPolygonal q (k - 1 + 1) := by
        rw [Nat.sub_add_cancel hk1, hiter, hn_eq, hSk]
        rcases eq_or_lt_of_le hℓ_le_q with hℓ_eq | hℓ_lt
        · rw [hℓ_eq]
          have hqk : q * k = q * (k - 1) + q := by nth_rw 1 [show k = (k - 1) + 1 by omega]; ring
          omega
        · have hℓ_val : ℓ = r / k + 1 := min_eq_right (by omega)
          have hr_lt_ℓk : r < ℓ * k := by rw [hℓ_val, Nat.mul_comm]; exact Nat.lt_mul_div_succ r hk1
          have hℓk_split : ℓ * k = ℓ * (k - 1) + ℓ := by
            nth_rw 1 [show k = (k - 1) + 1 by omega]; ring
          have hmul_le : ℓ * (k - 1) ≤ q * (k - 1) := Nat.mul_le_mul_right _ hℓ_le_q
          omega
      rw [polygonalCount_eq_of_mem_Ioc hu_lo hu_hi,
        polygonalCount_eq_of_mem_Ioc (k := k) (by omega) (by omega), Nat.sub_add_cancel hk1]

/-- Cloitre's nested recurrence in $\mathbb{N}$: for $q, n \ge 1$,
$f_q(n + 1) = n - f_q^{\circ q}(n) + f_q^{\circ (q + 1)}(n)$. -/
theorem cloitreIterFun_succ_eq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    cloitreIterFun q (n + 1) =
      n - (cloitreIterFun q)^[q] n + (cloitreIterFun q)^[q + 1] n := by
  have hshift := polygonalCount_iterate_cloitreIterFun hq hn
  have hu_le : (cloitreIterFun q)^[q] n ≤ n := iterate_cloitreIterFun_le_self hq hn
  have hu_pos : 1 ≤ (cloitreIterFun q)^[q] n := one_le_iterate_cloitreIterFun hn q
  rw [Function.iterate_succ_apply']
  set u := (cloitreIterFun q)^[q] n
  have hpc_u : polygonalCount q u < u := polygonalCount_lt_self (q := q) hu_pos
  have hpc_n1 : polygonalCount q (n + 1) < n + 1 :=
    polygonalCount_lt_self (q := q) (n := n + 1) (by omega)
  rw [cloitreIterFun_def q (n + 1), cloitreIterFun_def q u]
  omega

/-- Cloitre's nested recurrence in $\mathbb{Z}$: for $q, n \ge 1$,
$f_q(n + 1) = n - f_q^{\circ q}(n) + f_q^{\circ (q + 1)}(n)$. -/
theorem intCast_cloitreIterFun_succ {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (cloitreIterFun q (n + 1) : ℤ) =
      (n : ℤ) - ((cloitreIterFun q)^[q] n : ℤ) + ((cloitreIterFun q)^[q + 1] n : ℤ) := by
  have hu_le := iterate_cloitreIterFun_le_self hq hn
  rw [cloitreIterFun_succ_eq hq hn, Nat.cast_add, Int.ofNat_sub hu_le]

/-- The $1$-indexed increasing enumeration $b_q = P_q^*$ of positive integers that are not
$(q + 2)$-gonal numbers. -/
noncomputable def nonPolygonalSeq (q n : ℕ) : ℕ :=
  seqCompl (polygonalSeq q) n

theorem nonPolygonalSeq_def (q n : ℕ) :
    nonPolygonalSeq q n = seqCompl (polygonalSeq q) n := rfl

@[simp, grind =]
theorem nonPolygonalSeq_zero (q : ℕ) : nonPolygonalSeq q 0 = 0 := rfl

private lemma infinite_nonPolygonalSet {q : ℕ} (hq : 1 ≤ q) :
    ({k : ℕ | 1 ≤ k ∧ k ∉ Set.range (polygonalSeq q)} : Set ℕ).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  refine ⟨polygonalSeq q N + 1, ⟨by omega, ?_⟩, ?_⟩
  · rintro ⟨m, hm_eq⟩
    rcases le_or_gt m N with hmN | hmN
    · have hle := (strictMono_polygonalSeq q).monotone hmN
      omega
    · have hle := (strictMono_polygonalSeq q).monotone (by omega : N + 1 ≤ m)
      have hsucc := polygonalSeq_succ q N
      have hpos : 1 ≤ q * (N + 1) := Nat.mul_pos hq (by omega)
      omega
  · have hle := le_polygonalSeq q N
    omega

/-- For $q, n \ge 1$, $b_q(n) \ge 1$. -/
theorem one_le_nonPolygonalSeq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    1 ≤ nonPolygonalSeq q n := by
  rw [nonPolygonalSeq_def, seqCompl_of_one_le _ hn]
  exact (Nat.nth_mem_of_infinite (infinite_nonPolygonalSet hq) (n - 1)).1

/-- Every iterate $(b_q)^{\circ m}(n)$ for $q, n \ge 1$ is at least $1$. -/
theorem one_le_iterate_nonPolygonalSeq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    1 ≤ (nonPolygonalSeq q)^[m] n := by
  induction m with
  | zero => exact hn
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact one_le_nonPolygonalSeq hq ih

/-- Galois equivalence between $f_q$ and $b_q$: for $q, t, n \ge 1$,
$f_q(t) \le n \iff t \le b_q(n)$. -/
theorem cloitreIterFun_le_iff_le_nonPolygonalSeq {q t n : ℕ}
    (hq : 1 ≤ q) (ht : 1 ≤ t) (hn : 1 ≤ n) :
    cloitreIterFun q t ≤ n ↔ t ≤ nonPolygonalSeq q n := by
  classical
  let p : ℕ → Prop := fun k ↦ 1 ≤ k ∧ k ∉ Set.range (polygonalSeq q)
  have hinf : (Set.ofPred p).Infinite := infinite_nonPolygonalSet hq
  have hcnt : Nat.count p t = cloitreIterFun q t - 1 := by
    rw [Nat.count_eq_card_filter_range]
    let A := (Finset.Icc 1 (t - 1)).filter (· ∈ Set.range (polygonalSeq q))
    let B := (Finset.Icc 1 (t - 1)).filter (· ∉ Set.range (polygonalSeq q))
    have hB_eq : (Finset.range t).filter p = B := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, p, B]
      exact ⟨fun ⟨hkt, hk1, hnot⟩ ↦ ⟨⟨hk1, by omega⟩, hnot⟩,
        fun ⟨⟨hk1, hkt⟩, hnot⟩ ↦ ⟨by omega, hk1, hnot⟩⟩
    have hA_card : A.card = polygonalCount q t := by
      rw [polygonalCount_eq_card_filter]
      let S := (Finset.Icc 1 t).filter (fun k ↦ shiftedPolygonal q k < t)
      have hA_img : A = S.image (shiftedPolygonal q) := by
        ext m; simp only [A, S, Finset.mem_filter, Finset.mem_Icc, Set.mem_range, Finset.mem_image]
        refine ⟨?_, fun ⟨k, ⟨⟨hk1, _⟩, hkt⟩, hk_eq⟩ ↦ ?_⟩
        · rintro ⟨⟨_, hmt⟩, j, rfl⟩
          have hj_le : j + 1 ≤ t := by have hle := le_polygonalSeq q j; omega
          refine ⟨j + 1, ⟨⟨by omega, hj_le⟩, ?_⟩, rfl⟩
          rw [shiftedPolygonal_succ_eq_polygonalSeq]; omega
        · subst hk_eq
          exact ⟨⟨le_trans hk1 (le_shiftedPolygonal q k), by omega⟩,
            k - 1, (shiftedPolygonal_eq_polygonalSeq_sub_one hk1).symm⟩
      rw [hA_img, Finset.card_image_of_injective _ (strictMono_shiftedPolygonal q).injective]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc 1 (t - 1)) (p := (· ∈ Set.range (polygonalSeq q)))
    change A.card + B.card = (Finset.Icc 1 (t - 1)).card at hsum
    have hpc_lt := polygonalCount_lt_self (q := q) ht
    rw [Nat.card_Icc, hA_card] at hsum; rw [hB_eq, cloitreIterFun_def]; omega
  rw [nonPolygonalSeq_def, seqCompl_of_one_le _ hn]
  change cloitreIterFun q t ≤ n ↔ t ≤ Nat.nth p (n - 1)
  have hlt := Nat.lt_nth_iff_count_lt hinf (a := n - 1) (b := t)
  have hf1 : 1 ≤ cloitreIterFun q t := one_le_cloitreIterFun ht
  rw [hcnt] at hlt; omega

/-- The $q$-fold composition of the non-$(q + 2)$-gonal enumeration $b_q$ equals the standard
hiccup sequence minus $1$: for $q, n \ge 1$, $b_q^{\circ q}(n) = a_q(n) - 1$. -/
theorem iterate_nonPolygonalSeq_eq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (nonPolygonalSeq q)^[q] n = stdHiccupSeq q n - 1 := by
  have hgalois_iter : ∀ (m : ℕ) {t u : ℕ}, 1 ≤ t → 1 ≤ u →
      ((cloitreIterFun q)^[m] t ≤ u ↔ t ≤ (nonPolygonalSeq q)^[m] u) := by
    intro m; induction m with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
      intro t u ht hu
      rw [Function.iterate_succ_apply, ih (one_le_cloitreIterFun ht) hu,
        cloitreIterFun_le_iff_le_nonPolygonalSeq hq ht (one_le_iterate_nonPolygonalSeq hq hu m),
        ← Function.iterate_succ_apply' (nonPolygonalSeq q) m u]
  set N := stdHiccupSeq q n
  have hN_ge : n + q + 1 ≤ N := le_stdHiccupSeq hn
  have hN_notMem : N ∉ hiccupMissingSet 0 (q + 2) 1 2 := fun h ↦
    (mem_hiccupMissingSet_iff.mp h).2 (mem_hiccupRange_iff.mpr ⟨n, hn, (stdHiccupSeq_def q n).symm⟩)
  have hCN_pred : hiccupComplCount q (N - 1) = hiccupComplCount q N := by
    have hsucc : hiccupComplCount q ((N - 1) + 1) = hiccupComplCount q (N - 1) := by
      simp only [hiccupComplCount_eq_missingCount hq]
      exact hiccupMissingCount_succ_of_notMem (by rwa [Nat.sub_add_cancel (by omega)])
    rw [Nat.sub_add_cancel (by omega)] at hsucc; exact hsucc.symm
  have hCN : hiccupComplCount q N = hiccupComplCount q n + q := hiccupComplCount_stdHiccupSeq hq hn
  have haC : N = n + q + hiccupComplCount q n := stdHiccupSeq_eq_add_hiccupComplCount hq hn
  have hg_pred : (cloitreIterFun q)^[q] (N - 1) = n := by
    rw [iterate_cloitreIterFun_eq hq (by omega), hCN_pred, hCN]; omega
  have hg_N : (cloitreIterFun q)^[q] N = n + 1 := by
    rw [iterate_cloitreIterFun_eq hq (by omega), hCN]; omega
  apply le_antisymm
  · by_contra! hgt
    have hle := (hgalois_iter q (by omega : 1 ≤ N) hn).mpr (by omega)
    omega
  · rw [← hgalois_iter q (by omega : 1 ≤ N - 1) hn, hg_pred]

/-- Interval-containment counting representation $f_q(n) = \#\{k \in \mathbb{N}_{\ge 1} :
k \le n \le \Pi_q(k)\}$. -/
theorem cloitreIterFun_eq_natCard (q n : ℕ) :
    cloitreIterFun q n = Nat.card {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ n ≤ shiftedPolygonal q k} := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [cloitreIterFun_zero]
    have hempty : IsEmpty {k : ℕ | 1 ≤ k ∧ k ≤ 0 ∧ 0 ≤ shiftedPolygonal q k} :=
      ⟨fun ⟨k, hk1, hk0, _⟩ ↦ by omega⟩
    exact (Nat.card_eq_zero.mpr (Or.inl hempty)).symm
  · let A := (Finset.Icc 1 n).filter (fun k ↦ shiftedPolygonal q k < n)
    let B := (Finset.Icc 1 n).filter (fun k ↦ ¬ shiftedPolygonal q k < n)
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc 1 n) (p := fun k ↦ shiftedPolygonal q k < n)
    change A.card + B.card = (Finset.Icc 1 n).card at hsum
    have hA : A.card = polygonalCount q n := (polygonalCount_eq_card_filter q n).symm
    have hB : Nat.card {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ n ≤ shiftedPolygonal q k} = B.card := by
      have heq : {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ n ≤ shiftedPolygonal q k} ≃ {k // k ∈ B} :=
        Equiv.subtypeEquivRight fun k ↦ by
          change (1 ≤ k ∧ k ≤ n ∧ n ≤ shiftedPolygonal q k) ↔ k ∈ B
          simp only [B, Finset.mem_filter, Finset.mem_Icc, not_lt]; tauto
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [Nat.card_Icc] at hsum; rw [hB, cloitreIterFun_def]; omega

/-- Prefix-sum lattice-point counting formula $\sum_{n=1}^N f_q(n) =
\#\{(u, v) \in \mathbb{N}_{\ge 1}^2 : v \le u \le \Pi_q(v),\ u \le N\}$. -/
theorem sum_cloitreIterFun_eq_natCard (q N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, cloitreIterFun q n =
      Nat.card {p : ℕ × ℕ |
        1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ shiftedPolygonal q p.2 ∧ p.1 ≤ N} := by
  let S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    (fun p ↦ p.2 ≤ p.1 ∧ p.1 ≤ shiftedPolygonal q p.2)
  have hcardS :
      Nat.card {p : ℕ × ℕ |
        1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ shiftedPolygonal q p.2 ∧ p.1 ≤ N} = S.card := by
    have heq :
        {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ shiftedPolygonal q p.2 ∧ p.1 ≤ N} ≃
          {p // p ∈ S} :=
      Equiv.subtypeEquivRight fun p ↦ by
        change (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ shiftedPolygonal q p.2 ∧ p.1 ≤ N) ↔ p ∈ S
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨fun ⟨hu1, hv1, hvu, huv, huN⟩ ↦ ⟨⟨⟨hu1, huN⟩, ⟨hv1, by omega⟩⟩, hvu, huv⟩,
          fun ⟨⟨⟨hu1, huN⟩, ⟨hv1, _⟩⟩, hvu, huv⟩ ↦ ⟨hu1, hv1, hvu, huv, huN⟩⟩
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hbiU : S = (Finset.Icc 1 N).biUnion fun u ↦
      ((Finset.Icc 1 u).filter (fun v ↦ u ≤ shiftedPolygonal q v)).image (fun v ↦ (u, v)) := by
    ext ⟨u, v⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_image]
    refine ⟨fun ⟨⟨⟨hu1, huN⟩, ⟨hv1, _⟩⟩, hvu, huv⟩ ↦ ⟨u, ⟨hu1, huN⟩, v, ⟨⟨hv1, hvu⟩, huv⟩, rfl⟩,
      ?_⟩
    rintro ⟨u', ⟨hu1, huN⟩, v', ⟨⟨hv1, hvu⟩, huv⟩, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨⟨⟨hu1, huN⟩, ⟨hv1, by omega⟩⟩, hvu, huv⟩
  rw [hcardS, hbiU, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), cloitreIterFun_eq_natCard]
    let Bu := (Finset.Icc 1 u).filter (fun v ↦ u ≤ shiftedPolygonal q v)
    have heq : {k : ℕ | 1 ≤ k ∧ k ≤ u ∧ u ≤ shiftedPolygonal q k} ≃ {v // v ∈ Bu} :=
      Equiv.subtypeEquivRight fun v ↦ by
        change (1 ≤ v ∧ v ≤ u ∧ u ≤ shiftedPolygonal q v) ↔ v ∈ Bu
        simp only [Bu, Finset.mem_filter, Finset.mem_Icc]; tauto
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, hp_eq⟩
    exact hne (Prod.mk.inj hp_eq).1.symm

/-- Generalized Connell sequence $K_{d, q}$ with modulus $d$ and row lengths increasing by $q$,
starting at $K_{d, q}(1) = 1$ (with $0 \mapsto 0$) and increasing by $1$ after a $(q + 2)$-gonal
index and by $d$ otherwise. -/
def genConnellSeq (d q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    genConnellSeq d q (n + 1) + if ∃ k ≥ 1, n + 1 = shiftedPolygonal q k then 1 else d

@[simp, grind =]
theorem genConnellSeq_zero (d q : ℕ) : genConnellSeq d q 0 = 0 := rfl

@[simp, grind =]
theorem genConnellSeq_one (d q : ℕ) : genConnellSeq d q 1 = 1 := rfl

/-- Step recurrence for `genConnellSeq` at $n \ge 1$. -/
theorem genConnellSeq_succ {d q n : ℕ} (hn : 1 ≤ n) :
    genConnellSeq d q (n + 1) =
      genConnellSeq d q n + if ∃ k ≥ 1, n = shiftedPolygonal q k then 1 else d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rfl

/-- Closed expression $K_{d, q}(n) = n + (d - 1)(f_q(n) - 1)$ for the generalized Connell sequence
($d \ge 2$, $q, n \ge 1$). -/
theorem genConnellSeq_eq {d q n : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    genConnellSeq d q n = n + (d - 1) * (cloitreIterFun q n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [genConnellSeq_succ (by omega), ih (by omega)]
    split_ifs with hex
    · rw [(cloitreIterFun_succ_eq_iff hq (by omega)).mpr hex]; omega
    · rcases cloitreIterFun_succ_cases (q := q) (n := m + 1) (by omega) with
        ⟨k, hk1, hm_eq, _⟩ | ⟨_, hf_succ⟩
      · exact absurd ⟨k, hk1, hm_eq⟩ hex
      · have hf1 : 1 ≤ cloitreIterFun q (m + 1) := one_le_cloitreIterFun (by omega)
        rw [hf_succ, show cloitreIterFun q (m + 1) + 1 - 1 =
          (cloitreIterFun q (m + 1) - 1) + 1 by omega, Nat.mul_add_one]
        omega

/-! ### Subsection 5.3: Dispersions and Weighted-Lexicographic Pair Ranks -/

/-- Dispersion array $\mathcal{D}_q(j, t) = c_q(j) + j t + q \binom{t + 1}{2}$ associated with the
standard $(0, q + 2, 1, 2)$-hiccup sequence $a_q$. -/
noncomputable def hiccupDispersion (q j t : ℕ) : ℕ :=
  hiccupCompl q j + j * t + q * (t + 1).choose 2

theorem hiccupDispersion_def (q j t : ℕ) :
    hiccupDispersion q j t = hiccupCompl q j + j * t + q * (t + 1).choose 2 := rfl

@[simp, grind =]
theorem hiccupDispersion_zero_right (q j : ℕ) :
    hiccupDispersion q j 0 = hiccupCompl q j := by
  simp [hiccupDispersion]

/-- The first row $\mathcal{D}_q(1, t)$ of the dispersion array is the $(q + 2)$-gonal sequence
$P_q(t)$. -/
theorem hiccupDispersion_one_left (q t : ℕ) :
    hiccupDispersion q 1 t = polygonalSeq q t := by
  rw [hiccupDispersion_def, hiccupCompl_one, polygonalSeq_def]
  ring

/-- Every row $t \mapsto \mathcal{D}_q(j, t)$ ($q, j \ge 1$) is the orbit of $c_q(j)$ under $a_q$:
$\mathcal{D}_q(j, t) = a_q^{\circ t}(c_q(j))$. -/
theorem hiccupDispersion_eq_iterate_stdHiccupSeq {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) (t : ℕ) :
    hiccupDispersion q j t = (stdHiccupSeq q)^[t] (hiccupCompl q j) := by
  rw [iterate_stdHiccupSeq_eq hq (one_le_hiccupCompl hq hj) t,
    hiccupComplCount_hiccupCompl hq hj, hiccupDispersion_def]
  ring

/-- For $q, j \ge 1$ and $t \ge 0$, every dispersion entry $\mathcal{D}_q(j, t)$ is positive. -/
theorem one_le_hiccupDispersion {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) (t : ℕ) :
    1 ≤ hiccupDispersion q j t := by
  rw [hiccupDispersion_eq_iterate_stdHiccupSeq hq hj t]
  exact one_le_iterate_stdHiccupSeq (one_le_hiccupCompl hq hj) t

/-- Row-successor identity $a_q(\mathcal{D}_q(j, t)) = \mathcal{D}_q(j, t + 1)$ for $q, j \ge 1$
and $t \ge 0$. -/
theorem stdHiccupSeq_hiccupDispersion {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) (t : ℕ) :
    stdHiccupSeq q (hiccupDispersion q j t) = hiccupDispersion q j (t + 1) := by
  rw [hiccupDispersion_eq_iterate_stdHiccupSeq hq hj t,
    hiccupDispersion_eq_iterate_stdHiccupSeq hq hj (t + 1), Function.iterate_succ_apply']

/-- Injectivity of the dispersion array $\mathcal{D}_q$ on $\{(j, t) \in \mathbb{N}^2 : j \ge 1\}$
for $q \ge 1$. -/
theorem hiccupDispersion_inj {q j₁ t₁ j₂ t₂ : ℕ} (hq : 1 ≤ q) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (heq : hiccupDispersion q j₁ t₁ = hiccupDispersion q j₂ t₂) : (j₁, t₁) = (j₂, t₂) := by
  induction t₁ generalizing t₂ with
  | zero =>
    rcases t₂ with _ | s
    · simp only [hiccupDispersion_zero_right] at heq
      exact Prod.ext ((strictMono_hiccupCompl hq).injective heq) rfl
    · rw [hiccupDispersion_zero_right, ← stdHiccupSeq_hiccupDispersion hq hj₂ s] at heq
      have hmem := (mem_hiccupMissingSet_iff.mp (hiccupCompl_mem_missingSet hq hj₁)).2
      exact False.elim (hmem (mem_hiccupRange_iff.mpr
        ⟨hiccupDispersion q j₂ s, one_le_hiccupDispersion hq hj₂ s,
          by rw [← stdHiccupSeq_def, heq]⟩))
  | succ t₁ ih =>
    rcases t₂ with _ | s
    · rw [hiccupDispersion_zero_right, ← stdHiccupSeq_hiccupDispersion hq hj₁ t₁] at heq
      have hmem := (mem_hiccupMissingSet_iff.mp (hiccupCompl_mem_missingSet hq hj₂)).2
      exact False.elim (hmem (mem_hiccupRange_iff.mpr
        ⟨hiccupDispersion q j₁ t₁, one_le_hiccupDispersion hq hj₁ t₁,
          by rw [← stdHiccupSeq_def, ← heq]⟩))
    · rw [← stdHiccupSeq_hiccupDispersion hq hj₁ t₁,
        ← stdHiccupSeq_hiccupDispersion hq hj₂ s] at heq
      have hpre := injOn_stdHiccupSeq q
        (one_le_hiccupDispersion hq hj₁ t₁) (one_le_hiccupDispersion hq hj₂ s) heq
      rcases Prod.mk.inj (ih hpre) with ⟨rfl, rfl⟩; rfl

/-- Every positive integer $m \ge 1$ occurs at a unique position $(j, t)$ ($j \ge 1$, $t \ge 0$) in
the dispersion array $\mathcal{D}_q$ ($q \ge 1$). -/
theorem existsUnique_hiccupDispersion {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    ∃! jt : ℕ × ℕ, 1 ≤ jt.1 ∧ hiccupDispersion q jt.1 jt.2 = m := by
  have hex : ∀ k : ℕ, 1 ≤ k → ∃ jt : ℕ × ℕ, 1 ≤ jt.1 ∧ hiccupDispersion q jt.1 jt.2 = k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1
      by_cases hmiss : k ∈ hiccupMissingSet 0 (q + 2) 1 2
      · rw [← image_hiccupCompl_Ici_one hq] at hmiss
        rcases hmiss with ⟨j, hj, hcj⟩; exact ⟨(j, 0), hj, by simpa using hcj⟩
      · have hrange : k ∈ hiccupRange 0 (q + 2) 1 2 :=
          by_contra fun hnr ↦ hmiss (mem_hiccupMissingSet_iff.mpr ⟨hk1, hnr⟩)
        rcases mem_hiccupRange_iff.mp hrange with ⟨n, hn1, hnk⟩
        rw [← stdHiccupSeq_def] at hnk
        have hlt : n < k := by have hle := le_stdHiccupSeq (q := q) hn1; omega
        rcases ih n hlt hn1 with ⟨⟨j, t⟩, hj1, hjt⟩
        exact ⟨(j, t + 1), hj1, by rw [← stdHiccupSeq_hiccupDispersion hq hj1 t, hjt, hnk]⟩
  rcases hex m hm with ⟨⟨j, t⟩, hj1, hjt⟩
  exact ⟨(j, t), ⟨hj1, hjt⟩, fun ⟨j', t'⟩ ⟨hj'1, hjt'⟩ ↦
    hiccupDispersion_inj hq hj'1 hj1 (hjt'.trans hjt.symm)⟩

/-- Bundled bijection between dispersion index pairs $\{(j, t) \in \mathbb{N}^2 : j \ge 1\}$ and
positive integers $\{m \in \mathbb{N} : m \ge 1\}$ for $q \ge 1$. -/
noncomputable def hiccupDispersionEquiv {q : ℕ} (hq : 1 ≤ q) :
    {jt : ℕ × ℕ // 1 ≤ jt.1} ≃ {m : ℕ // 1 ≤ m} :=
  Equiv.ofBijective
    (fun jt ↦ ⟨hiccupDispersion q jt.1.1 jt.1.2, one_le_hiccupDispersion hq jt.2 jt.1.2⟩)
    ⟨fun x y hxy ↦ Subtype.ext (hiccupDispersion_inj hq x.2 y.2 (congrArg Subtype.val hxy)),
      fun ⟨m, hm⟩ ↦ by
        rcases (existsUnique_hiccupDispersion hq hm).exists with ⟨jt, hjt1, hjt_eq⟩
        exact ⟨⟨jt, hjt1⟩, Subtype.ext hjt_eq⟩⟩

@[simp, grind =]
theorem coe_hiccupDispersionEquiv_apply {q : ℕ} (hq : 1 ≤ q) (jt : {jt : ℕ × ℕ // 1 ≤ jt.1}) :
    ((hiccupDispersionEquiv hq jt : {m : ℕ // 1 ≤ m}) : ℕ) = hiccupDispersion q jt.1.1 jt.1.2 := rfl

@[simp, grind =]
theorem hiccupDispersion_hiccupDispersionEquiv_symm {q : ℕ} (hq : 1 ≤ q) (m : {m : ℕ // 1 ≤ m}) :
    hiccupDispersion q ((hiccupDispersionEquiv hq).symm m).1.1
      ((hiccupDispersionEquiv hq).symm m).1.2 = m.1 :=
  congrArg Subtype.val ((hiccupDispersionEquiv hq).apply_symm_apply m)

/-- The $1$-indexed rank $R_q(u, v)$ of $(u, v) \in \mathbb{N}^2$ ordered first by weight
$u + q v$ and then by second coordinate $v$. -/
noncomputable def hiccupPairRank (q u v : ℕ) : ℕ :=
  1 + Nat.card {p : ℕ × ℕ | p.1 + q * p.2 < u + q * v ∨ (p.1 + q * p.2 = u + q * v ∧ p.2 < v)}

theorem hiccupPairRank_def (q u v : ℕ) :
    hiccupPairRank q u v =
      1 + Nat.card {p : ℕ × ℕ |
        p.1 + q * p.2 < u + q * v ∨ (p.1 + q * p.2 = u + q * v ∧ p.2 < v)} := rfl

private lemma card_filter_weight_lt {q M : ℕ} (hq : 1 ≤ q) :
    ∀ h ≤ M,
      ((Finset.Iic M ×ˢ Finset.Iic M).filter (fun p ↦ p.1 + q * p.2 < h)).card =
        hiccupCompl q (h + 1) - 1 := by
  let U := Finset.Iic M ×ˢ Finset.Iic M
  intro h; induction h with
  | zero => intro _; simp [hiccupCompl_one]
  | succ h ih =>
    intro hhM
    let A := U.filter (fun p ↦ p.1 + q * p.2 < h)
    let E := U.filter (fun p ↦ p.1 + q * p.2 = h)
    have hunion : U.filter (fun p ↦ p.1 + q * p.2 < h + 1) = A ∪ E := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, A, E]
      constructor
      · rintro ⟨hpU, hlt⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h1 | h2
        · exact Or.inl ⟨hpU, h1⟩
        · exact Or.inr ⟨hpU, h2⟩
      · rintro (⟨hpU, h1⟩ | ⟨hpU, h2⟩) <;> exact ⟨hpU, by omega⟩
    have hdisj : Disjoint A E := Finset.disjoint_left.mpr fun p hpA hpE ↦ by
      simp only [A, E, Finset.mem_filter] at hpA hpE; omega
    have hE_img : E = (Finset.Iic (h / q)).image (fun b ↦ (h - q * b, b)) := by
      ext ⟨a, b⟩
      simp only [E, U, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨_, hab⟩
        exact ⟨b, (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; omega), by omega, rfl⟩
      · rintro ⟨b', hb', rfl, rfl⟩
        have hqb : q * b' ≤ h := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp hb'
        have hb'_le : b' ≤ h := le_trans hb' (Nat.div_le_self h q)
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hcardE : E.card = h / q + 1 := by
      rw [hE_img, Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2),
        Nat.card_Iic]
    have hsucc := hiccupCompl_succ_eq hq (j := h + 1) (by omega)
    have hquot : (h + 1 + q - 1) / q = h / q + 1 := by
      rw [show h + 1 + q - 1 = h + q by omega, Nat.add_div_right h hq]
    have hc_pos : 1 ≤ hiccupCompl q (h + 1) := one_le_hiccupCompl hq (by omega)
    have hA : A.card = hiccupCompl q (h + 1) - 1 := ih (by omega)
    rw [hquot] at hsucc
    change (U.filter (fun p ↦ p.1 + q * p.2 < h + 1)).card = hiccupCompl q (h + 1 + 1) - 1
    rw [hunion, Finset.card_union_of_disjoint hdisj, hA, hcardE, hsucc]
    generalize h / q = d
    omega

/-- Explicit formula $R_q(u, v) = c_q(u + 1) + (u + 1) v + q \binom{v + 1}{2}$ for the
weighted-lexicographic rank of $(u, v) \in \mathbb{N}^2$ ($q \ge 1$). -/
theorem hiccupPairRank_eq {q : ℕ} (hq : 1 ≤ q) (u v : ℕ) :
    hiccupPairRank q u v = hiccupCompl q (u + 1) + (u + 1) * v + q * (v + 1).choose 2 := by
  let h := u + q * v
  let U := Finset.Iic h ×ˢ Finset.Iic h
  let A := U.filter (fun p ↦ p.1 + q * p.2 < h)
  let B := U.filter (fun p ↦ p.1 + q * p.2 = h ∧ p.2 < v)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB ↦ by
    simp only [A, B, Finset.mem_filter] at hpA hpB; omega
  have hcard_set :
      Nat.card {p : ℕ × ℕ | p.1 + q * p.2 < h ∨ (p.1 + q * p.2 = h ∧ p.2 < v)} =
        (A ∪ B).card := by
    have heq :
        {p : ℕ × ℕ | p.1 + q * p.2 < h ∨ (p.1 + q * p.2 = h ∧ p.2 < v)} ≃ {p // p ∈ A ∪ B} :=
      Equiv.subtypeEquivRight fun ⟨a, b⟩ ↦ by
        change (a + q * b < h ∨ (a + q * b = h ∧ b < v)) ↔ (a, b) ∈ A ∪ B
        simp only [Finset.mem_union, A, B, U, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
        have hqb_le : ∀ {x y : ℕ}, x + q * y ≤ h → x ≤ h ∧ y ≤ h := fun {x y} hxy ↦ by
          have hy : y ≤ q * y := Nat.le_mul_of_pos_left y hq
          exact ⟨by omega, by omega⟩
        constructor
        · rintro (hlt | ⟨heq_w, hlt_v⟩)
          · exact Or.inl ⟨hqb_le hlt.le, hlt⟩
          · exact Or.inr ⟨hqb_le heq_w.le, heq_w, hlt_v⟩
        · rintro (⟨_, hlt⟩ | ⟨_, heq_w, hlt_v⟩)
          · exact Or.inl hlt
          · exact Or.inr ⟨heq_w, hlt_v⟩
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hB_img : B = (Finset.range v).image (fun b ↦ (h - q * b, b)) := by
    ext ⟨a, b⟩
    simp only [B, U, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hab, hbv⟩; exact ⟨b, hbv, by omega, rfl⟩
    · rintro ⟨b', hb', rfl, rfl⟩
      have hqb : q * b' < q * v := Nat.mul_lt_mul_of_pos_left hb' hq
      have hqv : v ≤ q * v := Nat.le_mul_of_pos_left v hq
      have h_def : h = u + q * v := rfl
      exact ⟨⟨by omega, by omega⟩, by omega, hb'⟩
  have hcardB : B.card = v := by
    rw [hB_img, Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2),
      Finset.card_range]
  have hcardA : A.card = hiccupCompl q (h + 1) - 1 := card_filter_weight_lt hq h le_rfl
  have hc_pos : 1 ≤ hiccupCompl q (h + 1) := one_le_hiccupCompl hq (by omega)
  have hrank_mid : hiccupPairRank q u v = hiccupCompl q (u + q * v + 1) + v := by
    rw [hiccupPairRank_def]
    change 1 + Nat.card {p : ℕ × ℕ | p.1 + q * p.2 < h ∨ (p.1 + q * p.2 = h ∧ p.2 < v)} =
      hiccupCompl q (h + 1) + v
    rw [hcard_set, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]; omega
  rw [hrank_mid]
  clear h U A B hdisj hcard_set hB_img hcardB hcardA hc_pos hrank_mid
  induction v with
  | zero => simp
  | succ v ih =>
    have hshift : u + q * (v + 1) + 1 = (u + q * v + 1) + q := by ring
    rw [hshift, hiccupCompl_add_eq hq (by omega)]
    have hc1 : 1 ≤ hiccupCompl q (u + q * v + 1) := one_le_hiccupCompl hq (by omega)
    have hstep : hiccupCompl q (u + q * v + 1) + (u + q * v + 1) + q - 1 + (v + 1) =
        (hiccupCompl q (u + q * v + 1) + v) + (u + 1) + q * (v + 1) := by
      have hmul : q * (v + 1) = q * v + q := by ring
      omega
    rw [hstep, ih]
    simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
    ring

/-- Bridge identifying the pair rank $R_q(u, v)$ with the dispersion entry
$\mathcal{D}_q(u + 1, v)$ for $q \ge 1$. -/
theorem hiccupPairRank_eq_hiccupDispersion {q : ℕ} (hq : 1 ≤ q) (u v : ℕ) :
    hiccupPairRank q u v = hiccupDispersion q (u + 1) v := by
  rw [hiccupPairRank_eq hq u v, hiccupDispersion_def]

/-- The standard hiccup sequence $a_q$ maps the rank of $(u, v)$ to the rank of $(u, v + 1)$ for
$q \ge 1$ and $u, v \ge 0$. -/
theorem stdHiccupSeq_hiccupPairRank {q : ℕ} (hq : 1 ≤ q) (u v : ℕ) :
    stdHiccupSeq q (hiccupPairRank q u v) = hiccupPairRank q u (v + 1) := by
  rw [hiccupPairRank_eq_hiccupDispersion hq u v, hiccupPairRank_eq_hiccupDispersion hq u (v + 1),
    stdHiccupSeq_hiccupDispersion hq (by omega) v]

/-- Inverse bridge $\mathcal{D}_q(j, t) = R_q(j - 1, t)$ for $q, j \ge 1$ and $t \ge 0$. -/
theorem hiccupDispersion_eq_hiccupPairRank {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) (t : ℕ) :
    hiccupDispersion q j t = hiccupPairRank q (j - 1) t := by
  rw [hiccupPairRank_eq_hiccupDispersion hq (j - 1) t, Nat.sub_add_cancel hj]

/-- Verification of the first seven terms of the classical Connell sequence $K_{2, 1}$. -/
theorem map_genConnellSeq_two_one :
    [1, 2, 3, 4, 5, 6, 7].map (genConnellSeq 2 1) = [1, 2, 4, 5, 7, 9, 10] := by
  decide

end HiccupSequence
