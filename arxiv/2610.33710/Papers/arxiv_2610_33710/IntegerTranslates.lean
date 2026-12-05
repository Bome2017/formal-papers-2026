module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuowei Liu, "Weak mixing and
   non-recurrence along finitely generated multiplicative semigroups of $\mathbb N$",
   arXiv:2610.33710, https://arxiv.org/abs/2610.33710. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Dynamics.Topological.SubsystemSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2610_33710.SpectralMeasures

import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import Mathlib.MeasureTheory.Group.AddCircle
import Papers.arxiv_2610_33710.GaussianShift
import Papers.arxiv_2610_33710.GrivauxCriterion

/-!
# Positive Integer Translates and Compact Symbolic Subshift Realizations

This module formalizes the general positive integer translate non-recurrence theorem and the
compact symbolic subshift realization engine of Section 4 of Zhuowei Liu, *"Weak mixing and
non-recurrence along finitely generated multiplicative semigroups of $\mathbb N$"*
(`arXiv:2610.33710`), under standard Lean axioms:

1. **Positive integer translates and circle-rotation separation**: the positive translate set
   `intTranslatePos R h` representing $(R + h) \cap \mathbb{N}_{> 0}$, its monotonicity and boolean
   identities, and uniform separation from $1$ along rational circle rotations $\mathrm{e}(1 / c)$
   for shifted multiples when $0 < |h| < c$ (`fourier_one_div_ne_one_of_not_dvd`,
   `fourier_one_div_pow_translate_eq`, `norm_fourier_one_div_pow_translate_ge`).
2. **Weak mixing and non-recurrence along positive integer translates**: for any subset
   $R \subseteq F \cup \bigcup_{i = 1}^s E_i$ covered by a finite set $F$ and finitely many infinite
   sets $E_i$ satisfying `HasTailGcdAtTop (E i)`, and any nonzero shift $h \in \mathbb{Z}$, there
   exist an invertible atomless standard Borel probability-preserving weakly mixing system
   $(X, \mu, T)$ and a positive-measure Borel set $A \subseteq X$ with no returns at times in
   `intTranslatePos R h` (`exists_weaklyMixing_nonRecurrence_intTranslatePos_of_tailGcd`,
   `exists_weaklyMixing_nonRecurrence_intTranslatePos_of_eq_tailGcd`).
3. **Compact symbolic subshift realization**: via the two-sided itinerary coding
   $\Phi(x)_n = \mathbf{1}_A(T^n x)$ into $\{0, 1\}^{\mathbb{Z}}$ (`ℤ → Bool`) and restriction to
   the topological support $Y = \mathrm{supp}(\Phi_* \mu)$, any invertible probability-preserving
   weakly mixing system admitting a measurable positive-measure set $A$ avoiding returns along $R$
   yields a compact shift-invariant subshift $Y \subseteq \{0, 1\}^{\mathbb{Z}}$ (`SubsystemSpace`)
   and a nonempty clopen subset $U \subseteq Y$ avoiding returns along $R$, such that the restricted
   shift on $Y$ is topologically weakly mixing and carries a full-support weakly mixing invariant
   Borel probability measure (`exists_subsystemSpace_nonRecurrence_of_weaklyMixing`,
   `exists_symbolicSubshift_nonRecurrence_of_weaklyMixing`,
   `exists_symbolicSubshift_nonRecurrence_intTranslatePos_of_tailGcd`).

## Main declarations

- `Papers.arxiv_2610_33710.intTranslatePos`,
  `Papers.arxiv_2610_33710.intTranslatePos_def`,
  `Papers.arxiv_2610_33710.mem_intTranslatePos_iff`,
  `Papers.arxiv_2610_33710.intTranslatePos_zero_of_pos`,
  `Papers.arxiv_2610_33710.intTranslatePos_mono`,
  `Papers.arxiv_2610_33710.intTranslatePos_union`,
  `Papers.arxiv_2610_33710.intTranslatePos_iUnion`.
- `Papers.arxiv_2610_33710.fourier_one_div_ne_one_of_not_dvd`,
  `Papers.arxiv_2610_33710.fourier_one_div_pow_translate_eq`,
  `Papers.arxiv_2610_33710.norm_fourier_one_div_pow_translate_ge`.
- `Papers.arxiv_2610_33710.exists_weaklyMixing_nonRecurrence_intTranslatePos_of_tailGcd`,
  `Papers.arxiv_2610_33710.exists_weaklyMixing_nonRecurrence_intTranslatePos_of_eq_tailGcd`.
- `Papers.arxiv_2610_33710.exists_subsystemSpace_nonRecurrence_of_weaklyMixing`,
  `Papers.arxiv_2610_33710.exists_symbolicSubshift_nonRecurrence_of_weaklyMixing`,
  `Papers.arxiv_2610_33710.exists_symbolicSubshift_nonRecurrence_intTranslatePos_of_tailGcd`.

## Source correspondence

- `main2.tex`:
  - Proof of `\label{cor:translates}` and `\label{rem:general-translates}` (lines 1548–1702):
    `intTranslatePos`, `intTranslatePos_def`, `mem_intTranslatePos_iff`,
    `intTranslatePos_zero_of_pos`, `intTranslatePos_mono`, `intTranslatePos_union`,
    `intTranslatePos_iUnion`, `fourier_one_div_ne_one_of_not_dvd`,
    `fourier_one_div_pow_translate_eq`, `norm_fourier_one_div_pow_translate_ge`,
    `exists_weaklyMixing_nonRecurrence_intTranslatePos_of_tailGcd`,
    `exists_weaklyMixing_nonRecurrence_intTranslatePos_of_eq_tailGcd`.
  - Subsection 4.4, proof of `\label{prop:symbolic}` and concluding
    application paragraph (lines 1704–1771):
    `exists_subsystemSpace_nonRecurrence_of_weaklyMixing`,
    `exists_symbolicSubshift_nonRecurrence_of_weaklyMixing`,
    `exists_symbolicSubshift_nonRecurrence_intTranslatePos_of_tailGcd`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2610_33710

/-! ### 1. Positive integer translates and circle-rotation separation -/

section PositiveTranslates

/-- For a subset $R \subseteq \mathbb{N}$ and an integer shift $h \in \mathbb{Z}$, the set
$(R + h) \cap \mathbb{N}_{> 0}$ of strictly positive integer translates
$\{r \in \mathbb{N} : 0 < r \text{ and } \exists s \in R,\, (s : \mathbb{Z}) + h =
  (r : \mathbb{Z})\}$. -/
@[expose] def intTranslatePos (R : Set ℕ) (h : ℤ) : Set ℕ :=
  {r : ℕ | 0 < r ∧ ∃ s ∈ R, (s : ℤ) + h = (r : ℤ)}

/-- Definitional expansion of `intTranslatePos`. -/
theorem intTranslatePos_def (R : Set ℕ) (h : ℤ) :
    intTranslatePos R h = {r : ℕ | 0 < r ∧ ∃ s ∈ R, (s : ℤ) + h = (r : ℤ)} :=
  rfl

/-- Membership characterization for `intTranslatePos`. -/
@[simp, grind =]
theorem mem_intTranslatePos_iff {R : Set ℕ} {h : ℤ} {r : ℕ} :
    r ∈ intTranslatePos R h ↔ 0 < r ∧ ∃ s ∈ R, (s : ℤ) + h = (r : ℤ) :=
  Iff.rfl

/-- For any subset $R \subseteq \mathbb{N}_{> 0}$ of strictly positive integers, translating by $0$
leaves $R$ unchanged. -/
theorem intTranslatePos_zero_of_pos {R : Set ℕ} (hR : ∀ r ∈ R, 0 < r) :
    intTranslatePos R 0 = R := by
  ext r
  simp only [mem_intTranslatePos_iff, add_zero, Nat.cast_inj, exists_eq_right]
  exact ⟨fun h ↦ h.2, fun hr ↦ ⟨hR r hr, hr⟩⟩

/-- Monotonicity of `intTranslatePos` in the underlying set $R$. -/
theorem intTranslatePos_mono {R₁ R₂ : Set ℕ} (hsub : R₁ ⊆ R₂) (h : ℤ) :
    intTranslatePos R₁ h ⊆ intTranslatePos R₂ h :=
  fun _ ⟨hr, s, hs, hsr⟩ ↦ ⟨hr, s, hsub hs, hsr⟩

/-- `intTranslatePos` distributes over binary unions. -/
theorem intTranslatePos_union (R₁ R₂ : Set ℕ) (h : ℤ) :
    intTranslatePos (R₁ ∪ R₂) h = intTranslatePos R₁ h ∪ intTranslatePos R₂ h := by
  ext r
  simp only [mem_intTranslatePos_iff, mem_union]
  constructor
  · rintro ⟨hr, s, hs₁ | hs₂, hsr⟩
    · exact Or.inl ⟨hr, s, hs₁, hsr⟩
    · exact Or.inr ⟨hr, s, hs₂, hsr⟩
  · rintro (⟨hr, s, hs₁, hsr⟩ | ⟨hr, s, hs₂, hsr⟩)
    · exact ⟨hr, s, Or.inl hs₁, hsr⟩
    · exact ⟨hr, s, Or.inr hs₂, hsr⟩

/-- `intTranslatePos` distributes over arbitrary indexed unions. -/
theorem intTranslatePos_iUnion {ι : Type*} (R : ι → Set ℕ) (h : ℤ) :
    intTranslatePos (⋃ i, R i) h = ⋃ i, intTranslatePos (R i) h := by
  ext r
  simp only [mem_intTranslatePos_iff, mem_iUnion]
  exact ⟨fun ⟨hr, s, ⟨i, hs⟩, hsr⟩ ↦ ⟨i, hr, s, hs, hsr⟩,
    fun ⟨i, hr, s, hs, hsr⟩ ↦ ⟨hr, s, ⟨i, hs⟩, hsr⟩⟩

private lemma fourier_natCast_eq_pow_local (n : ℕ) (t : UnitAddCircle) :
    (fourier (n : ℤ) t : ℂ) = (fourier 1 t : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- For a positive integer $c$ and an integer $k$ not divisible by $c$, the circle character value
$\mathrm{e}(k / c)$ on `UnitAddCircle` is different from $1$. -/
theorem fourier_one_div_ne_one_of_not_dvd {c : ℕ} (hc : 0 < c) {k : ℤ}
    (hk : ¬ ((c : ℤ) ∣ k)) :
    (fourier k ((1 / (c : ℝ) : ℝ) : UnitAddCircle) : ℂ) ≠ 1 := by
  intro heq
  have hc_real : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hzsmul :
      k • ((1 / (c : ℝ) : ℝ) : UnitAddCircle) = (((k : ℝ) / (c : ℝ) : ℝ) : UnitAddCircle) := by
    change ((k • (1 / (c : ℝ)) : ℝ) : UnitAddCircle) = _
    congr 1
    rw [zsmul_eq_mul, mul_one_div]
  have htoCircle :
      AddCircle.toCircle ((((k : ℝ) / (c : ℝ) : ℝ) : UnitAddCircle)) =
        AddCircle.toCircle ((0 : ℝ) : UnitAddCircle) := by
    rw [← hzsmul]
    exact Subtype.ext (by simpa [fourier_apply] using heq)
  have hzero := AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) htoCircle
  obtain ⟨z, hz⟩ := QuotientAddGroup.eq.mp hzero
  simp only [zsmul_eq_mul, mul_one, add_zero] at hz
  have hk_real : (k : ℝ) = ((c : ℤ) * (-z) : ℤ) := by
    push_cast
    have h1 : (k : ℝ) / (c : ℝ) = -(z : ℝ) := by linarith
    calc
      (k : ℝ) = ((k : ℝ) / (c : ℝ)) * (c : ℝ) := (div_mul_cancel₀ (k : ℝ) hc_real).symm
      _ = -(z : ℝ) * (c : ℝ) := by rw [h1]
      _ = (c : ℝ) * -(z : ℝ) := mul_comm _ _
  have hk_int : k = (c : ℤ) * (-z) := by exact_mod_cast hk_real
  exact hk ⟨-z, hk_int⟩

/-- Whenever $c > 0$ divides $r \in \mathbb{N}$ and $(r : \mathbb{Z}) + h = (n : \mathbb{Z})$, the
$n$-th power of $\zeta = \mathrm{e}(1 / c)$ equals $\mathrm{e}(h / c)$. -/
theorem fourier_one_div_pow_translate_eq {c : ℕ} (hc : 0 < c) {r n : ℕ} {h : ℤ}
    (hdvd : c ∣ r) (hn : (r : ℤ) + h = (n : ℤ)) :
    (fourier 1 ((1 / (c : ℝ) : ℝ) : UnitAddCircle) : ℂ) ^ n =
      fourier h ((1 / (c : ℝ) : ℝ) : UnitAddCircle) := by
  let t : UnitAddCircle := ((1 / (c : ℝ) : ℝ) : UnitAddCircle)
  rw [← fourier_natCast_eq_pow_local n t, ← hn, fourier_add]
  obtain ⟨q, rfl⟩ := hdvd
  have hc_real : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hr_zero : ((c * q : ℕ) : ℤ) • t = 0 := by
    change ((((c * q : ℕ) : ℤ) • (1 / (c : ℝ)) : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)
    rw [QuotientAddGroup.eq]
    refine ⟨-(q : ℤ), ?_⟩
    simp only [zsmul_eq_mul, mul_one, add_zero]
    push_cast
    field_simp [hc_real]
  have hfr_one : (fourier ((c * q : ℕ) : ℤ) t : ℂ) = 1 := by
    rw [fourier_apply, hr_zero, AddCircle.toCircle_zero, Circle.coe_one]
  rw [hfr_one, one_mul]

/-- **Circle-rotation separation for non-multiple translates**: if $0 < |h| < c$ and every element
of $C \subseteq \mathbb{N}$ is divisible by $c$, then $\zeta = \mathrm{e}(1 / c)$ has modulus $1$
and satisfies $|\zeta^n - 1| \ge \min\{|\mathrm{e}(h / c) - 1|, |\mathrm{e}(1 / c) - 1|\} > 0$ for
every $n \in ((C + h) \cap \mathbb{N}_{> 0}) \cup \{1\}$. -/
theorem norm_fourier_one_div_pow_translate_ge {c : ℕ} {h : ℤ} (hh : h ≠ 0)
    (hhc : h.natAbs < c) {C : Set ℕ} (hdvd : ∀ r ∈ C, c ∣ r) :
    let ζ : ℂ := fourier 1 ((1 / (c : ℝ) : ℝ) : UnitAddCircle)
    let δ : ℝ := min ‖(fourier h ((1 / (c : ℝ) : ℝ) : UnitAddCircle) : ℂ) - 1‖ ‖ζ - 1‖
    ‖ζ‖ = 1 ∧ 0 < δ ∧ ∀ n ∈ intTranslatePos C h ∪ {1}, δ ≤ ‖ζ ^ n - 1‖ := by
  intro ζ δ
  have hh_pos : 0 < h.natAbs := Int.natAbs_pos.mpr hh
  have hc_ge_two : 2 ≤ c := by omega
  have hc_pos : 0 < c := by omega
  have h_not_dvd_h : ¬ ((c : ℤ) ∣ h) := by
    intro hd
    have hd_nat : c ∣ h.natAbs := Int.natCast_dvd.mp hd
    have hle : c ≤ h.natAbs := Nat.le_of_dvd hh_pos hd_nat
    omega
  have h_not_dvd_one : ¬ ((c : ℤ) ∣ 1) := by
    intro hd
    have hd_nat : c ∣ (1 : ℤ).natAbs := Int.natCast_dvd.mp hd
    have hle : c ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hd_nat
    omega
  have hfh_ne : (fourier h ((1 / (c : ℝ) : ℝ) : UnitAddCircle) : ℂ) ≠ 1 :=
    fourier_one_div_ne_one_of_not_dvd hc_pos h_not_dvd_h
  have hζ_ne : ζ ≠ 1 :=
    fourier_one_div_ne_one_of_not_dvd hc_pos h_not_dvd_one
  have hδ_pos : 0 < δ :=
    lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hfh_ne)) (norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne))
  refine ⟨Circle.norm_coe _, hδ_pos, fun n hn ↦ ?_⟩
  rcases hn with ⟨_, r, hrC, hrn⟩ | hn1
  · rw [fourier_one_div_pow_translate_eq hc_pos (hdvd r hrC) hrn]
    exact min_le_left _ _
  · rw [mem_singleton_iff.mp hn1, pow_one]
    exact min_le_right _ _

end PositiveTranslates

/-! ### 2. Weak mixing and non-recurrence along positive integer translates -/

section GeneralTranslates

private lemma norm_zpow_sub_one_eq_natAbs {w : ℂ} (hw : ‖w‖ = 1) (h : ℤ) :
    ‖w ^ h - 1‖ = ‖w ^ h.natAbs - 1‖ := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  rcases le_or_gt 0 h with hh0 | hh0
  · have heq : h = (h.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonneg hh0).symm
    conv_lhs => rw [heq, zpow_natCast]
  · have heq : h = -(h.natAbs : ℤ) := by omega
    conv_lhs => rw [heq, zpow_neg, zpow_natCast]
    have hpow_norm : ‖w ^ h.natAbs‖ = 1 := by rw [norm_pow, hw, one_pow]
    calc
      ‖(w ^ h.natAbs)⁻¹ - 1‖ = ‖(w ^ h.natAbs)⁻¹ - 1‖ * ‖w ^ h.natAbs‖ := by
        rw [hpow_norm, mul_one]
      _ = ‖((w ^ h.natAbs)⁻¹ - 1) * w ^ h.natAbs‖ := (norm_mul _ _).symm
      _ = ‖1 - w ^ h.natAbs‖ := by
        rw [sub_mul, inv_mul_cancel₀ (pow_ne_zero _ hw0), one_mul]
      _ = ‖w ^ h.natAbs - 1‖ := norm_sub_rev _ _

private lemma intTranslatePos_infinite_and_unifApprox {C : Set ℕ} {L : ℕ} {h : ℤ}
    (hC_inf : C.Infinite) (hL_ge : h.natAbs + 1 ≤ L) (hC_ge : ∀ r ∈ C, L ≤ r)
    {lam : ℕ → ℂ} (hlam_norm : ∀ k, ‖lam k‖ = 1)
    (hlam_bdd : ∀ k, BddAbove ((fun r : ℕ ↦ ‖lam k ^ r - 1‖) '' (C ∪ {1})))
    (hlam_one : Tendsto lam atTop (𝓝 1))
    (hlam_sup : Tendsto (fun k : ℕ ↦ sSup ((fun r : ℕ ↦ ‖lam k ^ r - 1‖) '' (C ∪ {1})))
      atTop (𝓝 0)) :
    let Q : Set ℕ := intTranslatePos C h ∪ {1}
    Q.Infinite ∧ (∀ n ∈ Q, 0 < n) ∧ 1 ∈ Q ∧
      Tendsto (fun k : ℕ ↦ sSup ((fun n : ℕ ↦ ‖lam k ^ n - 1‖) '' Q)) atTop (𝓝 0) := by
  intro Q
  have hh_neg : -(h.natAbs : ℤ) ≤ h := by omega
  have hr_pos_int : ∀ r ∈ C, 1 ≤ (r : ℤ) + h := fun r hr ↦ by
    have hrL : h.natAbs + 1 ≤ r := hL_ge.trans (hC_ge r hr)
    omega
  let shiftNat : ℕ → ℕ := fun r ↦ ((r : ℤ) + h).toNat
  have hshift_inj : Set.InjOn shiftNat C := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := hr_pos_int r₁ hr₁
    have h2 := hr_pos_int r₂ hr₂
    have hcast : ((shiftNat r₁ : ℕ) : ℤ) = ((shiftNat r₂ : ℕ) : ℤ) := congrArg Nat.cast heq
    dsimp [shiftNat] at hcast
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hcast
    omega
  have himg_sub : shiftNat '' C ⊆ Q := by
    rintro _ ⟨r, hrC, rfl⟩
    refine Or.inl ⟨?_, r, hrC, ?_⟩
    · have h1 := hr_pos_int r hrC
      dsimp [shiftNat]; omega
    · have h1 := hr_pos_int r hrC
      dsimp [shiftNat]
      exact (Int.toNat_of_nonneg (by omega)).symm
  have hQ_inf : Q.Infinite := (hC_inf.image hshift_inj).mono himg_sub
  have hQ_pos : ∀ n ∈ Q, 0 < n := by
    rintro n (hn | hn1)
    · exact hn.1
    · rw [mem_singleton_iff.mp hn1]; exact Nat.zero_lt_one
  have h1_mem : 1 ∈ Q := Or.inr (mem_singleton 1)
  have hQbdd : ∀ k : ℕ, BddAbove ((fun n : ℕ ↦ ‖lam k ^ n - 1‖) '' Q) := fun k ↦ by
    refine ⟨2, ?_⟩
    rintro _ ⟨n, -, rfl⟩
    calc
      ‖lam k ^ n - 1‖ ≤ ‖lam k ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖lam k‖ ^ n + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hlam_norm k, one_pow]; norm_num
  have h1_C : (1 : ℕ) ∈ C ∪ {1} := Or.inr (mem_singleton 1)
  have hsup_le : ∀ k : ℕ,
      sSup ((fun n : ℕ ↦ ‖lam k ^ n - 1‖) '' Q) ≤
        sSup ((fun r : ℕ ↦ ‖lam k ^ r - 1‖) '' (C ∪ {1})) + ‖lam k ^ h.natAbs - 1‖ := by
    intro k
    refine csSup_le ⟨_, ⟨1, h1_mem, rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    rw [← norm_zpow_sub_one_eq_natAbs (hlam_norm k) h]
    rcases hn with ⟨_, r, hrC, hrn⟩ | hn1
    · have hw0 : lam k ≠ 0 := fun h0 ↦ by simpa [h0] using hlam_norm k
      have hpow_split : lam k ^ n - 1 = (lam k ^ r - 1) * lam k ^ h + (lam k ^ h - 1) := by
        have hzn : lam k ^ n = lam k ^ r * lam k ^ h := by
          rw [← zpow_natCast (lam k) n, ← hrn, zpow_add₀ hw0, zpow_natCast]
        rw [hzn]; ring
      have hzh_norm : ‖lam k ^ h‖ = 1 := by rw [norm_zpow, hlam_norm k, one_zpow]
      have htri : ‖lam k ^ n - 1‖ ≤ ‖lam k ^ r - 1‖ + ‖lam k ^ h - 1‖ := by
        rw [hpow_split]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, hzh_norm, mul_one]
      exact htri.trans (add_le_add (le_csSup (hlam_bdd k) ⟨r, Or.inl hrC, rfl⟩) le_rfl)
    · rw [mem_singleton_iff.mp hn1]
      exact (le_csSup (hlam_bdd k) ⟨1, h1_C, rfl⟩).trans
        (le_add_of_nonneg_right (norm_nonneg _))
  have hh_lim : Tendsto (fun k : ℕ ↦ ‖lam k ^ h.natAbs - 1‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun z : ℂ ↦ ‖z ^ h.natAbs - 1‖) :=
      (((continuous_pow h.natAbs).sub continuous_const).norm)
    simpa [Function.comp_def] using (hcont.tendsto 1).comp hlam_one
  have hrhs_lim : Tendsto
      (fun k : ℕ ↦ sSup ((fun r : ℕ ↦ ‖lam k ^ r - 1‖) '' (C ∪ {1})) + ‖lam k ^ h.natAbs - 1‖)
      atTop (𝓝 0) := by
    simpa using hlam_sup.add hh_lim
  have hQ_lim : Tendsto (fun k : ℕ ↦ sSup ((fun n : ℕ ↦ ‖lam k ^ n - 1‖) '' Q)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
      (fun k ↦ (norm_nonneg _).trans (le_csSup (hQbdd k) ⟨1, h1_mem, rfl⟩)) hsup_le
  exact ⟨hQ_inf, hQ_pos, h1_mem, hQ_lim⟩

private lemma finite_intTranslatePos {S : Set ℕ} (hS : S.Finite) (h : ℤ) :
    (intTranslatePos S h).Finite := by
  refine (hS.image (fun m : ℕ ↦ ((m : ℤ) + h).toNat)).subset ?_
  rintro r ⟨hr_pos, m, hmS, hmr⟩
  refine ⟨m, hmS, ?_⟩
  have hnn : 0 ≤ (m : ℤ) + h := by omega
  have hcast : (((m : ℤ) + h).toNat : ℤ) = (r : ℤ) := by
    rw [Int.toNat_of_nonneg hnn, hmr]
  exact Nat.cast_injective hcast

private lemma nullSingletonClass_haarUnitAddCircle :
    NullSingletonClass (AddCircle.haarAddCircle (T := 1)) where
  measure_singleton x := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
    rw [← hvol, ← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp

/-- **Weak mixing and non-recurrence along positive integer translates**: suppose
$R \subseteq F \cup \bigcup_{i = 1}^s E_i \subseteq \mathbb{N}$ where $F$ is finite and each $E_i$
is infinite and satisfies `HasTailGcdAtTop (E i)`. Then for every nonzero integer $h \in \mathbb{Z}
\setminus \{0\}$, there exist a standard Borel atomless probability space $(X, \mu)$, an invertible
measure-preserving weakly mixing transformation $T : X \simeq_{\mathrm{m}} X$, and a measurable set
$A \subseteq X$ of positive measure such that $A \cap T^{-r} A = \varnothing$ for every
$r \in (R + h) \cap \mathbb{N}_{> 0}$. -/
theorem exists_weaklyMixing_nonRecurrence_intTranslatePos_of_tailGcd
    {R : Set ℕ} {s : ℕ} {F : Set ℕ} (hF_fin : F.Finite)
    {E : Fin s → Set ℕ} (hE_inf : ∀ i, (E i).Infinite)
    (hE_gcd : ∀ i, HasTailGcdAtTop (E i))
    (hR_sub : R ⊆ F ∪ ⋃ i : Fin s, E i)
    {h : ℤ} (hh : h ≠ 0) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (T : X ≃ᵐ X) (A : Set X),
      MeasurePreserving T μ μ ∧
      MeasurePreserving T.symm μ μ ∧
      IsWeaklyMixing T μ ∧
      MeasurableSet A ∧
      0 < μ A ∧
      ∀ r ∈ intTranslatePos R h, A ∩ (⇑T)^[r] ⁻¹' A = ∅ := by
  classical
  have hh_pos : 0 < h.natAbs := Int.natAbs_pos.mpr hh
  have hex_L : ∀ i : Fin s,
      ∃ L : ℕ, h.natAbs + 1 ≤ L ∧ h.natAbs + 1 ≤ natSetGcd {r ∈ E i | L ≤ r} := fun i ↦ by
    obtain ⟨N₀, hN₀⟩ := hasTailGcdAtTop_iff.mp (hE_gcd i) (h.natAbs + 1)
    exact ⟨max N₀ (h.natAbs + 1), le_max_right _ _, hN₀ _ (le_max_left _ _)⟩
  let L : Fin s → ℕ := fun i ↦ Classical.choose (hex_L i)
  have hL_spec : ∀ i : Fin s,
      h.natAbs + 1 ≤ L i ∧ h.natAbs + 1 ≤ natSetGcd {r ∈ E i | L i ≤ r} :=
    fun i ↦ Classical.choose_spec (hex_L i)
  let E' : Fin s → Set ℕ := fun i ↦ {r ∈ E i | L i ≤ r}
  let c : Fin s → ℕ := fun i ↦ natSetGcd (E' i)
  have hE'_inf : ∀ i : Fin s, (E' i).Infinite := fun i ↦ by
    have heq : E' i = E i \ {r : ℕ | r < L i} := by
      ext r
      dsimp only [E']
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      exact ⟨fun ⟨hr, hge⟩ ↦ ⟨hr, not_lt.mpr hge⟩, fun ⟨hr, hlt⟩ ↦ ⟨hr, not_lt.mp hlt⟩⟩
    rw [heq]
    exact (hE_inf i).sdiff (Set.finite_lt_nat (L i))
  have hE'_pos : ∀ i : Fin s, ∀ r ∈ E' i, 0 < r := fun i r hr ↦ by
    have h1 := (hL_spec i).1
    have h2 : L i ≤ r := hr.2
    omega
  have hE'_dvd : ∀ i : Fin s, ∀ r ∈ E' i, c i ∣ r := fun i ↦ by
    obtain ⟨r₀, hr₀⟩ := (hE'_inf i).nonempty
    exact natSetGcd_dvd ⟨r₀, hr₀, hE'_pos i r₀ hr₀⟩
  have hE'_gcd : ∀ i : Fin s, HasTailGcdAtTop (E' i) :=
    fun i ↦ (hE_gcd i).inter_Ici (L i)
  have hpart_ex : ∀ i : Fin s,
      ∃ (C : Fin 2 → Set ℕ) (lam : Fin 2 → ℕ → ℂ),
        C 0 ∪ C 1 = E' i ∧
        (∀ ε : Fin 2, (C ε).Infinite) ∧
        (∀ (ε : Fin 2) (k : ℕ), ‖lam ε k‖ = 1) ∧
        (∀ (ε : Fin 2) (k : ℕ), lam ε k ≠ 1) ∧
        (∀ (ε : Fin 2) (k : ℕ), BddAbove ((fun r : ℕ ↦ ‖lam ε k ^ r - 1‖) '' (C ε ∪ {1}))) ∧
        (∀ ε : Fin 2, Tendsto (lam ε) atTop (𝓝 1)) ∧
        (∀ ε : Fin 2,
          Tendsto (fun k : ℕ ↦ sSup ((fun r : ℕ ↦ ‖lam ε k ^ r - 1‖) '' (C ε ∪ {1})))
            atTop (𝓝 0)) := fun i ↦ by
    obtain ⟨C, _, lam, -, hCu, hCi, -, -, -, -, -, -, hln, hlne, hlb, hl1, hlsup⟩ :=
      exists_partition_and_spectral_measures (hE'_pos i) (hE'_inf i) (hE'_gcd i) zero_lt_one
    exact ⟨C, lam, hCu, hCi, hln, hlne, hlb, hl1, hlsup⟩
  let C : Fin s → Fin 2 → Set ℕ := fun i ↦ Classical.choose (hpart_ex i)
  let lam : Fin s → Fin 2 → ℕ → ℂ := fun i ↦ Classical.choose (Classical.choose_spec (hpart_ex i))
  have hC_spec : ∀ i : Fin s,
      C i 0 ∪ C i 1 = E' i ∧
      (∀ ε : Fin 2, (C i ε).Infinite) ∧
      (∀ (ε : Fin 2) (k : ℕ), ‖lam i ε k‖ = 1) ∧
      (∀ (ε : Fin 2) (k : ℕ), lam i ε k ≠ 1) ∧
      (∀ (ε : Fin 2) (k : ℕ), BddAbove ((fun r : ℕ ↦ ‖lam i ε k ^ r - 1‖) '' (C i ε ∪ {1}))) ∧
      (∀ ε : Fin 2, Tendsto (lam i ε) atTop (𝓝 1)) ∧
      (∀ ε : Fin 2,
        Tendsto (fun k : ℕ ↦ sSup ((fun r : ℕ ↦ ‖lam i ε k ^ r - 1‖) '' (C i ε ∪ {1})))
          atTop (𝓝 0)) :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (hpart_ex i))
  let Q : Fin s × Fin 2 → Set ℕ := fun p ↦ intTranslatePos (C p.1 p.2) h ∪ {1}
  have hC_sub_E' : ∀ (i : Fin s) (ε : Fin 2), C i ε ⊆ E' i := fun i ε ↦ by
    rw [← (hC_spec i).1]
    fin_cases ε
    · exact subset_union_left
    · exact subset_union_right
  have hgriv : ∀ p : Fin s × Fin 2,
      ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
        (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
        (T : X ≃ᵐ X) (A : Set X),
        MeasurePreserving T μ μ ∧
        MeasurePreserving T.symm μ μ ∧
        IsWeaklyMixing T μ ∧
        MeasurableSet A ∧
        0 < μ A ∧
        ∀ r ∈ Q p, A ∩ (⇑T)^[r] ⁻¹' A = ∅ := fun ⟨i, ε⟩ ↦ by
    have hQ_props := intTranslatePos_infinite_and_unifApprox
      ((hC_spec i).2.1 ε) (hL_spec i).1 (fun r hr ↦ (hC_sub_E' i ε hr).2)
      ((hC_spec i).2.2.1 ε) ((hC_spec i).2.2.2.2.1 ε) ((hC_spec i).2.2.2.2.2.1 ε)
      ((hC_spec i).2.2.2.2.2.2 ε)
    have hc_gt : h.natAbs < c i := by
      have hge : h.natAbs + 1 ≤ c i := (hL_spec i).2
      omega
    have hrot := norm_fourier_one_div_pow_translate_ge hh hc_gt
      (fun r hr ↦ hE'_dvd i r (hC_sub_E' i ε hr))
    exact exists_weaklyMixing_nonRecurrence_of_uniform_approx'
      hQ_props.1 hQ_props.2.1 hQ_props.2.2.1 hrot.1 hrot.2.1 hrot.2.2
      ((hC_spec i).2.2.1 ε) ((hC_spec i).2.2.2.1 ε) hQ_props.2.2.2
  let F_rem : Set ℕ := F ∪ ⋃ i : Fin s, (E i \ E' i)
  have hF_rem_fin : F_rem.Finite := by
    refine hF_fin.union (Set.finite_iUnion fun i ↦ ?_)
    refine (Set.finite_lt_nat (L i)).subset fun r ⟨hrE, hrnot⟩ ↦ ?_
    rw [Set.mem_ofPred_eq]
    by_contra! hge
    exact hrnot ⟨hrE, hge⟩
  let H : Set ℕ := intTranslatePos F_rem h
  obtain ⟨B, hB_meas, hB_pos, hB_disj⟩ :=
    exists_complexGaussianShift_nonRecurrence_of_finite (finite_intTranslatePos hF_rem_fin h)
      (fun _ hr ↦ hr.1)
  let σ₀ : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
  have _ : NullSingletonClass σ₀ := nullSingletonClass_haarUnitAddCircle
  let μ₀ : Measure (ℤ → ℂ) := complexGaussianShiftMeasure σ₀
  have hwm₀ : IsWeaklyMixing complexShift μ₀ := isWeaklyMixing_complexShift σ₀
  let e : Fin (s * 2 + 1) ≃ Option (Fin s × Fin 2) :=
    (finSuccEquiv (s * 2)).trans (Equiv.optionCongr finProdFinEquiv.symm)
  let X_opt : Option (Fin s × Fin 2) → Type
    | none => ℤ → ℂ
    | some p => Classical.choose (hgriv p)
  let mX_opt : ∀ o, MeasurableSpace (X_opt o)
    | none => inferInstance
    | some p => Classical.choose (Classical.choose_spec (hgriv p))
  have sbX_opt : ∀ o, @StandardBorelSpace (X_opt o) (mX_opt o)
    | none => inferInstance
    | some p => Classical.choose (Classical.choose_spec (Classical.choose_spec (hgriv p)))
  let μ_opt : ∀ o, @Measure (X_opt o) (mX_opt o)
    | none => μ₀
    | some p => Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hgriv p))))
  have prob_opt : ∀ o, @IsProbabilityMeasure (X_opt o) (mX_opt o) (μ_opt o)
    | none => inferInstance
    | some p => Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hgriv p)))))
  have null_opt : ∀ o, @NullSingletonClass (X_opt o) (mX_opt o) (μ_opt o)
    | none => inferInstance
    | some p => Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hgriv p))))))
  let T_opt : ∀ o, @MeasurableEquiv (X_opt o) (X_opt o) (mX_opt o) (mX_opt o)
    | none => complexShift
    | some p => Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hgriv p)))))))
  let A_opt : ∀ o, Set (X_opt o)
    | none => B
    | some p => Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (hgriv p))))))))
  let Q_opt : Option (Fin s × Fin 2) → Set ℕ
    | none => H
    | some p => Q p
  have h_opt_props : ∀ o : Option (Fin s × Fin 2),
      @IsWeaklyMixing (X_opt o) (mX_opt o) (⇑(T_opt o)) (μ_opt o) ∧
      @MeasurableSet (X_opt o) (mX_opt o) (A_opt o) ∧
      0 < μ_opt o (A_opt o) ∧
      ∀ r ∈ Q_opt o, A_opt o ∩ (⇑(T_opt o))^[r] ⁻¹' A_opt o = ∅ := by
    rintro (_ | p)
    · exact ⟨hwm₀, hB_meas, hB_pos, hB_disj⟩
    · have hp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (hgriv p))))))))
      exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  let X_fam : Fin (s * 2 + 1) → Type := fun j ↦ X_opt (e j)
  let _ : ∀ j, MeasurableSpace (X_fam j) := fun j ↦ mX_opt (e j)
  have _ : ∀ j, StandardBorelSpace (X_fam j) := fun j ↦ sbX_opt (e j)
  let μ_fam : ∀ j, Measure (X_fam j) := fun j ↦ μ_opt (e j)
  have _ : ∀ j, IsProbabilityMeasure (μ_fam j) := fun j ↦ prob_opt (e j)
  have hnull_fam : ∀ j, NullSingletonClass (μ_fam j) := fun j ↦ null_opt (e j)
  let T_fam : ∀ j, X_fam j ≃ᵐ X_fam j := fun j ↦ T_opt (e j)
  let A_fam : ∀ j, Set (X_fam j) := fun j ↦ A_opt (e j)
  let Q_fam : Fin (s * 2 + 1) → Set ℕ := fun j ↦ Q_opt (e j)
  obtain ⟨hprob_pi, hmp_pi, hwm_pi, hnull_imp, hA_meas_pi, hA_pos_pi, hA_disj_pi⟩ :=
    product_weaklyMixing_nonRecurrence μ_fam T_fam
      (fun j ↦ (h_opt_props (e j)).1)
      (Q := Q_fam) (A := A_fam)
      (fun j ↦ (h_opt_props (e j)).2.1)
      (fun j ↦ (h_opt_props (e j)).2.2.1)
      (fun j ↦ (h_opt_props (e j)).2.2.2)
  have hnull_pi : NullSingletonClass (Measure.pi μ_fam) :=
    hnull_imp (Nat.succ_pos _) hnull_fam
  have hcov : intTranslatePos R h ⊆ ⋃ j : Fin (s * 2 + 1), Q_fam j := by
    intro r ⟨hr_pos, m, hmR, hmr⟩
    rcases hR_sub hmR with hmF | hmE
    · refine mem_iUnion.mpr ⟨e.symm none, ?_⟩
      dsimp only [Q_fam]
      rw [e.apply_symm_apply]
      exact ⟨hr_pos, m, Or.inl hmF, hmr⟩
    · obtain ⟨i, hmi⟩ := mem_iUnion.mp hmE
      by_cases hmE' : m ∈ E' i
      · rw [← (hC_spec i).1] at hmE'
        rcases hmE' with hm0 | hm1
        · refine mem_iUnion.mpr ⟨e.symm (some (i, 0)), ?_⟩
          dsimp only [Q_fam]
          rw [e.apply_symm_apply]
          exact Or.inl ⟨hr_pos, m, hm0, hmr⟩
        · refine mem_iUnion.mpr ⟨e.symm (some (i, 1)), ?_⟩
          dsimp only [Q_fam]
          rw [e.apply_symm_apply]
          exact Or.inl ⟨hr_pos, m, hm1, hmr⟩
      · refine mem_iUnion.mpr ⟨e.symm none, ?_⟩
        dsimp only [Q_fam]
        rw [e.apply_symm_apply]
        exact ⟨hr_pos, m, Or.inr (mem_iUnion.mpr ⟨i, hmi, hmE'⟩), hmr⟩
  exact ⟨∀ j, X_fam j, inferInstance, inferInstance, Measure.pi μ_fam, hprob_pi, hnull_pi,
    finProdShift T_fam, Set.univ.pi A_fam, hmp_pi, hmp_pi.symm (finProdShift T_fam), hwm_pi,
    hA_meas_pi, hA_pos_pi, fun r hr ↦ hA_disj_pi r (hcov hr)⟩

/-- Equality specialization of `exists_weaklyMixing_nonRecurrence_intTranslatePos_of_tailGcd` when
$R = F \cup \bigcup_{i = 1}^s E_i$. -/
theorem exists_weaklyMixing_nonRecurrence_intTranslatePos_of_eq_tailGcd
    {R : Set ℕ} {s : ℕ} {F : Set ℕ} (hF_fin : F.Finite)
    {E : Fin s → Set ℕ} (hE_inf : ∀ i, (E i).Infinite)
    (hE_gcd : ∀ i, HasTailGcdAtTop (E i))
    (hR_eq : R = F ∪ ⋃ i : Fin s, E i)
    {h : ℤ} (hh : h ≠ 0) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (T : X ≃ᵐ X) (A : Set X),
      MeasurePreserving T μ μ ∧
      MeasurePreserving T.symm μ μ ∧
      IsWeaklyMixing T μ ∧
      MeasurableSet A ∧
      0 < μ A ∧
      ∀ r ∈ intTranslatePos R h, A ∩ (⇑T)^[r] ⁻¹' A = ∅ :=
  exists_weaklyMixing_nonRecurrence_intTranslatePos_of_tailGcd hF_fin hE_inf hE_gcd hR_eq.subset hh

end GeneralTranslates

/-! ### 3. Compact symbolic subshift realization -/

section SymbolicRealization

private def iterZ {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) : ℤ → X → X
  | Int.ofNat n => (⇑T)^[n]
  | Int.negSucc n => (⇑T.symm)^[n + 1]

private lemma iterZ_zero {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (x : X) :
    iterZ T 0 x = x :=
  rfl

private lemma iterZ_natCast {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    iterZ T (n : ℤ) x = (⇑T)^[n] x :=
  rfl

private lemma iterZ_add_one {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) (x : X) :
    iterZ T (n + 1) x = iterZ T n (T x) := by
  cases n with
  | ofNat k =>
    change (⇑T)^[k + 1] x = (⇑T)^[k] (T x)
    exact Function.iterate_succ_apply (⇑T) k x
  | negSucc k =>
    cases k with
    | zero =>
      change x = T.symm (T x)
      exact (T.symm_apply_apply x).symm
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [h1]
      change (⇑T.symm)^[m + 1] x = (⇑T.symm)^[m + 2] (T x)
      calc
        (⇑T.symm)^[m + 1] x = (⇑T.symm)^[m + 1] (T.symm (T x)) := by rw [T.symm_apply_apply]
        _ = (⇑T.symm)^[m + 2] (T x) :=
          (Function.iterate_succ_apply (⇑T.symm) (m + 1) (T x)).symm

private lemma measurable_iterZ {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) :
    Measurable (iterZ T n) := by
  cases n with
  | ofNat k => exact T.measurable.iterate k
  | negSucc k => exact T.symm.measurable.iterate (k + 1)

private lemma image_support_eq_of_homeomorph {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {m : Measure Ω} (f : Ω ≃ₜ Ω) (hmp : MeasurePreserving (⇑f) m m) :
    ⇑f '' m.support = m.support := by
  have hmaps : ∀ (g : Ω ≃ₜ Ω), MeasurePreserving (⇑g) m m → MapsTo (⇑g) m.support m.support := by
    intro g hg y hy
    rw [Measure.support_eq_forall_isOpen] at hy ⊢
    intro W hgyW hW_open
    have hpre_open : IsOpen (⇑g ⁻¹' W) := hW_open.preimage g.continuous
    have hpos : 0 < m (⇑g ⁻¹' W) := hy (⇑g ⁻¹' W) hgyW hpre_open
    rwa [hg.measure_preimage hW_open.measurableSet.nullMeasurableSet] at hpos
  have hsymm_mp : MeasurePreserving (⇑f.symm) m m := hmp.symm f.toMeasurableEquiv
  ext z
  refine ⟨?_, fun hz ↦ ⟨f.symm z, hmaps f.symm hsymm_mp hz, f.apply_symm_apply z⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact hmaps f hmp hy

private lemma isTopologicallyWeaklyMixing_of_isWeaklyMixing_openPos
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : Y → Y} (hf : Continuous f) {μ : Measure Y} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (hwm : IsWeaklyMixing f μ) :
    Dynamics.IsTopologicallyWeaklyMixing f := by
  let F : Y × Y → Y × Y := Prod.map f f
  let ρ : Measure (Y × Y) := μ.prod μ
  have hF_cont : Continuous F := hf.prodMap hf
  have herg : Ergodic F ρ :=
    (hwm.measurePreserving.isWeaklyMixing_iff_ergodic_prod_self).mp hwm
  have hρ_open_pos : ∀ W : Set (Y × Y), IsOpen W → W.Nonempty → ρ W ≠ 0 := by
    rintro W hW ⟨⟨y₁, y₂⟩, hyW⟩
    obtain ⟨W₁, W₂, hW₁, hW₂, hy₁, hy₂, hsub⟩ := isOpen_prod_iff.mp hW y₁ y₂ hyW
    have hprod_ne : ρ (W₁ ×ˢ W₂) ≠ 0 := by
      rw [Measure.prod_prod]
      exact mul_ne_zero (hW₁.measure_ne_zero μ ⟨y₁, hy₁⟩) (hW₂.measure_ne_zero μ ⟨y₂, hy₂⟩)
    exact fun h0 ↦ hprod_ne (measure_mono_null hsub h0)
  intro U V hU hUne hV hVne
  let S_orb : Set (Y × Y) := ⋃ n : ℕ, F^[n] ⁻¹' V
  have hS_open : IsOpen S_orb := isOpen_iUnion fun n ↦ hV.preimage (hF_cont.iterate n)
  have hpre_sub : F ⁻¹' S_orb ⊆ S_orb := by
    intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr
      ⟨n + 1, by simpa only [mem_preimage, Function.iterate_succ_apply] using hn⟩
  have hae := herg.ae_empty_or_univ_of_preimage_ae_le hS_open.measurableSet.nullMeasurableSet
    (Eventually.of_forall fun p hp ↦ hpre_sub hp)
  have hV_ne0 : ρ V ≠ 0 := hρ_open_pos V hV hVne
  have hS_univ : S_orb =ᵐ[ρ] (Set.univ : Set (Y × Y)) := by
    rcases hae with h0 | h1
    · exfalso
      exact hV_ne0 (measure_mono_null (subset_iUnion (fun n : ℕ ↦ F^[n] ⁻¹' V) 0)
        (ae_eq_empty.mp h0))
    · exact h1
  have hU_ne0 : ρ U ≠ 0 := hρ_open_pos U hU hUne
  have hUS_ne : (U ∩ S_orb).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hU_sub : U ⊆ S_orbᶜ := fun p hpU hpS ↦ by
      have : p ∈ (∅ : Set (Y × Y)) := hne ▸ ⟨hpU, hpS⟩
      exact this
    exact hU_ne0 (measure_mono_null hU_sub (ae_eq_univ.mp hS_univ))
  rcases hUS_ne with ⟨p, hpU, hpS⟩
  obtain ⟨n, hpn⟩ := mem_iUnion.mp hpS
  exact ⟨n, F^[n] p, ⟨p, hpU, rfl⟩, hpn⟩

/-- **Compact symbolic subshift realization (explicit subset and cylinder formulation)**:
given any probability space $(X, \mu)$, an invertible weakly mixing transformation
$T : X \simeq_{\mathrm{m}} X$, a subset $R \subseteq \mathbb{N}$, and a measurable set
$A \subseteq X$ with $\mu(A) > 0$ and $A \cap T^{-r} A = \varnothing$ for all $r \in R$, there
exist a compact nonempty shift-invariant subshift
$Y \in \mathrm{SubsystemSpace}(\sigma_{\mathrm{Bool}})$ of $\{0, 1\}^{\mathbb{Z}}$ (`ℤ → Bool`),
an ambient clopen cylinder $U_0 \subseteq \{0, 1\}^{\mathbb{Z}}$ together with its induced clopen
trace $U = Y \cap U_0$ (`Subtype.val ⁻¹' U₀`), and a Borel probability measure $m_Y$ on $Y$ such
that:
- $(Y : \mathrm{Set}(\mathbb{Z} \to \mathrm{Bool}))$ is compact, nonempty, and satisfies
  $\sigma_{\mathrm{Bool}}(Y) = Y$;
- $U_0$ is clopen in $\mathbb{Z} \to \mathrm{Bool}$, $U$ is clopen and nonempty in $Y$,
  $(Y \cap U_0)$ is nonempty, and both $U \cap S_Y^{-r} U = \varnothing$ and
  $(Y \cap U_0) \cap \sigma_{\mathrm{Bool}}^{-r}(Y \cap U_0) = \varnothing$ hold for every
  $r \in R$;
- the restricted shift $S_Y = Y.\mathrm{restrictHomeomorph}$ is topologically weakly mixing on $Y$;
- $m_Y$ is positive on nonempty opens (`m_Y.IsOpenPosMeasure`, `m_Y.support = Set.univ`),
  invariant under $S_Y$ and $S_Y^{-1}$, and weakly mixing for $S_Y$. -/
theorem exists_symbolicSubshift_nonRecurrence_of_weaklyMixing
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT_wm : IsWeaklyMixing T μ)
    {R : Set ℕ} {A : Set X} (hA_meas : MeasurableSet A) (hA_pos : 0 < μ A)
    (hA_disj : ∀ r ∈ R, A ∩ (⇑T)^[r] ⁻¹' A = ∅) :
    ∃ (Y : Dynamics.SubsystemSpace (Dynamics.twoSidedShift Bool))
      (U₀ : Set (ℤ → Bool)) (U : Set Y) (m_Y : Measure Y) (_ : IsProbabilityMeasure m_Y),
      IsCompact (Y : Set (ℤ → Bool)) ∧
      (Y : Set (ℤ → Bool)).Nonempty ∧
      Dynamics.twoSidedShift Bool '' (Y : Set (ℤ → Bool)) = (Y : Set (ℤ → Bool)) ∧
      IsClopen U₀ ∧
      U = Subtype.val ⁻¹' U₀ ∧
      IsClopen U ∧
      U.Nonempty ∧
      ((Y : Set (ℤ → Bool)) ∩ U₀).Nonempty ∧
      (∀ r ∈ R, U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅) ∧
      (∀ r ∈ R, ((Y : Set (ℤ → Bool)) ∩ U₀) ∩
        (⇑(Dynamics.twoSidedShift Bool))^[r] ⁻¹' ((Y : Set (ℤ → Bool)) ∩ U₀) = ∅) ∧
      Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) ∧
      m_Y.IsOpenPosMeasure ∧
      m_Y.support = Set.univ ∧
      MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y ∧
      MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y ∧
      IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
  classical
  let S : (ℤ → Bool) ≃ₜ (ℤ → Bool) := Dynamics.twoSidedShift Bool
  let indA : X → Bool := fun x ↦ decide (x ∈ A)
  have hindA_meas : Measurable indA := by
    intro s _
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have : indA ⁻¹' s = Set.univ := by
        ext x; by_cases hx : x ∈ A <;> simp [indA, hx, ht, hf]
      rw [this]; exact MeasurableSet.univ
    · have : indA ⁻¹' s = A := by
        ext x; by_cases hx : x ∈ A <;> simp [indA, hx, ht, hf]
      rw [this]; exact hA_meas
    · have : indA ⁻¹' s = Aᶜ := by
        ext x; by_cases hx : x ∈ A <;> simp [indA, hx, ht, hf]
      rw [this]; exact hA_meas.compl
    · have : indA ⁻¹' s = ∅ := by
        ext x; by_cases hx : x ∈ A <;> simp [indA, hx, ht, hf]
      rw [this]; exact MeasurableSet.empty
  let Φ : X → (ℤ → Bool) := fun x n ↦ indA (iterZ T n x)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun n ↦ hindA_meas.comp (measurable_iterZ T n)
  have hsemi : Semiconj Φ (⇑T) (⇑S) := fun x ↦ funext fun n ↦ by
    change indA (iterZ T n (T x)) = indA (iterZ T (n + 1) x)
    rw [iterZ_add_one]
  let m : Measure (ℤ → Bool) := μ.map Φ
  have _ : IsProbabilityMeasure m :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  have hΦ_mp : MeasurePreserving Φ μ m := ⟨hΦ_meas, rfl⟩
  have hm_wm : IsWeaklyMixing (⇑S) m :=
    hΦ_mp.isWeaklyMixing_of_semiconj hT_wm S.continuous.measurable hsemi
  have hm_mp : MeasurePreserving (⇑S) m m := hm_wm.measurePreserving
  let Y : Dynamics.SubsystemSpace S :=
    { carrier := m.support
      isCompact' := Measure.isClosed_support.isCompact
      nonempty' := Measure.nonempty_support (IsProbabilityMeasure.ne_zero m)
      image_eq' := image_support_eq_of_homeomorph S hm_mp }
  have _ : SecondCountableTopology Y :=
    TopologicalSpace.secondCountableTopology_induced Y (ℤ → Bool) Subtype.val
  have hY_meas : MeasurableSet (Y : Set (ℤ → Bool)) := Y.isClosed.measurableSet
  have hEmb : MeasurableEmbedding (Subtype.val : Y → (ℤ → Bool)) :=
    MeasurableEmbedding.subtype_coe hY_meas
  let m_Y : Measure Y := m.comap (Subtype.val : Y → (ℤ → Bool))
  have hmY_map : m_Y.map (Subtype.val : Y → (ℤ → Bool)) = m := by
    have hsupp_ae : ∀ᵐ z ∂m, z ∈ (Y : Set (ℤ → Bool)) := Measure.support_mem_ae (μ := m)
    dsimp [m_Y]
    rw [hEmb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hsupp_ae]
  have hprob_Y : IsProbabilityMeasure m_Y :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.measurable.aemeasurable).mp
      (hmY_map.symm ▸ inferInstance)
  have hopen_pos : m_Y.IsOpenPosMeasure := by
    refine ⟨fun V hV ⟨y, hyV⟩ ↦ ?_⟩
    obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hV
    have hy_supp : y.1 ∈ m.support := y.2
    rw [Measure.support_eq_forall_isOpen] at hy_supp
    have hmW_pos : 0 < m W := hy_supp W hyV hW_open
    have hmV_eq : m_Y (Subtype.val ⁻¹' W) = m W := by
      rw [← Measure.map_apply continuous_subtype_val.measurable hW_open.measurableSet, hmY_map]
    exact (hmV_eq ▸ hmW_pos).ne'
  have hsupp_univ : m_Y.support = Set.univ := Measure.support_eq_univ
  have hmY_mp : MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y := by
    refine ⟨Y.restrictHomeomorph.continuous.measurable, hEmb.map_injective ?_⟩
    rw [Measure.map_map continuous_subtype_val.measurable
        Y.restrictHomeomorph.continuous.measurable,
      show (Subtype.val : Y → (ℤ → Bool)) ∘ ⇑Y.restrictHomeomorph = ⇑S ∘ Subtype.val from
        funext Y.semiconj_subtype_val_restrictHomeomorph,
      ← Measure.map_map S.continuous.measurable continuous_subtype_val.measurable,
      hmY_map, hm_mp.map_eq]
  have hmY_symm_mp : MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y :=
    hmY_mp.symm Y.restrictHomeomorph.toMeasurableEquiv
  have hmY_wm : IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
    rw [isWeaklyMixing_prob_iff]
    rw [isWeaklyMixing_prob_iff] at hm_wm
    refine ⟨hmY_mp, fun E₁ E₂ hE₁ hE₂ ↦ ?_⟩
    have hE₁' : MeasurableSet (Subtype.val '' E₁) := hEmb.measurableSet_image.mpr hE₁
    have hE₂' : MeasurableSet (Subtype.val '' E₂) := hEmb.measurableSet_image.mpr hE₂
    have hmeas_eq : ∀ G : Set Y, m.real (Subtype.val '' G) = m_Y.real G := fun G ↦ by
      have h1 : m (Subtype.val '' G) = m_Y (Subtype.val ⁻¹' (Subtype.val '' G)) := by
        rw [← hmY_map, hEmb.map_apply]
      exact congrArg ENNReal.toReal
        (h1.trans (by rw [Set.preimage_image_eq G Subtype.val_injective]))
    have hinter_eq : ∀ k : ℕ,
        m.real ((⇑S)^[k] ⁻¹' (Subtype.val '' E₁) ∩ Subtype.val '' E₂) =
          m_Y.real ((⇑Y.restrictHomeomorph)^[k] ⁻¹' E₁ ∩ E₂) := fun k ↦ by
      have hset : Subtype.val ⁻¹' ((⇑S)^[k] ⁻¹' (Subtype.val '' E₁) ∩ Subtype.val '' E₂) =
          (⇑Y.restrictHomeomorph)^[k] ⁻¹' E₁ ∩ E₂ := by
        ext y
        simp only [mem_preimage, mem_inter_iff, ← Y.coe_restrictHomeomorph_iterate,
          Subtype.val_injective.mem_set_image]
      have h1 : m ((⇑S)^[k] ⁻¹' (Subtype.val '' E₁) ∩ Subtype.val '' E₂) =
          m_Y (Subtype.val ⁻¹' ((⇑S)^[k] ⁻¹' (Subtype.val '' E₁) ∩ Subtype.val '' E₂)) := by
        rw [← hmY_map, hEmb.map_apply]
      exact congrArg ENNReal.toReal (h1.trans (by rw [hset]))
    simpa only [hinter_eq, hmeas_eq E₁, hmeas_eq E₂] using hm_wm.2 hE₁' hE₂'
  have htop_wm : Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) :=
    isTopologicallyWeaklyMixing_of_isWeaklyMixing_openPos Y.restrictHomeomorph.continuous hmY_wm
  let U₀ : Set (ℤ → Bool) := (fun z : ℤ → Bool ↦ z 0) ⁻¹' {true}
  have hU₀_clopen : IsClopen U₀ := (isClopen_discrete {true}).preimage (continuous_apply 0)
  let U : Set Y := Subtype.val ⁻¹' U₀
  have hU_clopen : IsClopen U := hU₀_clopen.preimage continuous_subtype_val
  have hΦ_U₀ : Φ ⁻¹' U₀ = A := by
    ext x
    simp only [U₀, Φ, indA, mem_preimage, mem_singleton_iff, iterZ_zero]
    by_cases hx : x ∈ A <;> simp [hx]
  have hmU_pos : 0 < m_Y U := by
    have h1 : m_Y U = m U₀ := by
      dsimp [U]
      rw [← Measure.map_apply continuous_subtype_val.measurable hU₀_clopen.isOpen.measurableSet,
        hmY_map]
    have h2 : m U₀ = μ A := by
      dsimp [m]
      rw [Measure.map_apply hΦ_meas hU₀_clopen.isOpen.measurableSet, hΦ_U₀]
    rwa [h1, h2]
  have hU_ne : U.Nonempty :=
    nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hmU_pos
  have hYU₀_ne : ((Y : Set (ℤ → Bool)) ∩ U₀).Nonempty := by
    obtain ⟨y, hyU⟩ := hU_ne
    exact ⟨y.1, y.2, hyU⟩
  have hU_disj : ∀ r ∈ R, U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅ := by
    intro r hr
    let W₀ : Set (ℤ → Bool) := U₀ ∩ (⇑S)^[r] ⁻¹' U₀
    have hW₀_open : IsOpen W₀ :=
      hU₀_clopen.isOpen.inter (hU₀_clopen.isOpen.preimage (S.continuous.iterate r))
    have hΦ_W₀ : Φ ⁻¹' W₀ = A ∩ (⇑T)^[r] ⁻¹' A := by
      ext x
      simp only [W₀, U₀, S, Φ, indA, mem_preimage, mem_inter_iff, mem_singleton_iff,
        Dynamics.twoSidedShift_iterate_apply, zero_add, iterZ_zero, iterZ_natCast,
        decide_eq_true_eq]
      by_cases hx : x ∈ A <;> simp [hx]
    have hmW₀ : m W₀ = 0 := by
      dsimp [m]
      rw [Measure.map_apply hΦ_meas hW₀_open.measurableSet, hΦ_W₀, hA_disj r hr, measure_empty]
    have hpre_W₀ : Subtype.val ⁻¹' W₀ = U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U := by
      ext y
      simp only [W₀, U, mem_preimage, mem_inter_iff, ← Y.coe_restrictHomeomorph_iterate]
    have hmY_zero : m_Y (U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U) = 0 := by
      rw [← hpre_W₀, ← Measure.map_apply continuous_subtype_val.measurable hW₀_open.measurableSet,
        hmY_map, hmW₀]
    have h_open : IsOpen (U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U) :=
      hU_clopen.isOpen.inter
        (hU_clopen.isOpen.preimage (Y.restrictHomeomorph.continuous.iterate r))
    exact h_open.eq_empty_of_measure_zero hmY_zero
  have hYU₀_disj : ∀ r ∈ R, ((Y : Set (ℤ → Bool)) ∩ U₀) ∩
      (⇑S)^[r] ⁻¹' ((Y : Set (ℤ → Bool)) ∩ U₀) = ∅ := by
    intro r hr
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨hzY, hzU₀⟩, ⟨_, hSzU₀⟩⟩
    have hmem : (⟨z, hzY⟩ : Y) ∈ U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U := by
      refine ⟨hzU₀, ?_⟩
      change (((⇑Y.restrictHomeomorph)^[r] ⟨z, hzY⟩ : Y) : ℤ → Bool) ∈ U₀
      rwa [Y.coe_restrictHomeomorph_iterate]
    rw [hU_disj r hr] at hmem
    exact hmem
  exact ⟨Y, U₀, U, m_Y, hprob_Y, Y.isCompact, Y.nonempty, Y.image_eq, hU₀_clopen, rfl, hU_clopen,
    hU_ne, hYU₀_ne, hU_disj, hYU₀_disj, htop_wm, hopen_pos, hsupp_univ, hmY_mp, hmY_symm_mp,
    hmY_wm⟩

/-- **Compact symbolic subshift realization (`SubsystemSpace` formulation)**:
given any probability space $(X, \mu)$, an invertible weakly mixing transformation
$T : X \simeq_{\mathrm{m}} X$, a subset $R \subseteq \mathbb{N}$, and a measurable set
$A \subseteq X$ with $\mu(A) > 0$ and $A \cap T^{-r} A = \varnothing$ for all $r \in R$, there
exist a subshift $Y : \mathrm{SubsystemSpace}(\sigma_{\mathrm{Bool}})$, a nonempty clopen subset
$U \subseteq Y$, and a full-support invariant Borel probability measure $m_Y$ on $Y$ such that
$U \cap S_Y^{-r} U = \varnothing$ for all $r \in R$, the restricted shift $S_Y$ is topologically
weakly mixing, and $(Y, m_Y, S_Y)$ is weakly mixing. -/
theorem exists_subsystemSpace_nonRecurrence_of_weaklyMixing
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT_wm : IsWeaklyMixing T μ)
    {R : Set ℕ} {A : Set X} (hA_meas : MeasurableSet A) (hA_pos : 0 < μ A)
    (hA_disj : ∀ r ∈ R, A ∩ (⇑T)^[r] ⁻¹' A = ∅) :
    ∃ (Y : Dynamics.SubsystemSpace (Dynamics.twoSidedShift Bool))
      (U : Set Y) (m_Y : Measure Y) (_ : IsProbabilityMeasure m_Y),
      IsClopen U ∧
      U.Nonempty ∧
      (∀ r ∈ R, U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅) ∧
      Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) ∧
      m_Y.IsOpenPosMeasure ∧
      m_Y.support = Set.univ ∧
      MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y ∧
      MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y ∧
      IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
  obtain ⟨Y, _, U, m_Y, hprob, -, -, -, -, -, hU_cl, hU_ne, -, hU_disj, -, htop_wm, hopen_pos,
      hsupp, hmY_mp, hmY_symm, hmY_wm⟩ :=
    exists_symbolicSubshift_nonRecurrence_of_weaklyMixing T hT_wm hA_meas hA_pos hA_disj
  exact ⟨Y, U, m_Y, hprob, hU_cl, hU_ne, hU_disj, htop_wm, hopen_pos, hsupp, hmY_mp, hmY_symm,
    hmY_wm⟩

/-- **Compact symbolic subshift realization along positive integer translates**:
combining `exists_weaklyMixing_nonRecurrence_intTranslatePos_of_tailGcd` with
`exists_subsystemSpace_nonRecurrence_of_weaklyMixing`, any subset
$R \subseteq F \cup \bigcup_{i = 1}^s E_i \subseteq \mathbb{N}$ covered by a finite set $F$ and
finitely many infinite sets $E_i$ satisfying `HasTailGcdAtTop (E i)` admits for every nonzero
shift $h \in \mathbb{Z} \setminus \{0\}$ a topologically weakly mixing compact subshift
$Y \subseteq \{0, 1\}^{\mathbb{Z}}$ with a full-support weakly mixing invariant Borel probability
measure and a nonempty clopen subset $U \subseteq Y$ avoiding returns at all times in
`intTranslatePos R h`. -/
theorem exists_symbolicSubshift_nonRecurrence_intTranslatePos_of_tailGcd
    {R : Set ℕ} {s : ℕ} {F : Set ℕ} (hF_fin : F.Finite)
    {E : Fin s → Set ℕ} (hE_inf : ∀ i, (E i).Infinite)
    (hE_gcd : ∀ i, HasTailGcdAtTop (E i))
    (hR_sub : R ⊆ F ∪ ⋃ i : Fin s, E i)
    {h : ℤ} (hh : h ≠ 0) :
    ∃ (Y : Dynamics.SubsystemSpace (Dynamics.twoSidedShift Bool))
      (U : Set Y) (m_Y : Measure Y) (_ : IsProbabilityMeasure m_Y),
      IsClopen U ∧
      U.Nonempty ∧
      (∀ r ∈ intTranslatePos R h, U ∩ (⇑Y.restrictHomeomorph)^[r] ⁻¹' U = ∅) ∧
      Dynamics.IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) ∧
      m_Y.IsOpenPosMeasure ∧
      m_Y.support = Set.univ ∧
      MeasurePreserving (⇑Y.restrictHomeomorph) m_Y m_Y ∧
      MeasurePreserving (⇑Y.restrictHomeomorph.symm) m_Y m_Y ∧
      IsWeaklyMixing (⇑Y.restrictHomeomorph) m_Y := by
  obtain ⟨X, _, _, μ, _, _, T, A, -, -, hwm, hA_meas, hA_pos, hA_disj⟩ :=
    exists_weaklyMixing_nonRecurrence_intTranslatePos_of_tailGcd hF_fin hE_inf hE_gcd hR_sub hh
  exact exists_subsystemSpace_nonRecurrence_of_weaklyMixing T hwm hA_meas hA_pos hA_disj

end SymbolicRealization

end Papers.arxiv_2610_33710
