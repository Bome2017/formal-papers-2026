module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import PaperLib.NumberTheory.Farey.Neighbors

import PaperLib.NumberTheory.Farey.Mediant
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith

/-!
# Arithmetic Suspension and Farey Criteria

Arithmetic machinery for cyclic return maps and Farey criteria in *A proof of the Karpelevič
theorem via invariant polygons* (`arXiv:2609.26058`): record residues (`IsRecordTime`,
`recordDeficit`, `recordMultiplier`, `linForm`), primitivity and gcd termination
(`gcd_recordVec_eq_one`, `last_record_deficit_eq_gcd`), the unimodular record basis
(`record_basis`), suspension towers (`suspensionMap_bijective`, `suspension_firstReturn_not_mem`,
`tower_data_of_consecutive_record`), and Farey criteria (`isConsecutiveFarey_iff_det_and_den_sum`,
`den_ne_of_isConsecutiveFarey`). All declarations lie in `Papers.arxiv_2609_26058` under
standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2609_26058

private lemma nat_mod_eq_of_modEq {a b N : ℕ} (hb : b < N)
    (h : (a : ℤ) ≡ (b : ℤ) [ZMOD (N : ℤ)]) : a % N = b := by
  rw [← Int.ofNat_inj, Int.natCast_emod]
  exact h.eq.trans (Int.emod_eq_of_lt (Int.natCast_nonneg b) (Int.ofNat_lt.mpr hb))

private lemma mod_mul_eq_sub_of_linForm {N κ a ν : ℕ} {b : ℤ} (hν0 : 0 < ν) (hb : 0 < b)
    (hν : ν ≤ N) (hlin : (a : ℤ) * (κ : ℤ) - b * (N : ℤ) = -(ν : ℤ)) :
    (a * κ) % N = N - ν := by
  set bN := b.toNat; have hb_cast : (bN : ℤ) = b := Int.toNat_of_nonneg hb.le
  have hbN_pos : 0 < bN := by omega
  have hmul : a * κ = (bN - 1) * N + (N - ν) := by zify [hbN_pos, hν]; rw [hb_cast]; linarith
  rw [hmul, mul_comm (bN - 1) N, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ### Record Residues, Deficits, and the Linear Form -/

/-- The integer linear form $L(a, b) = a\kappa - bN$. -/
def linForm (κ N : ℕ) (a b : ℤ) : ℤ := a * (κ : ℤ) - b * (N : ℤ)

/-- Definitional unfolding of `linForm`. -/
theorem linForm_def (κ N : ℕ) (a b : ℤ) : linForm κ N a b = a * (κ : ℤ) - b * (N : ℤ) := rfl

/-- A nonnegative integer `h` is a record time for `(N, κ)` if `[tκ]_N < [hκ]_N` for `t < h`. -/
def IsRecordTime (N κ h : ℕ) : Prop := ∀ t : ℕ, t < h → (t * κ) % N < (h * κ) % N

/-- Definitional unfolding of `IsRecordTime`. -/
theorem isRecordTime_def (N κ h : ℕ) :
    IsRecordTime N κ h ↔ ∀ t : ℕ, t < h → (t * κ) % N < (h * κ) % N := Iff.rfl

/-- Time `0` is always a record time. -/
@[simp] theorem isRecordTime_zero (N κ : ℕ) : IsRecordTime N κ 0 :=
  fun _ ht ↦ (Nat.not_lt_zero _ ht).elim

/-- The deficit $\nu = N - [h\kappa]_N$ associated with time `h`. -/
def recordDeficit (N κ h : ℕ) : ℕ := N - (h * κ) % N

/-- Definitional unfolding of `recordDeficit`. -/
theorem recordDeficit_def (N κ h : ℕ) : recordDeficit N κ h = N - (h * κ) % N := rfl

/-- At time `0`, `recordDeficit N κ 0 = N`. -/
@[simp, grind =] theorem recordDeficit_zero (N κ : ℕ) : recordDeficit N κ 0 = N := by
  simp [recordDeficit_def]

/-- Ceiling multiplier `⌈h * κ / N⌉` for `h > 0`, and `1` at `h = 0`. -/
def recordMultiplier (N κ h : ℕ) : ℕ := if h = 0 then 1 else (h * κ + N - 1) / N

/-- Definitional unfolding of `recordMultiplier`. -/
theorem recordMultiplier_def (N κ h : ℕ) :
    recordMultiplier N κ h = if h = 0 then 1 else (h * κ + N - 1) / N := rfl

/-- At time `0`, `recordMultiplier N κ 0 = 1`. -/
@[simp, grind =] theorem recordMultiplier_zero (N κ : ℕ) : recordMultiplier N κ 0 = 1 := rfl

/-- For `0 < h`, `recordMultiplier N κ h = (h * κ + N - 1) / N`. -/
@[simp, grind =] theorem recordMultiplier_of_pos {N κ h : ℕ} (hh : 0 < h) :
    recordMultiplier N κ h = (h * κ + N - 1) / N := by
  rw [recordMultiplier_def, ite_eq_right_iff.mpr fun h0 ↦ (hh.ne' h0).elim]

/-- For `0 < N`, every deficit is positive. -/
theorem recordDeficit_pos {N κ h : ℕ} (hN : 0 < N) : 0 < recordDeficit N κ h :=
  Nat.sub_pos_of_lt (Nat.mod_lt _ hN)

/-- Every deficit is at most `N`. -/
theorem recordDeficit_le (N κ h : ℕ) : recordDeficit N κ h ≤ N := Nat.sub_le _ _

/-- Deficits strictly decrease along record times. -/
theorem recordDeficit_lt_of_isRecordTime {N κ h h' : ℕ} (hN : 0 < N)
    (hh' : IsRecordTime N κ h') (hlt : h < h') : recordDeficit N κ h' < recordDeficit N κ h := by
  have hmod := hh' h hlt; have hmod_lt := Nat.mod_lt (h' * κ) hN
  rw [recordDeficit_def, recordDeficit_def]; omega

/-- Any record time has positive `recordMultiplier` when `0 < N`. -/
theorem recordMultiplier_pos {N κ h : ℕ} (hN : 0 < N) (hh : IsRecordTime N κ h) :
    0 < recordMultiplier N κ h := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp
  · have hr : 0 < (h * κ) % N := by simpa using hh 0 hpos
    have hhk : 0 < h * κ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
    rw [recordMultiplier_of_pos hpos, Nat.div_pos_iff]; exact ⟨hN, by omega⟩

/-- Record multipliers are monotone along record times when `0 < N`. -/
theorem recordMultiplier_le_of_isRecordTime {N κ h h' : ℕ} (hN : 0 < N)
    (hh' : IsRecordTime N κ h') (hlt : h < h') :
    recordMultiplier N κ h ≤ recordMultiplier N κ h' := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · rw [recordMultiplier_zero]; exact recordMultiplier_pos hN hh'
  · rw [recordMultiplier_of_pos hpos, recordMultiplier_of_pos (lt_trans hpos hlt)]
    exact Nat.div_le_div_right (by have := Nat.mul_le_mul_right κ hlt.le; omega)

/-- Evaluating `linForm κ N` on a record vector `(h, b)` yields minus the deficit `-ν`. -/
theorem linForm_recordVec_eq_neg_deficit {N κ h : ℕ} (hN : 0 < N) (hh : IsRecordTime N κ h) :
    linForm κ N (h : ℤ) (recordMultiplier N κ h : ℤ) = -(recordDeficit N κ h : ℤ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp [linForm_def, recordDeficit_def]
  · have hr_pos : 0 < (h * κ) % N := by simpa using hh 0 hpos
    have hr_lt := Nat.mod_lt (h * κ) hN
    have hdiv : ((h * κ) / N) * N + (h * κ) % N = h * κ :=
      mul_comm N (h * κ / N) ▸ Nat.div_add_mod (h * κ) N
    have hb_ge : (h * κ) / N + 1 ≤ (h * κ + N - 1) / N :=
      (Nat.le_div_iff_mul_le hN).mpr (by rw [Nat.add_mul, one_mul]; omega)
    have hb_lt : (h * κ + N - 1) / N < (h * κ) / N + 2 :=
      (Nat.div_lt_iff_lt_mul hN).mpr (by rw [Nat.add_mul]; omega)
    have hb_eq : recordMultiplier N κ h = (h * κ) / N + 1 := by
      rw [recordMultiplier_of_pos hpos]; omega
    have hdivZ : ((h * κ) / N : ℕ) * (N : ℤ) + ((h * κ) % N : ℕ) = (h : ℤ) * (κ : ℤ) := by
      exact_mod_cast hdiv
    rw [linForm_def, recordDeficit_def, hb_eq]; zify [hr_lt.le]; linarith

/-- Every record vector `(h, b)` is primitive: `Nat.gcd h b = 1`. -/
theorem gcd_recordVec_eq_one {N κ h : ℕ} (hN : 0 < N) (hh : IsRecordTime N κ h) :
    Nat.gcd h (recordMultiplier N κ h) = 1 := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp
  · set b := recordMultiplier N κ h; set g := Nat.gcd h b
    have hb_pos := recordMultiplier_pos hN hh; have hg_pos := Nat.gcd_pos_of_pos_left b hpos
    by_contra hg_ne; have hg_gt : 1 < g := by omega
    set h₁ := h / g; set b₁ := b / g
    have hh₁ : g * h₁ = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h b)
    have hb₁ : g * b₁ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right h b)
    have hh₁_lt : h₁ < h := Nat.div_lt_self hpos hg_gt
    have hb₁_pos : 0 < b₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hb₁; omega
    have hlin := linForm_recordVec_eq_neg_deficit hN hh; rw [linForm_def] at hlin
    have hmul_eq : (g : ℤ) * ((b₁ : ℤ) * (N : ℤ) - (h₁ : ℤ) * (κ : ℤ)) =
        (recordDeficit N κ h : ℤ) := by
      zify at hh₁ hb₁; linear_combination -hlin + (κ : ℤ) * hh₁.symm - (N : ℤ) * hb₁.symm
    have hdiff_pos : 0 < (b₁ : ℤ) * (N : ℤ) - (h₁ : ℤ) * (κ : ℤ) := by
      have := recordDeficit_pos (κ := κ) (h := h) hN; nlinarith only [hg_pos, this, hmul_eq]
    set ν₁ := ((b₁ : ℤ) * (N : ℤ) - (h₁ : ℤ) * (κ : ℤ)).toNat
    have hν₁_cast : (ν₁ : ℤ) = (b₁ : ℤ) * (N : ℤ) - (h₁ : ℤ) * (κ : ℤ) :=
      Int.toNat_of_nonneg hdiff_pos.le
    have hν₁_pos : 0 < ν₁ := by omega
    have hν₁_mul : g * ν₁ = recordDeficit N κ h := by zify; rw [hν₁_cast]; exact hmul_eq
    have hν₁_lt : ν₁ < recordDeficit N κ h := by nlinarith only [hg_gt, hν₁_pos, hν₁_mul]
    have hmod₁ : (h₁ * κ) % N = N - ν₁ := mod_mul_eq_sub_of_linForm hν₁_pos
      (Int.natCast_pos.mpr hb₁_pos) (le_trans hν₁_lt.le (recordDeficit_le N κ h)) (by linarith)
    have hmod_lt := Nat.mod_lt (h * κ) hN; rw [recordDeficit_def] at hν₁_lt
    exact absurd (by rw [hmod₁]; omega : (h * κ) % N < (h₁ * κ) % N)
      (not_lt.mpr (le_of_lt (hh h₁ hh₁_lt)))

/-- `Nat.gcd N κ` divides every residue `(t * κ) % N`, bounding `(t * κ) % N ≤ N - gcd N κ`. -/
theorem mod_mul_le_sub_gcd {N κ : ℕ} (hN : 0 < N) (t : ℕ) : (t * κ) % N ≤ N - Nat.gcd N κ := by
  have hlt := Nat.mod_lt (t * κ) hN
  have hdvd : Nat.gcd N κ ∣ (t * κ) % N :=
    (Nat.dvd_mod_iff (Nat.gcd_dvd_left N κ)).mpr (dvd_mul_of_dvd_right (Nat.gcd_dvd_right N κ) t)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub (Nat.gcd_dvd_left N κ) hdvd); omega

/-- `Nat.gcd N κ` divides every `recordDeficit N κ h`. -/
theorem gcd_dvd_recordDeficit (N κ h : ℕ) : Nat.gcd N κ ∣ recordDeficit N κ h :=
  Nat.dvd_sub (Nat.gcd_dvd_left N κ) ((Nat.dvd_mod_iff (Nat.gcd_dvd_left N κ)).mpr
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right N κ) h))

/-- Every `recordDeficit N κ h` is at least `Nat.gcd N κ` when `0 < N`. -/
theorem gcd_le_recordDeficit {N κ h : ℕ} (hN : 0 < N) : Nat.gcd N κ ≤ recordDeficit N κ h :=
  Nat.le_of_dvd (recordDeficit_pos hN) (gcd_dvd_recordDeficit N κ h)

/-- Existence of a final record time whose deficit equals `Nat.gcd N κ`. -/
theorem last_record_deficit_eq_gcd {N κ : ℕ} (hN : 0 < N) :
    ∃ h : ℕ, IsRecordTime N κ h ∧ recordDeficit N κ h = Nat.gcd N κ ∧
      ∀ t : ℕ, IsRecordTime N κ t → t ≤ h := by
  set δ := Nat.gcd N κ; have hδ_pos := Nat.gcd_pos_of_pos_left κ hN
  have hδ_le : δ ≤ N := Nat.le_of_dvd hN (Nat.gcd_dvd_left N κ)
  have hbez := Nat.gcd_eq_gcd_ab N κ; let t₀ := ((-Nat.gcdB N κ) % (N : ℤ)).toNat
  have ht₀_modEq : (t₀ : ℤ) ≡ -Nat.gcdB N κ [ZMOD (N : ℤ)] := by
    rw [Int.ModEq, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr hN).ne'),
      Int.emod_emod]
  have hmul_modEq : ((t₀ * κ : ℕ) : ℤ) ≡ (-Nat.gcdB N κ) * (κ : ℤ) [ZMOD (N : ℤ)] := by
    simpa [Nat.cast_mul] using ht₀_modEq.mul_right (κ : ℤ)
  have hrhs_modEq : (-Nat.gcdB N κ) * (κ : ℤ) ≡ ((N - δ : ℕ) : ℤ) [ZMOD (N : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨1 - Nat.gcdA N κ, by have := Int.ofNat_sub hδ_le; linarith⟩
  have hex : ∃ t : ℕ, (t * κ) % N = N - δ :=
    ⟨t₀, nat_mod_eq_of_modEq (by omega) (hmul_modEq.trans hrhs_modEq)⟩
  let h := Nat.find hex; have hh_mod : (h * κ) % N = N - δ := Nat.find_spec hex
  refine ⟨h, fun t ht ↦ ?_, by rw [recordDeficit_def, hh_mod]; omega, fun t ht ↦ ?_⟩
  · have := Nat.find_min hex ht; have := mod_mul_le_sub_gcd (κ := κ) hN t; omega
  · by_contra hgt; have := ht h (by omega); have := mod_mul_le_sub_gcd (κ := κ) hN t; omega

/-- Any maximal record time has deficit equal to `Nat.gcd N κ`. -/
theorem recordDeficit_eq_gcd_of_last {N κ h : ℕ} (hN : 0 < N) (hh : IsRecordTime N κ h)
    (hlast : ∀ t : ℕ, h < t → ¬ IsRecordTime N κ t) : recordDeficit N κ h = Nat.gcd N κ := by
  rcases last_record_deficit_eq_gcd (κ := κ) hN with ⟨hmax, hmax_rec, hmax_def, hmax_ub⟩
  have hge : hmax ≤ h := by_contra fun hlt ↦ hlast hmax (by omega) hmax_rec
  rw [le_antisymm (hmax_ub h hh) hge, hmax_def]

/-! ### Consecutive Records and the Unimodular Record Basis -/

/-- Record times `h < h'` are consecutive if no `t` with `h < t < h'` is a record time. -/
def ConsecutiveRecord (N κ h h' : ℕ) : Prop :=
  h < h' ∧ IsRecordTime N κ h ∧ IsRecordTime N κ h' ∧
    ∀ t : ℕ, h < t → t < h' → ¬ IsRecordTime N κ t

/-- Definitional unfolding of `ConsecutiveRecord`. -/
theorem consecutiveRecord_def (N κ h h' : ℕ) :
    ConsecutiveRecord N κ h h' ↔
      h < h' ∧ IsRecordTime N κ h ∧ IsRecordTime N κ h' ∧
        ∀ t : ℕ, h < t → t < h' → ¬ IsRecordTime N κ t := Iff.rfl

/-- Every record time with deficit `> Nat.gcd N κ` has a consecutive successor record time. -/
theorem exists_next_consecutiveRecord {N κ h : ℕ} (hN : 0 < N) (hh : IsRecordTime N κ h)
    (hgt : Nat.gcd N κ < recordDeficit N κ h) : ∃ h' : ℕ, ConsecutiveRecord N κ h h' := by
  classical
  rcases last_record_deficit_eq_gcd (κ := κ) hN with ⟨hmax, hmax_rec, hmax_def, hmax_ub⟩
  have hne : h ≠ hmax := fun heq ↦ by rw [heq, hmax_def] at hgt; exact lt_irrefl _ hgt
  have hex : ∃ t : ℕ, h < t ∧ IsRecordTime N κ t :=
    ⟨hmax, lt_of_le_of_ne (hmax_ub h hh) hne, hmax_rec⟩
  let h' := Nat.find hex; have hs := Nat.find_spec hex
  exact ⟨h', hs.1, hh, hs.2, fun t hht hth' ht_rec ↦ Nat.find_min hex hth' ⟨hht, ht_rec⟩⟩

/-- For `1 ≤ κ < N`, times `0` and `1` form consecutive records. -/
theorem consecutiveRecord_zero_one {N κ : ℕ} (hκ1 : 1 ≤ κ) (hκN : κ < N) :
    ConsecutiveRecord N κ 0 1 := by
  refine ⟨Nat.zero_lt_one, isRecordTime_zero N κ, fun t ht ↦ ?_, fun t h0 ht1 _ ↦ by omega⟩
  have ht0 : t = 0 := by omega
  subst ht0; rw [zero_mul, Nat.zero_mod, one_mul, Nat.mod_eq_of_lt hκN]; exact hκ1

/-- **Unimodular Record Basis**: consecutive records `V = (h, b)` and `V' = (h', b')` satisfy
`U = V' - V = (q, p)` with `det(U, V) = 1`, `L(U) = Δ`, `L(V) = -ν`, `q * ν + h * Δ = N`,
`gcd Δ ν = gcd N κ`, and unique integer basis representation. -/
theorem record_basis {N κ h h' : ℕ} (hκ1 : 1 ≤ κ) (hκN : κ < N)
    (hcons : ConsecutiveRecord N κ h h') :
    let b := recordMultiplier N κ h; let b' := recordMultiplier N κ h'
    let ν := recordDeficit N κ h; let ν' := recordDeficit N κ h'
    let q := h' - h; let p := b' - b; let Δ := ν - ν'
    b ≤ b' ∧ 0 < q ∧ 0 < Δ ∧ Δ < ν ∧ 0 < ν' ∧
    (q : ℤ) * (b : ℤ) - (p : ℤ) * (h : ℤ) = 1 ∧
    linForm κ N (q : ℤ) (p : ℤ) = (Δ : ℤ) ∧ linForm κ N (h : ℤ) (b : ℤ) = -(ν : ℤ) ∧
    q * ν + h * Δ = N ∧ Nat.gcd Δ ν = Nat.gcd N κ ∧
    (∀ z : ℤ × ℤ, ∃! c : ℤ × ℤ,
      z = c.1 • ((q : ℤ), (p : ℤ)) + c.2 • ((h : ℤ), (b : ℤ))) := by
  rcases hcons with ⟨hlt, hh, hh', hnot⟩; have hN : 0 < N := by omega
  set b := recordMultiplier N κ h; set b' := recordMultiplier N κ h'
  set ν := recordDeficit N κ h; set ν' := recordDeficit N κ h'
  set q := h' - h; set p := b' - b; set Δ := ν - ν'
  have hb_le := recordMultiplier_le_of_isRecordTime hN hh' hlt
  have hν_pos := recordDeficit_pos (κ := κ) (h := h) hN
  have hν'_pos := recordDeficit_pos (κ := κ) (h := h') hN
  have hν'_lt := recordDeficit_lt_of_isRecordTime hN hh' hlt
  have hq_pos : 0 < q := Nat.sub_pos_of_lt hlt; have hΔ_pos : 0 < Δ := Nat.sub_pos_of_lt hν'_lt
  have hΔ_lt : Δ < ν := Nat.sub_lt hν_pos hν'_pos
  have hlinV := linForm_recordVec_eq_neg_deficit hN hh
  have hlinV' := linForm_recordVec_eq_neg_deficit hN hh'
  have hq_cast : (q : ℤ) = (h' : ℤ) - (h : ℤ) := Int.ofNat_sub hlt.le
  have hp_cast : (p : ℤ) = (b' : ℤ) - (b : ℤ) := Int.ofNat_sub hb_le
  have hlinU : linForm κ N (q : ℤ) (p : ℤ) = (Δ : ℤ) := by
    simp only [linForm_def] at hlinV hlinV' ⊢; rw [hq_cast, hp_cast, Int.ofNat_sub hν'_lt.le]
    linarith
  set D : ℤ := (q : ℤ) * (b : ℤ) - (p : ℤ) * (h : ℤ)
  have hDN : D * (N : ℤ) = (q : ℤ) * (ν : ℤ) + (h : ℤ) * (Δ : ℤ) := by
    have h1 := hlinV; have h2 := hlinU; rw [linForm_def] at h1 h2
    dsimp [D]; linear_combination (q : ℤ) * (-h1) + (h : ℤ) * h2
  have hD_pos : 0 < D := by nlinarith only [hN, hq_pos, hν_pos, hΔ_pos, hDN]
  have hD_eq_one : D = 1 := by
    by_contra hD_ne; have hD_gt : 1 < D := by omega
    have hbezV : (h : ℤ) * Nat.gcdA h b + (b : ℤ) * Nat.gcdB h b = 1 := by
      have hg := Nat.gcd_eq_gcd_ab h b; rw [gcd_recordVec_eq_one hN hh] at hg; exact hg.symm
    have hbezV' : (h' : ℤ) * Nat.gcdA h' b' + (b' : ℤ) * Nat.gcdB h' b' = 1 := by
      have hg := Nat.gcd_eq_gcd_ab h' b'; rw [gcd_recordVec_eq_one hN hh'] at hg; exact hg.symm
    let r := Nat.gcdA h b; let s := Nat.gcdB h b; let a := (h' : ℤ) * r + (b' : ℤ) * s
    have hD_det : D = (h' : ℤ) * (b : ℤ) - (b' : ℤ) * (h : ℤ) := by
      dsimp [D]; rw [hq_cast, hp_cast]; ring
    have hV'_h : (h' : ℤ) = a * (h : ℤ) + D * s := by
      dsimp [a]; rw [hD_det]; linear_combination -(h' : ℤ) * hbezV
    have hV'_b : (b' : ℤ) = a * (b : ℤ) - D * r := by
      dsimp [a]; rw [hD_det]; linear_combination -(b' : ℤ) * hbezV
    have hnot_dvd : ¬ D ∣ a := fun ⟨m, hm⟩ ↦ absurd (Int.le_of_dvd zero_lt_one (show D ∣ (1 : ℤ)
      from hbezV' ▸ dvd_add (dvd_mul_of_dvd_left ⟨m * (h : ℤ) + s, by rw [hV'_h, hm]; ring⟩ _)
        (dvd_mul_of_dvd_left ⟨m * (b : ℤ) - r, by rw [hV'_b, hm]; ring⟩ _))) (by omega)
    let k := a / D + 1; let c := k * D - a
    have hc_eq : c = D - a % D := by have := Int.mul_ediv_add_emod a D; dsimp [c, k]; linarith
    have hmod_ne : a % D ≠ 0 := fun h0 ↦ hnot_dvd (Int.dvd_of_emod_eq_zero h0)
    have hc_pos : 0 < c := by have := Int.emod_lt_of_pos a hD_pos; omega
    have hc_lt : c < D := by have := Int.emod_nonneg a hD_pos.ne'; omega
    let w₁ := k * (h : ℤ) + s; let w₂ := k * (b : ℤ) - r
    have hDw₁ : D * w₁ = c * (h : ℤ) + (h' : ℤ) := by dsimp [w₁, c]; rw [hV'_h]; ring
    have hDw₂ : D * w₂ = c * (b : ℤ) + (b' : ℤ) := by dsimp [w₂, c]; rw [hV'_b]; ring
    have hw₁_pos : 0 < w₁ := by nlinarith only [hD_pos, hDw₁, hc_pos, hlt]
    have hw₁_lt : w₁ < (h' : ℤ) := by
      have := Int.ofNat_lt.mpr hlt; nlinarith only [hD_pos, hDw₁, hc_pos, hc_lt, this]
    let νW_Z := w₂ * (N : ℤ) - w₁ * (κ : ℤ)
    have hDνW : D * νW_Z = c * (ν : ℤ) + (ν' : ℤ) := by
      have h1 := hlinV; have h2 := hlinV'; rw [linForm_def] at h1 h2
      dsimp [νW_Z]; linear_combination hDw₂ * (N : ℤ) - hDw₁ * (κ : ℤ) - c * h1 - h2
    have hνW_pos : 0 < νW_Z := by nlinarith only [hD_pos, hDνW, hc_pos, hν'_pos]
    have hνW_lt : νW_Z < (ν : ℤ) := by
      have := Int.ofNat_lt.mpr hν'_lt; nlinarith only [hD_pos, hDνW, hc_pos, hc_lt, this]
    set t := w₁.toNat; set νW := νW_Z.toNat
    have ht_cast : (t : ℤ) = w₁ := Int.toNat_of_nonneg hw₁_pos.le
    have hνW_cast : (νW : ℤ) = νW_Z := Int.toNat_of_nonneg hνW_pos.le
    have hw₂_pos : 0 < w₂ := by
      dsimp [νW_Z] at hνW_pos; nlinarith only [hN, hw₁_pos, hκ1, hνW_pos]
    have hmod_t : (t * κ) % N = N - νW := mod_mul_eq_sub_of_linForm (by omega) hw₂_pos
      (le_trans (by omega) (recordDeficit_le N κ h))
      (by rw [ht_cast, hνW_cast]; dsimp [νW_Z]; ring)
    have hmod_gt : (h * κ) % N < (t * κ) % N := by
      have := Nat.mod_lt (h * κ) hN; rw [hmod_t]; dsimp [ν] at hνW_lt
      rw [recordDeficit_def] at hνW_lt; omega
    classical
    have hex_rec : ∃ u : ℕ, (h * κ) % N < (u * κ) % N := ⟨t, hmod_gt⟩
    let u₀ := Nat.find hex_rec; have hu₀_gt : (h * κ) % N < (u₀ * κ) % N := Nat.find_spec hex_rec
    have hu₀_lt : u₀ < h' := lt_of_le_of_lt (Nat.find_min' hex_rec hmod_gt) (by omega)
    have hu₀_rec : IsRecordTime N κ u₀ := fun s hs ↦
      lt_of_le_of_lt (not_lt.mp fun hnot_lt ↦ Nat.find_min hex_rec hs hnot_lt) hu₀_gt
    have hh_lt_u₀ : h < u₀ := by
      by_contra hle_u₀; rcases lt_or_eq_of_le (not_lt.mp hle_u₀) with hu₀_lt_h | hu₀_eq
      · exact not_lt_of_gt hu₀_gt (hh u₀ hu₀_lt_h)
      · rw [hu₀_eq] at hu₀_gt; exact lt_irrefl _ hu₀_gt
    exact hnot u₀ hh_lt_u₀ hu₀_lt hu₀_rec
  have hqν_eq : q * ν + h * Δ = N := by zify; rw [← hDN, hD_eq_one, one_mul]
  have hgcd_eq : Nat.gcd Δ ν = Nat.gcd N κ := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (hqν_eq ▸ dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_right Δ ν) q)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left Δ ν) h)) ?_
      have hκ_comb : (b : ℤ) * (Δ : ℤ) + (p : ℤ) * (ν : ℤ) = (κ : ℤ) := by
        have h1 := hlinV; have h2 := hlinU; rw [linForm_def] at h1 h2; dsimp [D] at hD_eq_one
        linear_combination -(b : ℤ) * h2 + (p : ℤ) * h1 + (κ : ℤ) * hD_eq_one
      exact Int.ofNat_dvd.mp (hκ_comb ▸ dvd_add
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left Δ ν)) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right Δ ν)) _))
    · refine Nat.dvd_gcd ?_ (gcd_dvd_recordDeficit N κ h)
      exact Int.ofNat_dvd.mp ((show (q : ℤ) * (κ : ℤ) - (p : ℤ) * (N : ℤ) = (Δ : ℤ) by
        simpa [linForm_def] using hlinU) ▸ dvd_sub
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right N κ)) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left N κ)) _))
  refine ⟨hb_le, hq_pos, hΔ_pos, hΔ_lt, hν'_pos, hD_eq_one, hlinU, hlinV, hqν_eq, hgcd_eq, ?_⟩
  intro z; refine ⟨(z.1 * (b : ℤ) - z.2 * (h : ℤ), z.2 * (q : ℤ) - z.1 * (p : ℤ)), ?_, ?_⟩
  · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      dsimp [D] at hD_eq_one
    · linear_combination -z.1 * hD_eq_one
    · linear_combination -z.2 * hD_eq_one
  · rintro ⟨c₁, c₂⟩ hc
    have hfst : z.1 = c₁ * (q : ℤ) + c₂ * (h : ℤ) := by simpa using congrArg Prod.fst hc
    have hsnd : z.2 = c₁ * (p : ℤ) + c₂ * (b : ℤ) := by simpa using congrArg Prod.snd hc
    dsimp [D] at hD_eq_one; ext
    · rw [hfst, hsnd]; linear_combination -c₁ * hD_eq_one
    · rw [hfst, hsnd]; linear_combination -c₂ * hD_eq_one

/-! ### Suspension Tower Bijection and First-Return Characterization -/

/-- Height $H_j$ of the suspension tower starting at base $j \in \{1, \ldots, \nu\}$. -/
def towerHeight (ν Δ q h j : ℕ) : ℕ := if j ≤ ν - Δ then q else q + h

/-- Definitional unfolding of `towerHeight`. -/
theorem towerHeight_def (ν Δ q h j : ℕ) :
    towerHeight ν Δ q h j = if j ≤ ν - Δ then q else q + h := rfl

/-- Tower height on the lower block `j ≤ ν - Δ`. -/
@[simp, grind =] theorem towerHeight_of_le {ν Δ q h j : ℕ} (hle : j ≤ ν - Δ) :
    towerHeight ν Δ q h j = q := by
  rw [towerHeight_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hle).elim]

/-- Tower height on the upper block `ν - Δ < j`. -/
@[simp, grind =] theorem towerHeight_of_gt {ν Δ q h j : ℕ} (hgt : ν - Δ < j) :
    towerHeight ν Δ q h j = q + h := by
  rw [towerHeight_def, ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hgt hle).elim]

/-- Positivity of `towerHeight` whenever `0 < q`. -/
theorem towerHeight_pos {ν Δ q h j : ℕ} (hq : 0 < q) : 0 < towerHeight ν Δ q h j := by
  rw [towerHeight_def]; split_ifs <;> omega

/-- Return permutation $\sigma(j) = j + \Delta \pmod \nu$ on $\{1, \ldots, \nu\}$. -/
def returnPerm (ν Δ j : ℕ) : ℕ := if j ≤ ν - Δ then j + Δ else j + Δ - ν

/-- Definitional unfolding of `returnPerm`. -/
theorem returnPerm_def (ν Δ j : ℕ) :
    returnPerm ν Δ j = if j ≤ ν - Δ then j + Δ else j + Δ - ν := rfl

/-- Return permutation on the lower block `j ≤ ν - Δ`. -/
@[simp, grind =] theorem returnPerm_of_le {ν Δ j : ℕ} (hle : j ≤ ν - Δ) :
    returnPerm ν Δ j = j + Δ := by
  rw [returnPerm_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hle).elim]

/-- Return permutation on the upper block `ν - Δ < j`. -/
@[simp, grind =] theorem returnPerm_of_gt {ν Δ j : ℕ} (hgt : ν - Δ < j) :
    returnPerm ν Δ j = j + Δ - ν := by
  rw [returnPerm_def, ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hgt hle).elim]

/-- `returnPerm ν Δ j` is at least `1` when `Δ ≤ ν` and `1 ≤ j`. -/
theorem one_le_returnPerm {ν Δ j : ℕ} (hΔ : Δ ≤ ν) (hj1 : 1 ≤ j) : 1 ≤ returnPerm ν Δ j := by
  rw [returnPerm_def]; split_ifs <;> omega

/-- Upper bound `returnPerm ν Δ j ≤ ν` when `Δ ≤ ν` and `j ≤ ν`. -/
theorem returnPerm_le {ν Δ j : ℕ} (hΔ : Δ ≤ ν) (hjν : j ≤ ν) : returnPerm ν Δ j ≤ ν := by
  rw [returnPerm_def]; split_ifs <;> omega

/-- Suspension map $\pi(j, t) = [j + t\kappa]_N$ from the $\nu$ towers to `Fin N`. -/
def suspensionMap (N κ ν Δ q h : ℕ) (hN : 0 < N)
    (p : (j : Fin ν) × Fin (towerHeight ν Δ q h (j.1 + 1))) : Fin N :=
  ⟨((p.1.1 + 1) + p.2.1 * κ) % N, Nat.mod_lt _ hN⟩

/-- Definitional unfolding of `suspensionMap`. -/
theorem suspensionMap_def (N κ ν Δ q h : ℕ) (hN : 0 < N)
    (p : (j : Fin ν) × Fin (towerHeight ν Δ q h (j.1 + 1))) :
    suspensionMap N κ ν Δ q h hN p = ⟨((p.1.1 + 1) + p.2.1 * κ) % N, Nat.mod_lt _ hN⟩ := rfl

/-- Explicit residue value of `suspensionMap`. -/
@[simp, grind =] theorem suspensionMap_val (N κ ν Δ q h : ℕ) (hN : 0 < N)
    (p : (j : Fin ν) × Fin (towerHeight ν Δ q h (j.1 + 1))) :
    (suspensionMap N κ ν Δ q h hN p).1 = ((p.1.1 + 1) + p.2.1 * κ) % N := rfl

/-- Applied formula for `suspensionMap` on a sigma pair `⟨j, t⟩`. -/
@[simp, grind =] theorem suspensionMap_apply (N κ ν Δ q h : ℕ) (hN : 0 < N) (j : Fin ν)
    (t : Fin (towerHeight ν Δ q h (j.1 + 1))) :
    suspensionMap N κ ν Δ q h hN ⟨j, t⟩ = ⟨((j.1 + 1) + t.1 * κ) % N, Nat.mod_lt _ hN⟩ := rfl

/-- The total size of the suspension tower domain equals `N` when `q * ν + h * Δ = N`. -/
theorem card_towerDomain {N ν Δ q h : ℕ} (hΔ : Δ ≤ ν) (hN : q * ν + h * Δ = N) :
    Fintype.card ((j : Fin ν) × Fin (towerHeight ν Δ q h (j.1 + 1))) = N := by
  rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ towerHeight ν Δ q h (j + 1))]
  have hsplit : ∀ j : ℕ, towerHeight ν Δ q h (j + 1) = q + (if ν - Δ < j + 1 then h else 0) :=
    fun j ↦ by rw [towerHeight_def]; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    show (Finset.range ν).filter (fun j ↦ ν - Δ < j + 1) = Finset.Ico (ν - Δ) ν by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
    Nat.card_Ico, smul_eq_mul, show ν - (ν - Δ) = Δ by omega]; nlinarith

/-- At the return height `t = H_j`, `(j + H_j * κ) % N = returnPerm ν Δ j % N`. -/
theorem suspension_return_eq {N κ ν Δ q h : ℕ}
    (hqκ : ((q * κ : ℕ) : ℤ) ≡ (Δ : ℤ) [ZMOD N])
    (hhκ : ((h * κ : ℕ) : ℤ) ≡ -(ν : ℤ) [ZMOD N]) (j : ℕ) :
    (j + towerHeight ν Δ q h j * κ) % N = returnPerm ν Δ j % N := by
  rw [← Int.ofNat_inj, Int.natCast_emod, Int.natCast_emod]; refine Int.ModEq.eq ?_
  by_cases hle : j ≤ ν - Δ
  · rw [towerHeight_of_le hle, returnPerm_of_le hle]; push_cast; exact hqκ.add_left (j : ℤ)
  · have hgt : ν - Δ < j := by omega
    rw [towerHeight_of_gt hgt, returnPerm_of_gt hgt,
      show ((j + Δ - ν : ℕ) : ℤ) = (j : ℤ) + ((Δ : ℤ) + -(ν : ℤ)) by omega,
      show ((j + (q + h) * κ : ℕ) : ℤ) =
        (j : ℤ) + (((q * κ : ℕ) : ℤ) + ((h * κ : ℕ) : ℤ)) by push_cast; ring]
    exact (hqκ.add hhκ).add_left (j : ℤ)

/-- **Suspension Tower Bijection**: $\pi$ maps the $\nu$ towers bijectively onto `Fin N`. -/
theorem suspensionMap_bijective {N κ ν Δ q h : ℕ} (hν : 0 < ν) (hΔ : 0 < Δ) (hq : 0 < q)
    (hΔν : Δ ≤ ν) (hνN : ν ≤ N)
    (hqκ : ((q * κ : ℕ) : ℤ) ≡ (Δ : ℤ) [ZMOD N])
    (hhκ : ((h * κ : ℕ) : ℤ) ≡ -(ν : ℤ) [ZMOD N])
    (hN_eq : q * ν + h * Δ = N) (hgcd : Nat.gcd Δ ν = Nat.gcd κ N) :
    Function.Bijective (suspensionMap N κ ν Δ q h (lt_of_lt_of_le hν hνN)) := by
  have hN : 0 < N := lt_of_lt_of_le hν hνN; set π := suspensionMap N κ ν Δ q h hN
  let step : (j : Fin ν) × Fin (towerHeight ν Δ q h (j.1 + 1)) →
      (j : Fin ν) × Fin (towerHeight ν Δ q h (j.1 + 1)) := fun ⟨j, t⟩ ↦
    if ht : t.1 + 1 < towerHeight ν Δ q h (j.1 + 1) then ⟨j, ⟨t.1 + 1, ht⟩⟩
    else ⟨⟨returnPerm ν Δ (j.1 + 1) - 1, by
      have := one_le_returnPerm hΔν (by omega : 1 ≤ j.1 + 1)
      have := returnPerm_le hΔν (Nat.add_one_le_iff.mpr j.2); omega⟩, ⟨0, towerHeight_pos hq⟩⟩
  have hstep_val : ∀ p, (π (step p)).1 = ((π p).1 + κ) % N := by
    rintro ⟨j, t⟩; by_cases ht : t.1 + 1 < towerHeight ν Δ q h (j.1 + 1)
    · simp only [step, ht, ↓reduceDIte, π, suspensionMap_apply]; rw [Nat.mod_add_mod]; ring_nf
    · simp only [step, ht, ↓reduceDIte, π, suspensionMap_apply, zero_mul, add_zero]
      have ht_eq : t.1 + 1 = towerHeight ν Δ q h (j.1 + 1) := by omega
      rw [Nat.sub_add_cancel (one_le_returnPerm hΔν (by omega : 1 ≤ j.1 + 1)), Nat.mod_add_mod,
        show j.1 + 1 + t.1 * κ + κ = (j.1 + 1) + (t.1 + 1) * κ by ring, ht_eq]
      exact (suspension_return_eq hqκ hhκ (j.1 + 1)).symm
  have hstep_iter : ∀ k p, (π (step^[k] p)).1 = ((π p).1 + k * κ) % N := by
    intro k; induction k with
    | zero => intro p; simp [Nat.mod_eq_of_lt (π p).2]
    | succ k ih => intro p; simp [Function.iterate_succ_apply', hstep_val, ih, add_mul, add_assoc]
  have hsurj : Function.Surjective π := by
    intro y; set δ := Nat.gcd Δ ν
    have hδ_pos := Nat.gcd_pos_of_pos_left ν hΔ
    have hδ_le : δ ≤ ν := Nat.le_of_dvd hν (Nat.gcd_dvd_right Δ ν)
    let r₀ := if y.1 % δ = 0 then δ else y.1 % δ
    have hr₀_pos : 1 ≤ r₀ := by dsimp [r₀]; split_ifs <;> omega
    have hr₀_le : r₀ ≤ ν := by
      dsimp [r₀]; split_ifs; exacts [hδ_le, le_trans (Nat.mod_lt y.1 hδ_pos).le hδ_le]
    have hr₀_mod : r₀ % δ = y.1 % δ := by
      dsimp [r₀]; split_ifs with h0
      exacts [by simp [h0], Nat.mod_eq_of_lt (Nat.mod_lt y.1 hδ_pos)]
    rcases Int.modEq_iff_dvd.mp (show (r₀ : ℤ) ≡ (y.1 : ℤ) [ZMOD δ] by
      rw [Int.ModEq]; exact_mod_cast hr₀_mod) with ⟨m, hm⟩
    have hbez : (δ : ℤ) = (κ : ℤ) * Nat.gcdA κ N + (N : ℤ) * Nat.gcdB κ N :=
      hgcd ▸ Nat.gcd_eq_gcd_ab κ N
    let k := ((m * Nat.gcdA κ N) % (N : ℤ)).toNat
    have hk_modEq : (k : ℤ) ≡ m * Nat.gcdA κ N [ZMOD (N : ℤ)] := by
      rw [Int.ModEq, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr hN).ne'),
        Int.emod_emod]
    have hsum_modEq : ((r₀ + k * κ : ℕ) : ℤ) ≡ (y.1 : ℤ) [ZMOD (N : ℤ)] := by
      refine (show ((r₀ + k * κ : ℕ) : ℤ) ≡ (r₀ : ℤ) + m * Nat.gcdA κ N * (κ : ℤ)
          [ZMOD (N : ℤ)] by
        simpa [Nat.cast_add, Nat.cast_mul] using
          Int.ModEq.add_left (r₀ : ℤ) (hk_modEq.mul_right (κ : ℤ))).trans
        (Int.modEq_iff_dvd.mpr ⟨m * Nat.gcdB κ N, ?_⟩)
      linear_combination hm + m * hbez
    let p₀ : (j : Fin ν) × Fin (towerHeight ν Δ q h (j.1 + 1)) :=
      ⟨⟨r₀ - 1, by omega⟩, ⟨0, towerHeight_pos hq⟩⟩
    refine ⟨step^[k] p₀, Fin.ext ?_⟩
    rw [hstep_iter, show (π p₀).1 = r₀ % N by dsimp [π, p₀]; simp [Nat.sub_add_cancel hr₀_pos],
      Nat.mod_add_mod, nat_mod_eq_of_modEq y.2 hsum_modEq]
  exact (Fintype.bijective_iff_surjective_and_card π).mpr
    ⟨hsurj, by rw [card_towerDomain hΔν hN_eq, Fintype.card_fin]⟩

/-- No intermediate tower iterate `1 ≤ t < H_j` lands in `{1, ..., ν}` modulo `N`. -/
theorem suspension_firstReturn_not_mem_mod {N κ ν Δ q h : ℕ} (hν : 0 < ν) (hΔ : 0 < Δ)
    (hq : 0 < q) (hΔν : Δ ≤ ν) (hνN : ν ≤ N)
    (hqκ : ((q * κ : ℕ) : ℤ) ≡ (Δ : ℤ) [ZMOD N])
    (hhκ : ((h * κ : ℕ) : ℤ) ≡ -(ν : ℤ) [ZMOD N])
    (hN_eq : q * ν + h * Δ = N) (hgcd : Nat.gcd Δ ν = Nat.gcd κ N)
    (j : Fin ν) {t : ℕ} (ht1 : 1 ≤ t) (htH : t < towerHeight ν Δ q h (j.1 + 1))
    {m : ℕ} (hm1 : 1 ≤ m) (hmν : m ≤ ν) : ((j.1 + 1) + t * κ) % N ≠ m % N := by
  intro heq
  have hpi : suspensionMap N κ ν Δ q h (lt_of_lt_of_le hν hνN) ⟨j, ⟨t, htH⟩⟩ =
      suspensionMap N κ ν Δ q h (lt_of_lt_of_le hν hνN)
        ⟨⟨m - 1, by omega⟩, ⟨0, towerHeight_pos hq⟩⟩ := by
    ext; simpa [Nat.sub_add_cancel hm1] using heq
  have hsig := Sigma.ext_iff.mp
    ((suspensionMap_bijective hν hΔ hq hΔν hνN hqκ hhκ hN_eq hgcd).injective hpi)
  have hval_eq : ∀ {a b : ℕ} {x : Fin a} {y : Fin b}, a = b → HEq x y → x.1 = y.1 := by
    rintro a _ x y rfl hEq; simp [eq_of_heq hEq]
  have ht0 : t = 0 :=
    hval_eq (congrArg (fun x : Fin ν ↦ towerHeight ν Δ q h (x.1 + 1)) hsig.1) hsig.2; omega

/-- First-return characterization: intermediate iterates stay outside `Finset.Icc 1 ν`. -/
theorem suspension_firstReturn_not_mem {N κ ν Δ q h : ℕ} (hν : 0 < ν) (hΔ : 0 < Δ)
    (hq : 0 < q) (hΔν : Δ ≤ ν) (hνN : ν ≤ N)
    (hqκ : ((q * κ : ℕ) : ℤ) ≡ (Δ : ℤ) [ZMOD N])
    (hhκ : ((h * κ : ℕ) : ℤ) ≡ -(ν : ℤ) [ZMOD N])
    (hN_eq : q * ν + h * Δ = N) (hgcd : Nat.gcd Δ ν = Nat.gcd κ N)
    (j : Fin ν) {t : ℕ} (ht1 : 1 ≤ t) (htH : t < towerHeight ν Δ q h (j.1 + 1)) :
    ((j.1 + 1) + t * κ) % N ∉ Finset.Icc 1 ν := by
  intro hmem; rw [Finset.mem_Icc] at hmem
  exact suspension_firstReturn_not_mem_mod hν hΔ hq hΔν hνN hqκ hhκ hN_eq hgcd j ht1 htH
    hmem.1 hmem.2 (Nat.mod_eq_of_lt (Nat.mod_lt _ (lt_of_lt_of_le hν hνN))).symm

/-! ### Tower Data from Consecutive Records -/

/-- Consecutive records verify all hypotheses of `suspensionMap_bijective`. -/
theorem tower_data_of_consecutive_record {N κ h h' : ℕ} (hκ1 : 1 ≤ κ) (hκN : κ < N)
    (hcons : ConsecutiveRecord N κ h h') :
    let b := recordMultiplier N κ h; let b' := recordMultiplier N κ h'
    let ν := recordDeficit N κ h; let ν' := recordDeficit N κ h'
    let q := h' - h; let p := b' - b; let Δ := ν - ν'
    0 < ν ∧ 0 < Δ ∧ 0 < q ∧ Δ ≤ ν ∧ ν ≤ N ∧
    (q : ℤ) * (κ : ℤ) - (p : ℤ) * (N : ℤ) = (Δ : ℤ) ∧
    (h : ℤ) * (κ : ℤ) - (b : ℤ) * (N : ℤ) = -(ν : ℤ) ∧
    ((q * κ : ℕ) : ℤ) ≡ (Δ : ℤ) [ZMOD N] ∧ ((h * κ : ℕ) : ℤ) ≡ -(ν : ℤ) [ZMOD N] ∧
    q * ν + h * Δ = N ∧ Nat.gcd Δ ν = Nat.gcd κ N := by
  have hN : 0 < N := by omega
  have hrb := record_basis hκ1 hκN hcons; dsimp only at hrb
  rcases hrb with ⟨_, hq_pos, hΔ_pos, hΔ_lt, _, _, hlinU, hlinV, hqν, hgcd, _⟩
  rw [linForm_def] at hlinU hlinV
  refine ⟨recordDeficit_pos hN, hΔ_pos, hq_pos, hΔ_lt.le, recordDeficit_le N κ h,
    hlinU, hlinV, ?_, ?_, hqν, by rw [hgcd, Nat.gcd_comm]⟩
  exacts [Int.modEq_iff_dvd.mpr ⟨-(recordMultiplier N κ h' - recordMultiplier N κ h : ℕ),
    by push_cast; linarith⟩,
    Int.modEq_iff_dvd.mpr ⟨-(recordMultiplier N κ h : ℕ), by push_cast; linarith⟩]

/-- Specialization of `suspensionMap_bijective` to consecutive records. -/
theorem suspensionMap_bijective_of_consecutiveRecord {N κ h h' : ℕ} (hκ1 : 1 ≤ κ) (hκN : κ < N)
    (hcons : ConsecutiveRecord N κ h h') :
    let ν := recordDeficit N κ h; let Δ := ν - recordDeficit N κ h'; let q := h' - h
    Function.Bijective (suspensionMap N κ ν Δ q h (by omega)) := by
  rcases tower_data_of_consecutive_record hκ1 hκN hcons with
    ⟨hν, hΔ, hq, hΔν, hνN, _, _, hqκ, hhκ, hqν, hgcd⟩
  exact suspensionMap_bijective hν hΔ hq hΔν hνN hqκ hhκ hqν hgcd

/-- In the tower over `ν = recordDeficit N κ h`, step `h` reaches residue `0` modulo `N`. -/
theorem suspension_base_deficit_step_eq_zero {N κ h : ℕ} (hN : 0 < N)
    (hh : IsRecordTime N κ h) : (recordDeficit N κ h + h * κ) % N = 0 := by
  have hlin := linForm_recordVec_eq_neg_deficit hN hh; rw [linForm_def] at hlin
  rw [← Int.ofNat_inj, Int.natCast_emod, Nat.cast_zero,
    show ((recordDeficit N κ h + h * κ : ℕ) : ℤ) = (recordMultiplier N κ h : ℤ) * (N : ℤ) by
      push_cast; linarith, Int.mul_emod_left]

/-! ### Farey Neighbor Criterion -/

/-- Rational Cauchy--Haros criterion on `Rat.fareyFinset N`. -/
theorem isConsecutiveFarey_iff_det_and_den_sum_rat {N : ℕ} {f g : ℚ}
    (hf : f ∈ Rat.fareyFinset N) (hg : g ∈ Rat.fareyFinset N) :
    Rat.IsConsecutiveFarey N f g ↔
      g.num * (f.den : ℤ) - f.num * (g.den : ℤ) = 1 ∧ N < f.den + g.den := by
  rw [Rat.isConsecutiveFarey_iff_areFareyNeighbors, Rat.areFareyNeighbors_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hf, hg, h⟩⟩

/-- Reduced-integer Farey criterion: for reduced `p / q, r / s ∈ Rat.fareyFinset N`,
`Rat.IsConsecutiveFarey N (p / q) (r / s) ↔ r * q - p * s = 1 ∧ N < q + s`. -/
theorem isConsecutiveFarey_iff_det_and_den_sum {N : ℕ} {p r : ℤ} {q s : ℕ}
    (hq : 0 < q) (hs : 0 < s) (hpq : IsCoprime p (q : ℤ)) (hrs : IsCoprime r (s : ℤ))
    (hf : (p : ℚ) / (q : ℚ) ∈ Rat.fareyFinset N)
    (hg : (r : ℚ) / (s : ℚ) ∈ Rat.fareyFinset N) :
    Rat.IsConsecutiveFarey N ((p : ℚ) / (q : ℚ)) ((r : ℚ) / (s : ℚ)) ↔
      r * (q : ℤ) - p * (s : ℤ) = 1 ∧ N < q + s := by
  have hqZ : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  have hsZ : (0 : ℤ) < s := Int.natCast_pos.mpr hs
  have hp_num : ((p : ℚ) / (q : ℚ)).num = p := by
    simpa only [Int.cast_natCast] using Rat.num_div_eq_of_isCoprime hqZ hpq
  have hr_num : ((r : ℚ) / (s : ℚ)).num = r := by
    simpa only [Int.cast_natCast] using Rat.num_div_eq_of_isCoprime hsZ hrs
  have hq_den : ((p : ℚ) / (q : ℚ)).den = q := Int.natCast_inj.mp
    (by simpa only [Int.cast_natCast] using Rat.den_div_eq_of_isCoprime hqZ hpq)
  have hs_den : ((r : ℚ) / (s : ℚ)).den = s := Int.natCast_inj.mp
    (by simpa only [Int.cast_natCast] using Rat.den_div_eq_of_isCoprime hsZ hrs)
  rw [isConsecutiveFarey_iff_det_and_den_sum_rat hf hg, hp_num, hr_num, hq_den, hs_den]

/-- Positive-half Farey criterion for `IsConsecutiveFareyPos`. -/
theorem isConsecutiveFareyPos_iff_det_and_den_sum {N : ℕ} {f g : ℚ}
    (hf : f ∈ fareyPos N) (hg : g ∈ fareyPos N) :
    IsConsecutiveFareyPos N f g ↔
      g.num * (f.den : ℤ) - f.num * (g.den : ℤ) = 1 ∧ N < f.den + g.den := by
  rw [mem_fareyPos_iff] at hf hg
  rw [isConsecutiveFareyPos_def, isConsecutiveFarey_iff_det_and_den_sum_rat hf.1 hg.1]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hf.2, hg.2⟩⟩

/-- For `N ≥ 2`, consecutive Farey fractions have distinct denominators. -/
theorem den_ne_of_isConsecutiveFarey {N : ℕ} (hN : 2 ≤ N) {f g : ℚ}
    (h : Rat.IsConsecutiveFarey N f g) : f.den ≠ g.den := by
  intro heq; have hf1 : f.den = 1 := (Nat.coprime_self f.den).mp (heq ▸ h.coprime_den)
  have hg1 : g.den = 1 := heq ▸ hf1; have hsum := h.lt_add_den; omega

/-- For `N ≥ 2`, consecutive elements of `fareyPos N` have distinct denominators. -/
theorem den_ne_of_isConsecutiveFareyPos {N : ℕ} (hN : 2 ≤ N) {f g : ℚ}
    (h : IsConsecutiveFareyPos N f g) : f.den ≠ g.den :=
  den_ne_of_isConsecutiveFarey hN h.1

end Papers.arxiv_2609_26058
