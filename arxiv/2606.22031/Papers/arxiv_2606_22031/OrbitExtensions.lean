module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuasiFejer
public import Papers.arxiv_2606_22031.Connections

import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Global Orbit Extensions, Time-Reversal Symmetry, and Gluing

Extension operators (`reflectLeft`, `reflectRight`, `brakeOrbit`, `entireConnectingOrbit`),
α-limit sets (`alphaLimitSet`), time-reversal symmetries (`IsWeakEulerLagrangeOn.neg_comp`,
`IsCConnection.neg_comp`), and weak Euler–Lagrange gluing across finite contact times for
Section 3.3 of `Piero-Renan_2026_.tex`.

## Main declarations

* `Papers.arxiv_2606_22031.reflectLeft`, `Papers.arxiv_2606_22031.reflectLeftLower`.
* `Papers.arxiv_2606_22031.reflectRight`, `Papers.arxiv_2606_22031.reflectRightUpper`.
* `Papers.arxiv_2606_22031.brakeOrbit`, `Papers.arxiv_2606_22031.entireConnectingOrbit`,
  `Papers.arxiv_2606_22031.alphaLimitSet`.
* `Papers.arxiv_2606_22031.IsWeakEulerLagrangeOn.neg_comp`,
  `Papers.arxiv_2606_22031.IsCConnection.neg_comp`.
* `Papers.arxiv_2606_22031.isWeakEulerLagrangeOn_glue_Ioo`,
  `Papers.arxiv_2606_22031.isWeakEulerLagrangeOn_glue_openInterval`,
  `Papers.arxiv_2606_22031.hasDerivWithinAt_reflectLeft`.

## Source correspondence

* `\label{NewFunction-}`, `\label{p:brake}`: Section 3.3.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_22031

/-! ### Reflected, periodic brake, and unified entire orbit extensions -/

section ExtensionsAndDefinitions

/-- Left time-reflection `q_-(t)` across a finite left contact time `a`. -/
def reflectLeft {E : Type*} (a : ℝ) (q : ℝ → E) (t : ℝ) : E :=
  if t ≤ a then q (2 * a - t) else q t

theorem reflectLeft_def {E : Type*} (a : ℝ) (q : ℝ → E) (t : ℝ) :
    reflectLeft a q t = if t ≤ a then q (2 * a - t) else q t := rfl

theorem reflectLeft_of_le {E : Type*} (a : ℝ) (q : ℝ → E) {t : ℝ} (ht : t ≤ a) :
    reflectLeft a q t = q (2 * a - t) := by
  rw [reflectLeft_def]; simp [ht]

theorem reflectLeft_of_ge {E : Type*} (a : ℝ) (q : ℝ → E) {t : ℝ} (ht : a ≤ t) :
    reflectLeft a q t = q t := by
  by_cases hle : t ≤ a
  · rw [reflectLeft_of_le a q hle, le_antisymm ht hle]; ring_nf
  · rw [reflectLeft_def]; simp [hle]

@[simp]
theorem reflectLeft_self {E : Type*} (a : ℝ) (q : ℝ → E) :
    reflectLeft a q a = q a :=
  reflectLeft_of_ge a q le_rfl

theorem reflectLeft_symm {E : Type*} (a : ℝ) (q : ℝ → E) (t : ℝ) :
    reflectLeft a q (a - t) = reflectLeft a q (a + t) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [reflectLeft_of_le a q (by linarith), reflectLeft_of_ge a q (by linarith)]
    ring_nf
  · rw [reflectLeft_of_ge a q (by linarith), reflectLeft_of_le a q (by linarith)]
    ring_nf

/-- Lower endpoint `2a - ω` of the reflected interval `(2a - ω, ω)` for `a : ℝ` and
`ω : EReal`. -/
def reflectLeftLower (a : ℝ) (ω : EReal) : EReal :=
  EReal.rec ⊤ (fun b ↦ ((2 * a - b : ℝ) : EReal)) ⊥ ω

@[simp]
theorem reflectLeftLower_bot (a : ℝ) : reflectLeftLower a ⊥ = ⊤ := rfl

@[simp]
theorem reflectLeftLower_coe (a b : ℝ) :
    reflectLeftLower a (b : EReal) = ((2 * a - b : ℝ) : EReal) := rfl

@[simp]
theorem reflectLeftLower_top (a : ℝ) : reflectLeftLower a ⊤ = ⊥ := rfl

theorem reflectLeftLower_lt {a : ℝ} {ω : EReal} (h : (a : EReal) < ω) :
    reflectLeftLower a ω < (a : EReal) := by
  cases ω using EReal.rec with
  | bot => exact absurd h not_lt_bot
  | coe b =>
    rw [reflectLeftLower_coe, EReal.coe_lt_coe_iff]
    linarith [EReal.coe_lt_coe_iff.1 h]
  | top => simp

/-- Right time-reflection `q_+(t)` across a finite right contact time `b`. -/
def reflectRight {E : Type*} (b : ℝ) (q : ℝ → E) (t : ℝ) : E :=
  if t ≤ b then q t else q (2 * b - t)

theorem reflectRight_def {E : Type*} (b : ℝ) (q : ℝ → E) (t : ℝ) :
    reflectRight b q t = if t ≤ b then q t else q (2 * b - t) := rfl

theorem reflectRight_of_le {E : Type*} (b : ℝ) (q : ℝ → E) {t : ℝ} (ht : t ≤ b) :
    reflectRight b q t = q t := by
  rw [reflectRight_def]; simp [ht]

theorem reflectRight_of_ge {E : Type*} (b : ℝ) (q : ℝ → E) {t : ℝ} (ht : b ≤ t) :
    reflectRight b q t = q (2 * b - t) := by
  by_cases hle : t ≤ b
  · rw [reflectRight_of_le b q hle, le_antisymm ht hle]; ring_nf
  · rw [reflectRight_def]; simp [hle]

@[simp]
theorem reflectRight_self {E : Type*} (b : ℝ) (q : ℝ → E) :
    reflectRight b q b = q b :=
  reflectRight_of_le b q le_rfl

theorem reflectRight_eq_reflectLeft_neg {E : Type*} (b : ℝ) (q : ℝ → E) (t : ℝ) :
    reflectRight b q t = reflectLeft (-b) (fun u ↦ q (-u)) (-t) := by
  rcases le_or_gt t b with ht | ht
  · rw [reflectRight_of_le b q ht, reflectLeft_of_ge (-b) _ (by linarith), neg_neg]
  · rw [reflectRight_of_ge b q ht.le, reflectLeft_of_le (-b) _ (by linarith)]
    ring_nf

theorem reflectRight_symm {E : Type*} (b : ℝ) (q : ℝ → E) (t : ℝ) :
    reflectRight b q (b - t) = reflectRight b q (b + t) := by
  simp only [reflectRight_eq_reflectLeft_neg]
  rw [show -(b - t) = -b - (-t) by ring, show -(b + t) = -b + (-t) by ring]
  exact reflectLeft_symm (-b) (fun u ↦ q (-u)) (-t)

/-- Upper endpoint `2b - α` of the reflected interval `(α, 2b - α)` for `α : EReal` and
`b : ℝ`. -/
def reflectRightUpper (α : EReal) (b : ℝ) : EReal :=
  EReal.rec ⊤ (fun a ↦ ((2 * b - a : ℝ) : EReal)) ⊥ α

@[simp]
theorem reflectRightUpper_bot (b : ℝ) : reflectRightUpper ⊥ b = ⊤ := rfl

@[simp]
theorem reflectRightUpper_coe (a b : ℝ) :
    reflectRightUpper (a : EReal) b = ((2 * b - a : ℝ) : EReal) := rfl

@[simp]
theorem reflectRightUpper_top (b : ℝ) : reflectRightUpper ⊤ b = ⊥ := rfl

theorem reflectRightUpper_eq_neg_reflectLeftLower (α : EReal) (b : ℝ) :
    reflectRightUpper α b = -reflectLeftLower (-b) (-α) := by
  cases α using EReal.rec with
  | bot => simp
  | coe a =>
    rw [reflectRightUpper_coe, ← EReal.coe_neg a, reflectLeftLower_coe, ← EReal.coe_neg]
    congr 1; ring
  | top => simp

/-- Periodic symmetric continuation of a `c`-connection with finite contact times `a < b` of
period `T = 2 * (b - a)`. -/
def brakeOrbit {E : Type*} (a b : ℝ) (q : ℝ → E) (t : ℝ) : E :=
  let T := 2 * (b - a)
  let u := Int.fract ((t - a) / T)
  q (a + min u (1 - u) * T)

theorem brakeOrbit_def {E : Type*} (a b : ℝ) (q : ℝ → E) (t : ℝ) :
    brakeOrbit a b q t = q (a + min (Int.fract ((t - a) / (2 * (b - a))))
      (1 - Int.fract ((t - a) / (2 * (b - a)))) * (2 * (b - a))) := rfl

theorem brakeOrbit_periodic {E : Type*} (a b : ℝ) (q : ℝ → E) :
    Function.Periodic (brakeOrbit a b q) (2 * (b - a)) := by
  intro t
  by_cases hT : 2 * (b - a) = 0
  · simp [brakeOrbit_def, hT]
  · have harg : (t + 2 * (b - a) - a) / (2 * (b - a)) = (t - a) / (2 * (b - a)) + 1 := by
      have hba : b - a ≠ 0 := fun h ↦ hT (by linarith)
      field_simp [hT, hba]; ring
    simp only [brakeOrbit_def, harg, Int.fract_add_one]

theorem brakeOrbit_add_zsmul {E : Type*} (a b : ℝ) (q : ℝ → E) (t : ℝ) (k : ℤ) :
    brakeOrbit a b q (t + (k : ℝ) * (2 * (b - a))) = brakeOrbit a b q t := by
  simpa [zsmul_eq_mul, add_comm] using (brakeOrbit_periodic a b q).int_mul k t

theorem brakeOrbit_eq_on_Icc {E : Type*} {a b : ℝ} (hab : a < b) (q : ℝ → E)
    {t : ℝ} (ht : t ∈ Icc a b) : brakeOrbit a b q t = q t := by
  have hT_pos : 0 < 2 * (b - a) := by linarith
  let u := (t - a) / (2 * (b - a))
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 ht.1) hT_pos.le
  have hu_half : u ≤ 1 / 2 := by rw [div_le_iff₀ hT_pos]; linarith [ht.2]
  have hu_lt : u < 1 := hu_half.trans_lt (by norm_num)
  have hfract : Int.fract u = u := Int.fract_eq_self.2 ⟨hu0, hu_lt⟩
  have hmin : min u (1 - u) = u := min_eq_left (by linarith)
  dsimp only [brakeOrbit]
  rw [show Int.fract ((t - a) / (2 * (b - a))) = u from hfract, hmin]
  congr 1; dsimp [u]; field_simp [hT_pos.ne']; ring

theorem brakeOrbit_eq_reflectRight_on_Icc {E : Type*} {a b : ℝ} (hab : a < b) (q : ℝ → E)
    {t : ℝ} (ht : t ∈ Icc a (2 * b - a)) : brakeOrbit a b q t = reflectRight b q t := by
  rcases le_or_gt t b with htb | htb
  · rw [brakeOrbit_eq_on_Icc hab q ⟨ht.1, htb⟩, reflectRight_of_le b q htb]
  · rw [reflectRight_of_ge b q htb.le]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hper := brakeOrbit_periodic a b q a
      have ha_eq : brakeOrbit a b q a = q a := brakeOrbit_eq_on_Icc hab q ⟨le_rfl, hab.le⟩
      rw [show a + 2 * (b - a) = 2 * b - a by ring] at hper
      rw [hper, ha_eq]; congr 1; ring
    · have hT_pos : 0 < 2 * (b - a) := by linarith
      let u := (t - a) / (2 * (b - a))
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 ht.1) hT_pos.le
      have hu_half : 1 / 2 < u := by rw [lt_div_iff₀ hT_pos]; linarith
      have hu_lt : u < 1 := by rw [div_lt_one hT_pos]; linarith
      have hfract : Int.fract u = u := Int.fract_eq_self.2 ⟨hu0, hu_lt⟩
      have hmin : min u (1 - u) = 1 - u := min_eq_right (by linarith)
      dsimp only [brakeOrbit]
      rw [show Int.fract ((t - a) / (2 * (b - a))) = u from hfract, hmin]
      congr 1; dsimp [u]; field_simp [hT_pos.ne']; ring

theorem brakeOrbit_symm_left {E : Type*} {a b : ℝ} (_hab : a < b) (q : ℝ → E) (t : ℝ) :
    brakeOrbit a b q (a - t) = brakeOrbit a b q (a + t) := by
  let x := t / (2 * (b - a))
  have hx1 : (a + t - a) / (2 * (b - a)) = x := by simp [x]
  have hx2 : (a - t - a) / (2 * (b - a)) = -x := by
    rw [show a - t - a = -t by ring, neg_div]
  dsimp only [brakeOrbit]
  rw [hx1, hx2]
  by_cases h0 : Int.fract x = 0
  · obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 h0
    have hneg0 : Int.fract (-x) = 0 := Int.fract_eq_zero_iff.2 ⟨-n, by push_cast; linarith⟩
    rw [h0, hneg0]
  · have hneg : Int.fract (-x) = 1 - Int.fract x := Int.fract_neg h0
    rw [hneg, sub_sub_cancel, min_comm]

theorem brakeOrbit_symm_right {E : Type*} {a b : ℝ} (hab : a < b) (q : ℝ → E) (t : ℝ) :
    brakeOrbit a b q (b - t) = brakeOrbit a b q (b + t) := by
  have h1 : b + t = (a - (b - a - t)) + 2 * (b - a) := by ring
  have h2 : a + (b - a - t) = b - t := by ring
  rw [h1, brakeOrbit_periodic a b q, brakeOrbit_symm_left hab q, h2]

theorem brakeOrbit_eq_reflectLeft_on_Icc {E : Type*} {a b : ℝ} (hab : a < b) (q : ℝ → E)
    {t : ℝ} (ht : t ∈ Icc (2 * a - b) b) : brakeOrbit a b q t = reflectLeft a q t := by
  rcases le_or_gt t a with hta | hta
  · rw [reflectLeft_of_le a q hta]
    have hsym : brakeOrbit a b q t = brakeOrbit a b q (2 * a - t) := by
      simpa [sub_sub_cancel, show a + (a - t) = 2 * a - t by ring] using
        brakeOrbit_symm_left hab q (a - t)
    rw [hsym]
    exact brakeOrbit_eq_on_Icc hab q
      ⟨show a ≤ 2 * a - t by linarith, show 2 * a - t ≤ b by
        have ht1 : 2 * a - b ≤ t := ht.1; linarith⟩
  · rw [reflectLeft_of_ge a q hta.le]
    exact brakeOrbit_eq_on_Icc hab q ⟨hta.le, ht.2⟩

theorem brakeOrbit_eq_reflectLeft_on_Ioo {E : Type*} {a b : ℝ} (hab : a < b) (q : ℝ → E)
    {t : ℝ} (ht : t ∈ Ioo (2 * a - b) b) : brakeOrbit a b q t = reflectLeft a q t :=
  brakeOrbit_eq_reflectLeft_on_Icc hab q (Ioo_subset_Icc_self ht)

theorem brakeOrbit_neg_comp {E : Type*} {a b : ℝ} (hab : a < b) (q : ℝ → E) (t : ℝ) :
    brakeOrbit (-b) (-a) (fun u ↦ q (-u)) (-t) = brakeOrbit a b q t := by
  have hT : 0 < 2 * (b - a) := by linarith
  let k : ℤ := ⌊(t - a) / (2 * (b - a))⌋
  let t₀ : ℝ := t - (k : ℝ) * (2 * (b - a))
  have ht₀_lo : a ≤ t₀ := by
    dsimp [t₀, k]
    linarith [(le_div_iff₀ hT).1 (Int.floor_le ((t - a) / (2 * (b - a))))]
  have ht₀_hi : t₀ < 2 * b - a := by
    dsimp [t₀, k]
    linarith [(div_lt_iff₀ hT).1 (Int.lt_floor_add_one ((t - a) / (2 * (b - a))))]
  have hper1 : brakeOrbit a b q t = brakeOrbit a b q t₀ := by
    rw [show t = t₀ + (k : ℝ) * (2 * (b - a)) by dsimp [t₀]; ring]
    exact brakeOrbit_add_zsmul a b q t₀ k
  have hper2 : brakeOrbit (-b) (-a) (fun u ↦ q (-u)) (-t) =
      brakeOrbit (-b) (-a) (fun u ↦ q (-u)) (-t₀) := by
    rw [show -t = -t₀ + ((-k : ℤ) : ℝ) * (2 * (-a - -b)) by dsimp [t₀]; push_cast; ring]
    exact brakeOrbit_add_zsmul (-b) (-a) _ (-t₀) (-k)
  rw [hper1, hper2]
  have hba : -b < -a := neg_lt_neg hab
  rcases le_or_gt t₀ b with htb | htb
  · rw [brakeOrbit_eq_on_Icc hab q ⟨ht₀_lo, htb⟩,
      brakeOrbit_eq_on_Icc hba (fun u ↦ q (-u)) ⟨by linarith, by linarith⟩, neg_neg]
  · let s : ℝ := t₀ - b
    have hs_mem : b - s ∈ Icc a b := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    rw [show t₀ = b + s by dsimp [s]; ring, ← brakeOrbit_symm_right hab q s,
      brakeOrbit_eq_on_Icc hab q hs_mem, show -(b + s) = -b - s by ring,
      brakeOrbit_symm_left hba (fun u ↦ q (-u)) s,
      brakeOrbit_eq_on_Icc hba (fun u ↦ q (-u)) ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩]
    congr 1; dsimp [s]; ring

theorem range_brakeOrbit {E : Type*} {a b : ℝ} (hab : a < b) (q : ℝ → E) :
    Set.range (brakeOrbit a b q) = q '' Icc a b := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    let u := Int.fract ((t - a) / (2 * (b - a)))
    have hu0 : 0 ≤ u := Int.fract_nonneg _
    have hu1 : u < 1 := Int.fract_lt_one _
    have hmin_ge : 0 ≤ min u (1 - u) := le_min hu0 (by linarith)
    have hmin_le : min u (1 - u) ≤ 1 / 2 := by
      rcases le_total u (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    refine ⟨a + min u (1 - u) * (2 * (b - a)), ⟨?_, ?_⟩, rfl⟩
    · nlinarith [show 0 < 2 * (b - a) by linarith]
    · nlinarith [show 0 < 2 * (b - a) by linarith]
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, brakeOrbit_eq_on_Icc hab q ht⟩

theorem range_reflectLeft {E : Type*} (a : ℝ) (q : ℝ → E) :
    Set.range (reflectLeft a q) = q '' Ici a := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t a with ht | ht
    · exact ⟨2 * a - t, show a ≤ 2 * a - t by linarith, (reflectLeft_of_le a q ht).symm⟩
    · exact ⟨t, ht.le, (reflectLeft_of_ge a q ht.le).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, reflectLeft_of_ge a q ht⟩

theorem range_reflectRight {E : Type*} (b : ℝ) (q : ℝ → E) :
    Set.range (reflectRight b q) = q '' Iic b := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t b with ht | ht
    · exact ⟨t, ht, (reflectRight_of_le b q ht).symm⟩
    · exact ⟨2 * b - t, show 2 * b - t ≤ b by linarith, (reflectRight_of_ge b q ht.le).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, reflectRight_of_le b q ht⟩

/-- Unified entire continuation `q_c : ℝ → E` of a `c`-connection `q` on `(α, ω)`:
identity on `(⊥, ⊤)`, left reflection `reflectLeft a q` on `(a, ⊤)`, right reflection
`reflectRight b q` on `(⊥, b)`, and periodic brake continuation `brakeOrbit a b q` on `(a, b)`.
-/
def entireConnectingOrbit {E : Type*} (α ω : EReal) (q : ℝ → E) : ℝ → E :=
  EReal.rec
    (EReal.rec q (fun b ↦ reflectRight b q) q ω)
    (fun a ↦ EReal.rec q (fun b ↦ brakeOrbit a b q) (reflectLeft a q) ω)
    q α

@[simp]
theorem entireConnectingOrbit_bot_top {E : Type*} (q : ℝ → E) :
    entireConnectingOrbit (⊥ : EReal) (⊤ : EReal) q = q := rfl

@[simp]
theorem entireConnectingOrbit_coe_top {E : Type*} (a : ℝ) (q : ℝ → E) :
    entireConnectingOrbit (a : EReal) ⊤ q = reflectLeft a q := rfl

@[simp]
theorem entireConnectingOrbit_bot_coe {E : Type*} (b : ℝ) (q : ℝ → E) :
    entireConnectingOrbit ⊥ (b : EReal) q = reflectRight b q := rfl

@[simp]
theorem entireConnectingOrbit_coe_coe {E : Type*} (a b : ℝ) (q : ℝ → E) :
    entireConnectingOrbit (a : EReal) (b : EReal) q = brakeOrbit a b q := rfl

theorem entireConnectingOrbit_eq_on_closedInterval {E : Type*} {α ω : EReal} (h : α < ω)
    (q : ℝ → E) {t : ℝ} (ht : t ∈ closedInterval α ω) :
    entireConnectingOrbit α ω q t = q t := by
  cases α using EReal.rec with
  | top => exact absurd h not_top_lt
  | bot =>
    cases ω using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | top => simp
    | coe b =>
      rw [closedInterval_bot_coe] at ht
      exact reflectRight_of_le b q ht
  | coe a =>
    cases ω using EReal.rec with
    | bot => exact absurd h not_lt_bot
    | top =>
      rw [closedInterval_coe_top] at ht
      exact reflectLeft_of_ge a q ht
    | coe b =>
      rw [closedInterval_coe_coe] at ht
      exact brakeOrbit_eq_on_Icc (EReal.coe_lt_coe_iff.1 h) q ht

theorem range_entireConnectingOrbit {E : Type*} {α ω : EReal} (h : α < ω) (q : ℝ → E) :
    Set.range (entireConnectingOrbit α ω q) = q '' closedInterval α ω := by
  cases α using EReal.rec with
  | top => exact absurd h not_top_lt
  | bot =>
    cases ω using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | top => simp
    | coe b => simp [range_reflectRight]
  | coe a =>
    cases ω using EReal.rec with
    | bot => exact absurd h not_lt_bot
    | top => simp [range_reflectLeft]
    | coe b => simp [range_brakeOrbit (EReal.coe_lt_coe_iff.1 h) q]

theorem entireConnectingOrbit_neg_comp {E : Type*} {α ω : EReal} (h : α < ω) (q : ℝ → E)
    (t : ℝ) :
    entireConnectingOrbit (-ω) (-α) (fun u ↦ q (-u)) (-t) =
      entireConnectingOrbit α ω q t := by
  cases α using EReal.rec with
  | top => exact absurd h not_top_lt
  | bot =>
    cases ω using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | top => simp
    | coe b =>
      rw [entireConnectingOrbit_bot_coe, show -(b : EReal) = ((-b : ℝ) : EReal) from rfl,
        show -(⊥ : EReal) = ⊤ from rfl, entireConnectingOrbit_coe_top]
      exact (reflectRight_eq_reflectLeft_neg b q t).symm
  | coe a =>
    cases ω using EReal.rec with
    | bot => exact absurd h not_lt_bot
    | top =>
      rw [entireConnectingOrbit_coe_top, show -(⊤ : EReal) = ⊥ from rfl,
        show -(a : EReal) = ((-a : ℝ) : EReal) from rfl, entireConnectingOrbit_bot_coe]
      have h1 := reflectRight_eq_reflectLeft_neg (-a) (fun u ↦ q (-u)) (-t)
      simp only [neg_neg] at h1
      exact h1
    | coe b =>
      exact brakeOrbit_neg_comp (EReal.coe_lt_coe_iff.1 h) q t

/-- The α-limit set of a curve `γ : ℝ → X`, defined via time-reversal in `ODE.omegaLimitSet`. -/
def alphaLimitSet {X : Type*} [TopologicalSpace X] (γ : ℝ → X) : Set X :=
  ODE.omegaLimitSet (fun t ↦ γ (-t))

theorem alphaLimitSet_def {X : Type*} [TopologicalSpace X] (γ : ℝ → X) :
    alphaLimitSet γ = ODE.omegaLimitSet (fun t ↦ γ (-t)) := rfl

@[simp, grind =]
theorem mem_alphaLimitSet_iff {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {x : X} :
    x ∈ alphaLimitSet γ ↔ x ∈ ODE.omegaLimitSet (fun t ↦ γ (-t)) := Iff.rfl

theorem isClosed_alphaLimitSet {X : Type*} [TopologicalSpace X] (γ : ℝ → X) :
    IsClosed (alphaLimitSet γ) :=
  ODE.isClosed_omegaLimitSet _

theorem mem_alphaLimitSet_iff_exists_seq {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {γ : ℝ → X} {x : X} :
    x ∈ alphaLimitSet γ ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atBot ∧ Tendsto (γ ∘ t) atTop (𝓝 x) := by
  rw [mem_alphaLimitSet_iff, ODE.mem_omegaLimitSet_iff_exists_seq]
  refine ⟨fun ⟨s, hs, hlim⟩ ↦ ⟨fun k ↦ -s k, tendsto_neg_atTop_atBot.comp hs, by
      simpa [Function.comp_def] using hlim⟩,
    fun ⟨t, ht, hlim⟩ ↦ ⟨fun k ↦ -t k, tendsto_neg_atBot_atTop.comp ht, by
      simpa [Function.comp_def] using hlim⟩⟩

private lemma image_neg_Ici {X : Type*} (γ : ℝ → X) (t₀ : ℝ) :
    (fun t ↦ γ (-t)) '' Ici t₀ = γ '' Iic (-t₀) := by
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t₀ ≤ t := ht
    exact ⟨-t, show -t ≤ -t₀ by linarith, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ≤ -t₀ := ht
    exact ⟨-t, show t₀ ≤ -t by linarith, by simp⟩

theorem nonempty_alphaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hbdd : Bornology.IsBounded (γ '' Iic (-t₀))) :
    (alphaLimitSet γ).Nonempty :=
  ODE.nonempty_omegaLimitSet_of_isBounded ((image_neg_Ici γ t₀).symm ▸ hbdd)

theorem isCompact_alphaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hbdd : Bornology.IsBounded (γ '' Iic (-t₀))) :
    IsCompact (alphaLimitSet γ) :=
  ODE.isCompact_omegaLimitSet_of_isBounded ((image_neg_Ici γ t₀).symm ▸ hbdd)

theorem isConnected_alphaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hcont : ContinuousOn γ (Iic (-t₀)))
    (hbdd : Bornology.IsBounded (γ '' Iic (-t₀))) :
    IsConnected (alphaLimitSet γ) :=
  ODE.isConnected_omegaLimitSet_of_isBounded
    (hcont.comp continuous_neg.continuousOn fun _ ht ↦ show _ ≤ -t₀ by
      have : t₀ ≤ _ := ht; linarith)
    ((image_neg_Ici γ t₀).symm ▸ hbdd)

theorem tendsto_infDist_alphaLimitSet_zero_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hbdd : Bornology.IsBounded (γ '' Iic (-t₀))) :
    Tendsto (fun t ↦ Metric.infDist (γ t) (alphaLimitSet γ)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun t ↦ Metric.infDist (γ (-t)) (alphaLimitSet γ)) atTop (𝓝 0) :=
    ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded ((image_neg_Ici γ t₀).symm ▸ hbdd)
  exact (h1.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp

end ExtensionsAndDefinitions

/-! ### Time-reversal symmetry and weak Euler–Lagrange gluing -/

section HelpersAndSymmetry

private lemma ereal_neg_lt_neg {x y : EReal} (h : x < y) : -y < -x := by
  cases x using EReal.rec <;> cases y using EReal.rec <;>
    simp [← EReal.coe_neg] at h ⊢
  linarith

private lemma ereal_neg_lt_iff {x y : EReal} : -y < x ↔ -x < y := by
  cases x using EReal.rec <;> cases y using EReal.rec <;>
    simp [← EReal.coe_neg, neg_lt]

private lemma ereal_lt_neg_iff {x y : EReal} : x < -y ↔ y < -x := by
  cases x using EReal.rec <;> cases y using EReal.rec <;>
    simp [← EReal.coe_neg, lt_neg]

private lemma ereal_neg_le_iff {x y : EReal} : -y ≤ x ↔ -x ≤ y := by
  cases x using EReal.rec <;> cases y using EReal.rec <;>
    simp [← EReal.coe_neg, neg_le]

private lemma ereal_le_neg_iff {x y : EReal} : x ≤ -y ↔ y ≤ -x := by
  cases x using EReal.rec <;> cases y using EReal.rec <;>
    simp [← EReal.coe_neg, le_neg]

theorem mem_openInterval_neg_iff {α ω : EReal} {t : ℝ} :
    t ∈ openInterval (-ω) (-α) ↔ -t ∈ openInterval α ω := by
  simp only [mem_openInterval_iff, EReal.coe_neg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨ereal_lt_neg_iff.1 h2, ereal_neg_lt_iff.1 h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨ereal_neg_lt_iff.2 h2, ereal_lt_neg_iff.2 h1⟩⟩

theorem mem_closedInterval_neg_iff {α ω : EReal} {t : ℝ} :
    t ∈ closedInterval (-ω) (-α) ↔ -t ∈ closedInterval α ω := by
  simp only [mem_closedInterval_iff, EReal.coe_neg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨ereal_le_neg_iff.1 h2, ereal_neg_le_iff.1 h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨ereal_neg_le_iff.2 h2, ereal_le_neg_iff.2 h1⟩⟩

theorem tendsto_neg_rightAt_neg (ω : EReal) :
    Tendsto Neg.neg (rightAt (-ω)) (leftAt ω) := by
  cases ω using EReal.rec with
  | bot => simp
  | coe b =>
    rw [show -(b : EReal) = ((-b : ℝ) : EReal) from rfl, rightAt_coe, leftAt_coe]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ by
      have ht' : -b < t := ht; exact show -t < b by linarith⟩
    simpa using (continuous_neg.continuousWithinAt (s := Ioi (-b)) (x := -b)).tendsto
  | top => simp [tendsto_neg_atBot_atTop]

theorem tendsto_neg_leftAt_neg {α : EReal} (hα : α < ⊤) :
    Tendsto Neg.neg (leftAt (-α)) (rightAt α) := by
  cases α using EReal.rec with
  | bot => simp [tendsto_neg_atTop_atBot]
  | coe a =>
    rw [show -(a : EReal) = ((-a : ℝ) : EReal) from rfl, leftAt_coe, rightAt_coe]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ by
      have ht' : t < -a := ht; exact show a < -t by linarith⟩
    simpa using (continuous_neg.continuousWithinAt (s := Iio (-a)) (x := -a)).tendsto
  | top => exact absurd hα (lt_irrefl _)

theorem tendsto_reflect_rightAt_reflectLeftLower {a : ℝ} {ω : EReal}
    (h : (a : EReal) < ω) :
    Tendsto (fun t : ℝ ↦ 2 * a - t) (rightAt (reflectLeftLower a ω)) (leftAt ω) := by
  cases ω using EReal.rec with
  | bot => exact absurd h not_lt_bot
  | top =>
    rw [reflectLeftLower_top, rightAt_bot, leftAt_top]
    have ht : Tendsto (fun t : ℝ ↦ -t + 2 * a) atBot atTop :=
      tendsto_atTop_add_const_right atBot (2 * a) tendsto_neg_atBot_atTop
    exact ht.congr fun t ↦ by ring
  | coe b =>
    rw [reflectLeftLower_coe, rightAt_coe, leftAt_coe]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ by
      have ht' : 2 * a - b < t := ht; exact show 2 * a - t < b by linarith⟩
    have hc : Continuous (fun t : ℝ ↦ 2 * a - t) := continuous_const.sub continuous_id
    simpa [sub_sub_cancel] using
      (hc.continuousWithinAt (s := Ioi (2 * a - b)) (x := 2 * a - b)).tendsto

/-- Time-reversal invariance of `IsWeakEulerLagrangeOn`. -/
theorem IsWeakEulerLagrangeOn.neg_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ϕ : ℝ → ℝ} {V : E → ℝ} {U : Opens ℝ} {q q' : ℝ → E}
    (h : IsWeakEulerLagrangeOn ϕ V U q q') :
    IsWeakEulerLagrangeOn ϕ V
      ⟨Neg.neg ⁻¹' (U : Set ℝ), continuous_neg.isOpen_preimage _ U.isOpen⟩
      (fun t ↦ q (-t)) (fun t ↦ -q' (-t)) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.neg ℝ
  have he : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hloc : ∀ {w : ℝ → E}, LocallyIntegrableOn w U volume →
      LocallyIntegrableOn (w ∘ e) (e ⁻¹' (U : Set ℝ)) volume := fun hw ↦ by
    rw [MeasureTheory.locallyIntegrableOn_iff
      (e.continuous.isOpen_preimage _ U.isOpen).isLocallyClosed]
    intro k hk hkc
    simpa [e.preimage_image] using (he.integrableOn_comp_preimage e.measurableEmbedding).2
      (hw.integrableOn_compact_subset (image_subset_iff.2 hk) (hkc.image e.continuous))
  have hu : LocallyIntegrableOn (fun t ↦ momentumField ϕ (-q' (-t)))
      (Neg.neg ⁻¹' (U : Set ℝ)) volume := by
    have heq : (fun t ↦ momentumField ϕ (-q' (-t))) = (fun t ↦ -momentumField ϕ (q' (e t))) := by
      ext t; simp [e, momentumField_neg]
    rw [heq]; exact (hloc h.locallyIntegrableOn).neg
  have hu' := hloc h.locallyIntegrableOn_deriv
  refine (TauCeti.hasWeakLineDerivOn_iff hu hu').2 fun φ hφ hφc hφs ↦ ?_
  let ψ : ℝ → ℝ := φ ∘ e.symm
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp contDiff_neg
  have hψ_cs : HasCompactSupport ψ := hφc.comp_homeomorph e.symm
  have hψ_ts : tsupport ψ ⊆ U := by
    rw [tsupport, Function.support_comp_eq_preimage, ← e.symm.preimage_closure]
    intro s hs; simpa [e] using hφs hs
  have hd : ∀ t, lineDeriv ℝ φ t 1 = -lineDeriv ℝ ψ (-t) 1 := fun t ↦ by
    have hf1 : HasFDerivAt φ (fderiv ℝ φ t) (e.symm (-t)) := by
      simpa [e] using ((hφ.differentiable (by simp)) t).hasFDerivAt
    have hf2 : HasFDerivAt e.symm (-ContinuousLinearMap.id ℝ ℝ) (-t) :=
      ((hasDerivAt_neg (-t)).hasFDerivAt).congr_fderiv (by ext; simp)
    rw [((hφ.differentiable (by simp)) t).lineDeriv_eq_fderiv,
      ((hψ_cd.differentiable (by simp)) (-t)).lineDeriv_eq_fderiv, (hf1.comp (-t) hf2).fderiv]
    simp
  have htest := (TauCeti.hasWeakLineDerivOn_iff h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv).1 h ψ hψ_cd hψ_cs hψ_ts
  have hL : (∫ x, lineDeriv ℝ φ x 1 • momentumField ϕ (-q' (-x))) =
      ∫ y, lineDeriv ℝ ψ y 1 • momentumField ϕ (q' y) := by
    have hcongr : (fun x ↦ lineDeriv ℝ φ x 1 • momentumField ϕ (-q' (-x))) =
        fun x ↦ lineDeriv ℝ ψ (e x) 1 • momentumField ϕ (q' (e x)) := by
      ext x; rw [hd x, momentumField_neg, neg_smul_neg]; rfl
    rw [hcongr]
    exact he.integral_comp e.measurableEmbedding
      (fun y ↦ lineDeriv ℝ ψ y 1 • momentumField ϕ (q' y))
  have hR : (∫ x, φ x • gradient V (q (-x))) = ∫ y, ψ y • gradient V (q y) := by
    have hφψ : ∀ x, φ x = ψ (e x) := fun x ↦ by simp [ψ]
    simp_rw [hφψ]; exact he.integral_comp e.measurableEmbedding (fun y ↦ ψ y • gradient V (q y))
  rw [hL, hR, htest]

/-- Time-reversal symmetry of `c`-connections: if `q` is a `c`-connection from `VcMinus` to
`VcPlus` on `(α, ω)`, then `t ↦ q (-t)` is a `c`-connection from `VcPlus` to `VcMinus` on
`(-ω, -α)`. -/
theorem IsCConnection.neg_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {VcMinus VcPlus : Set E}
    {α ω : EReal} {q : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    IsCConnection ϕ V c VcPlus VcMinus (-ω) (-α) (fun t ↦ q (-t)) := by
  refine ⟨ereal_neg_lt_neg hc.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hc.bounded
    exact ⟨M, fun t ht ↦ hM (-t) (mem_openInterval_neg_iff.1 ht)⟩
  · exact hc.contDiffOn_one.comp contDiff_neg.contDiffOn fun _ ht ↦ mem_closedInterval_neg_iff.1 ht
  · exact hc.contDiffOn_two.comp contDiff_neg.contDiffOn fun _ ht ↦ mem_openInterval_neg_iff.1 ht
  · intro t ht
    have ht' := mem_openInterval_neg_iff.1 ht
    have hdiff := ((hc.hasDerivAt_momentumField (-t) ht').scomp t (hasDerivAt_neg t)).neg
    exact (hdiff.congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_def]
        rw [deriv_comp_neg q s, momentumField_neg]; rfl)
  · intro t ht
    have ht' := mem_openInterval_neg_iff.1 ht
    refine ⟨hc.lt_potential (-t) ht', ?_⟩
    simpa [energy_apply, deriv_comp_neg q t] using hc.energy_eq_neg (-t) ht'
  · exact hc.tendsto_infDist_leftAt.comp (tendsto_neg_rightAt_neg ω)
  · exact hc.tendsto_infDist_rightAt.comp (tendsto_neg_leftAt_neg (hc.lt.trans_le le_top))

theorem bounded_on_closedInterval_of_bounded {E : Type*} [NormedAddCommGroup E]
    {α ω : EReal} (hlt : α < ω) {q : ℝ → E} (hq : ContinuousOn q (closedInterval α ω))
    {M : ℝ} (hM : ∀ t ∈ openInterval α ω, ‖q t‖ ≤ M) :
    ∀ t ∈ closedInterval α ω, ‖q t‖ ≤ M := by
  have hcl : closedInterval α ω = closure (openInterval α ω) :=
    (closure_openInterval_eq_closedInterval hlt).symm
  intro t ht
  have ht_cl : t ∈ closure (openInterval α ω) := hcl ▸ ht
  have : (𝓝[openInterval α ω] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ht_cl
  have hcont : ContinuousWithinAt (fun s ↦ ‖q s‖) (openInterval α ω) t :=
    (hq t ht).norm.mono (openInterval_subset_closedInterval α ω)
  exact le_of_tendsto hcont.tendsto (eventually_nhdsWithin_of_forall hM)

theorem isW1PhiCurve_of_contDiff_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ϕ : ℝ → ℝ} (hΦ : IsNFunction (nFunctionOfDensity ϕ))
    {q : ℝ → E} (hq : ContDiff ℝ 1 q) : IsW1PhiCurve ϕ q := by
  have hcd : Continuous (deriv q) := hq.continuous_deriv le_rfl
  exact IsW1PhiCurve.of_memW1PhiLoc hq.continuous (MemW1PhiLoc.of_integral_eq_sub hΦ
    (fun s t ↦ integral_deriv_eq_sub (fun x _ ↦ hq.differentiable one_ne_zero x)
      (hcd.intervalIntegrable s t))
    (fun a b _ ↦ memOrlicz_Ioo_of_continuous hΦ hq.continuous a b)
    (fun a b _ ↦ memOrlicz_Ioo_of_continuous hΦ hcd a b))

private lemma hasDerivAt_integral_on_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {A B : ℝ} (hg : ContinuousOn g (Ioo A B))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo A B) (ht : t ∈ Ioo A B) :
    HasDerivAt (fun x ↦ ∫ s in t₀..x, g s) (g t) t := by
  have hsub : uIcc t₀ t ⊆ Ioo A B := fun s hs ↦ by
    rw [mem_uIcc] at hs
    rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [ht₀.1, ht.1], by linarith [ht₀.2, ht.2]⟩
  exact intervalIntegral.integral_hasDerivAt_right ((hg.mono hsub).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hg.continuousAt (isOpen_Ioo.mem_nhds ht))

private lemma eq_add_integral_from_glue_side {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ : ℝ → ℝ} {V : E → ℝ} {q : ℝ → E}
    {A B a A₀ B₀ m₀ : ℝ} (hm₀ : m₀ ∈ Ioo A B) (ha : a ∈ Ioo A B)
    (hp_cont : ContinuousOn (fun t ↦ momentumField ϕ (deriv q t)) (Ioo A B))
    (hg_cont : ContinuousOn (fun t ↦ gradient V (q t)) (Ioo A B))
    (hU_sub : Ioo A₀ B₀ ⊆ Ioo A B) (hm₀_side : m₀ ∈ Ioo A₀ B₀)
    [NeBot (𝓝[Ioo A₀ B₀] a)] (hlim_side : 𝓝[Ioo A₀ B₀] a ≤ 𝓝 a)
    (hEL_side : IsWeakEulerLagrangeOn ϕ V ⟨Ioo A₀ B₀, isOpen_Ioo⟩ q (deriv q)) :
    ∀ t ∈ Ioo A₀ B₀, momentumField ϕ (deriv q t) =
      momentumField ϕ (deriv q a) + ∫ s in a..t, gradient V (q s) := by
  let p : ℝ → E := fun t ↦ momentumField ϕ (deriv q t)
  obtain ⟨c, hc⟩ := hEL_side.exists_ae_eq_add_integral_gradient hm₀_side
  let P₁ : ℝ → E := fun t ↦ c + ∫ s in m₀..t, gradient V (q s)
  have hP₁_cont : ContinuousOn P₁ (Ioo A B) := fun t ht ↦
    ((hasDerivAt_integral_on_Ioo hg_cont hm₀ ht).continuousAt.const_add c).continuousWithinAt
  have hEq_open : EqOn p P₁ (Ioo A₀ B₀) :=
    Measure.eqOn_open_of_ae_eq hc isOpen_Ioo (hp_cont.mono hU_sub) (hP₁_cont.mono hU_sub)
  have hpa : p a = P₁ a := by
    have hlim_p : Tendsto p (𝓝[Ioo A₀ B₀] a) (𝓝 (p a)) :=
      (hp_cont.continuousAt (isOpen_Ioo.mem_nhds ha)).tendsto.mono_left hlim_side
    have hlim_P₁ : Tendsto P₁ (𝓝[Ioo A₀ B₀] a) (𝓝 (P₁ a)) :=
      (hP₁_cont.continuousAt (isOpen_Ioo.mem_nhds ha)).tendsto.mono_left hlim_side
    exact tendsto_nhds_unique hlim_p
      (hlim_P₁.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hEq_open ht).symm))
  intro t ht
  have hsub_t : uIcc m₀ t ⊆ Ioo A B := fun s hs ↦ by
    rw [mem_uIcc] at hs; have ht' := hU_sub ht
    rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [hm₀.1, ht'.1], by linarith [hm₀.2, ht'.2]⟩
  have hsub_a : uIcc m₀ a ⊆ Ioo A B := fun s hs ↦ by
    rw [mem_uIcc] at hs
    rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [hm₀.1, ha.1], by linarith [hm₀.2, ha.2]⟩
  have hsub_int := intervalIntegral.integral_interval_sub_left
    ((hg_cont.mono hsub_t).intervalIntegrable (μ := volume))
    ((hg_cont.mono hsub_a).intervalIntegrable (μ := volume))
  have hpt := hEq_open ht
  dsimp only [p, P₁] at hpa hpt
  rw [hpt, hpa, ← hsub_int]; abel

/-- Gluing weak Euler–Lagrange equations across an interior point `a ∈ Ioo A B` where
`t ↦ momentumField ϕ (deriv q t)` and `t ↦ gradient V (q t)` are continuous on `(A, B)`. -/
theorem isWeakEulerLagrangeOn_glue_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ : ℝ → ℝ} {V : E → ℝ}
    {q : ℝ → E} {A a B : ℝ} (hAa : A < a) (haB : a < B)
    (hp_cont : ContinuousOn (fun t ↦ momentumField ϕ (deriv q t)) (Ioo A B))
    (hg_cont : ContinuousOn (fun t ↦ gradient V (q t)) (Ioo A B))
    (hL : IsWeakEulerLagrangeOn ϕ V ⟨Ioo A a, isOpen_Ioo⟩ q (deriv q))
    (hR : IsWeakEulerLagrangeOn ϕ V ⟨Ioo a B, isOpen_Ioo⟩ q (deriv q)) :
    IsWeakEulerLagrangeOn ϕ V ⟨Ioo A B, isOpen_Ioo⟩ q (deriv q) := by
  have ha_mem : a ∈ Ioo A B := ⟨hAa, haB⟩
  have hg_loc : LocallyIntegrableOn (fun t ↦ gradient V (q t)) (Ioo A B) volume :=
    hg_cont.locallyIntegrableOn measurableSet_Ioo
  let m₁ : ℝ := (A + a) / 2
  have hm₁_side : m₁ ∈ Ioo A a := ⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩
  have hm₁ : m₁ ∈ Ioo A B := ⟨hm₁_side.1, hm₁_side.2.trans haB⟩
  have : (𝓝[Ioo A a] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_Ioo hAa.ne]; exact ⟨hAa.le, le_rfl⟩)
  have hP_eq_L := eq_add_integral_from_glue_side hm₁ ha_mem hp_cont hg_cont
    (Ioo_subset_Ioo_right haB.le) hm₁_side nhdsWithin_le_nhds hL
  let m₂ : ℝ := (a + B) / 2
  have hm₂_side : m₂ ∈ Ioo a B := ⟨by dsimp [m₂]; linarith, by dsimp [m₂]; linarith⟩
  have hm₂ : m₂ ∈ Ioo A B := ⟨hAa.trans hm₂_side.1, hm₂_side.2⟩
  have : (𝓝[Ioo a B] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_Ioo haB.ne]; exact ⟨le_rfl, haB.le⟩)
  have hP_eq_R := eq_add_integral_from_glue_side hm₂ ha_mem hp_cont hg_cont
    (Ioo_subset_Ioo_left hAa.le) hm₂_side nhdsWithin_le_nhds hR
  have hall : ∀ t ∈ Ioo A B, momentumField ϕ (deriv q t) =
      momentumField ϕ (deriv q a) + ∫ s in a..t, gradient V (q s) := fun t ht ↦ by
    rcases lt_trichotomy t a with hlt | rfl | hgt
    · exact hP_eq_L t ⟨ht.1, hlt⟩
    · simp
    · exact hP_eq_R t ⟨hgt, ht.2⟩
  exact (TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral hg_loc ha_mem).2
    ⟨momentumField ϕ (deriv q a),
      (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hall)⟩

/-- Gluing weak Euler–Lagrange equations across a single interior point `a ∈ openInterval α ω`. -/
theorem isWeakEulerLagrangeOn_glue_openInterval {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ : ℝ → ℝ} {V : E → ℝ}
    {q : ℝ → E} {α ω : EReal} {a : ℝ} (ha : a ∈ openInterval α ω)
    (hp_cont : ContinuousOn (fun t ↦ momentumField ϕ (deriv q t)) (openInterval α ω))
    (hg_cont : ContinuousOn (fun t ↦ gradient V (q t)) (openInterval α ω))
    (hL : IsWeakEulerLagrangeOn ϕ V
      ⟨openInterval α (a : EReal), isOpen_openInterval _ _⟩ q (deriv q))
    (hR : IsWeakEulerLagrangeOn ϕ V
      ⟨openInterval (a : EReal) ω, isOpen_openInterval _ _⟩ q (deriv q)) :
    IsWeakEulerLagrangeOn ϕ V ⟨openInterval α ω, isOpen_openInterval α ω⟩ q (deriv q) := by
  let lo : ℕ → ℝ := fun n ↦
    EReal.rec (a - (n + 1)) (fun A ↦ max A (a - (n + 1))) (a - (n + 1)) α
  let hi : ℕ → ℝ := fun n ↦
    EReal.rec (a + (n + 1)) (fun B ↦ min B (a + (n + 1))) (a + (n + 1)) ω
  have hlo_lt : ∀ n : ℕ, lo n < a := fun n ↦ by
    cases α using EReal.rec with
    | bot => dsimp [lo]; linarith
    | top => exact absurd ha.1 not_top_lt
    | coe A =>
      dsimp [lo]; exact max_lt (EReal.coe_lt_coe_iff.1 ha.1) (by linarith)
  have hhi_gt : ∀ n : ℕ, a < hi n := fun n ↦ by
    cases ω using EReal.rec with
    | bot => exact absurd ha.2 not_lt_bot
    | top => dsimp [hi]; linarith
    | coe B =>
      dsimp [hi]; exact lt_min (EReal.coe_lt_coe_iff.1 ha.2) (by linarith)
  have hsub : ∀ n : ℕ, Ioo (lo n) (hi n) ⊆ openInterval α ω := fun n t ht ↦ by
    constructor
    · cases α using EReal.rec with
      | bot => exact EReal.bot_lt_coe t
      | top => exact absurd ha.1 not_top_lt
      | coe A => exact EReal.coe_lt_coe_iff.2 ((le_max_left A (a - (n + 1))).trans_lt ht.1)
    · cases ω using EReal.rec with
      | bot => exact absurd ha.2 not_lt_bot
      | top => exact EReal.coe_lt_top t
      | coe B => exact EReal.coe_lt_coe_iff.2 (ht.2.trans_le (min_le_left B (a + (n + 1))))
  have hsub_L : ∀ n : ℕ, Ioo (lo n) a ⊆ openInterval α (a : EReal) := fun n t ht ↦
    ⟨(hsub n ⟨ht.1, ht.2.trans (hhi_gt n)⟩).1, EReal.coe_lt_coe_iff.2 ht.2⟩
  have hsub_R : ∀ n : ℕ, Ioo a (hi n) ⊆ openInterval (a : EReal) ω := fun n t ht ↦
    ⟨EReal.coe_lt_coe_iff.2 ht.1, (hsub n ⟨(hlo_lt n).trans ht.1, ht.2⟩).2⟩
  let U : ℕ → Opens ℝ := fun n ↦ ⟨Ioo (lo n) (hi n), isOpen_Ioo⟩
  have hU_sup : (⨆ n, U n) = ⟨openInterval α ω, isOpen_openInterval α ω⟩ := by
    apply SetLike.coe_injective; rw [Opens.coe_iSup]
    refine subset_antisymm (iUnion_subset fun n ↦ hsub n) fun t ht ↦ mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |t - a|
    have habs := abs_lt.1 (hn.trans (lt_add_one _))
    refine ⟨n, ?_, ?_⟩
    · cases α using EReal.rec with
      | bot => dsimp [lo]; linarith
      | top => exact absurd ha.1 not_top_lt
      | coe A => dsimp [lo]; exact max_lt (EReal.coe_lt_coe_iff.1 ht.1) (by linarith)
    · cases ω using EReal.rec with
      | bot => exact absurd ha.2 not_lt_bot
      | top => dsimp [hi]; linarith
      | coe B => dsimp [hi]; exact lt_min (EReal.coe_lt_coe_iff.1 ht.2) (by linarith)
  rw [← hU_sup]
  refine (TauCeti.hasWeakLineDerivOn_iSup_iff U).2 fun n ↦ ?_
  exact isWeakEulerLagrangeOn_glue_Ioo (hlo_lt n) (hhi_gt n)
    (hp_cont.mono (hsub n)) (hg_cont.mono (hsub n))
    (hL.mono (U' := ⟨Ioo (lo n) a, isOpen_Ioo⟩) (hsub_L n))
    (hR.mono (U' := ⟨Ioo a (hi n), isOpen_Ioo⟩) (hsub_R n))

theorem hasDerivWithinAt_reflectLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α ω : EReal} {a : ℝ} (ha : α = (a : EReal)) (hlt : α < ω) {q : ℝ → E}
    (hderiv0 : derivWithin q (closedInterval α ω) a = 0)
    (hdiff : DifferentiableOn ℝ q (closedInterval α ω)) :
    HasDerivAt (reflectLeft a q) 0 a := by
  have hr : HasDerivWithinAt q 0 (closedInterval α ω) a := by
    rw [← hderiv0]
    exact (hdiff a ⟨ha.le, (ha ▸ hlt.le)⟩).hasDerivWithinAt
  have hIci_sub : ∃ b, a < b ∧ Ico a b ⊆ closedInterval α ω := by
    cases ω using EReal.rec with
    | bot => exact absurd (ha ▸ hlt) not_lt_bot
    | top => exact ⟨a + 1, by linarith, fun t ht ↦ by rw [ha, closedInterval_coe_top]; exact ht.1⟩
    | coe b =>
      have hab : a < b := EReal.coe_lt_coe_iff.1 (ha ▸ hlt)
      exact ⟨b, hab, fun t ht ↦ by rw [ha, closedInterval_coe_coe]; exact ⟨ht.1, ht.2.le⟩⟩
  obtain ⟨b, hab, hsub_r⟩ := hIci_sub
  have hr_Ici : HasDerivWithinAt (reflectLeft a q) 0 (Ici a) a := by
    have h1 := ((hr.mono hsub_r).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hab)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t (ht : a ≤ t) ↦ reflectLeft_of_ge a q ht)
      (reflectLeft_self a q)
    exact hasDerivWithinAt_Ioi_iff_Ici.1 (h1.mono Ioi_subset_Ici_self)
  have hl_Iic : HasDerivWithinAt (reflectLeft a q) 0 (Iic a) a := by
    have href : HasDerivWithinAt (fun t : ℝ ↦ 2 * a - t) (-1) (Iic a) a :=
      ((hasDerivWithinAt_const a (Iic a) (2 * a)).sub (hasDerivWithinAt_id a (Iic a))).congr_deriv
        (by ring)
    have hcomp := (hr.mono hsub_r).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hab)
    have hcomp' : HasDerivWithinAt q 0 (Ici a) (2 * a - a) := by
      simpa [show 2 * a - a = a by ring] using hcomp
    have h2 : HasDerivWithinAt (fun t ↦ q (2 * a - t)) ((-1 : ℝ) • (0 : E)) (Iic a) a :=
      hcomp'.scomp a href
        fun t (ht : t ∈ Iic a) ↦ mem_Ici.2 (by simp only [mem_Iic] at ht; linarith)
    rw [smul_zero] at h2
    exact h2.congr (fun t (ht : t ≤ a) ↦ reflectLeft_of_le a q ht) (by
      rw [reflectLeft_self]; congr 1; ring)
  have huni := hl_Iic.union hr_Ici
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at huni

end HelpersAndSymmetry

end Papers.arxiv_2606_22031
