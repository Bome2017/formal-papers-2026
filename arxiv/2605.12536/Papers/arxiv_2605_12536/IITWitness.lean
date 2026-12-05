module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.IITSystems

/-!
# Intended-Domain Non-Vacuity Witness for IIT 3.0 Concepts and Core Complexes

Concrete 3-bit deterministic logic-gate network witness over `Fin 3 → Bool`
(`x' = (x₁ && x₂, x₀ == x₂, x₀ ^^ x₁)`) for Chapter 2 (`IIT.lean` and `IITSystems.lean`) of
`arXiv:2605.12536v1`, establishing joint consistency and nontriviality of `IsValidConceptIn`,
`constellationIn`, `integratedConceptualInfo` ($\Phi$), and `IsCoreComplex` using the canonical
$L^1$ repertoire metric `l1ProbDistMetric`, Hausdorff constellation metric
`constellationHausdorffMetric`, and explicit edge-cutting matrices `cutTransitionMatrix`.

## Main declarations

- `Papers.arxiv_2605_12536.exists_fin_three_constellation_and_coreComplex`:
  existence of a deterministic 3-bit gate network whose constellation at `(false, false, false) →
  (false, true, false)` contains a valid concept `c₀ = ({0, 1}, {2}, {0, 1})` with strictly
  positive $\Phi(\mathrm{univ}) > 0$ and whose full system `Finset.univ` is a core complex
  (`IsCoreComplex`) beating every overlapping proper subsystem (including all 2-element subsystems).

## Source correspondence

Supports Chapter 2 (`2-IIT/2_IIT.tex`, Definitions 2.16–2.21) of `arXiv:2605.12536v1` formalized in
`Papers.arxiv_2605_12536.IIT` and `Papers.arxiv_2605_12536.IITSystems`.

## Formalization notes

None.
-/

public section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

section Chapter2Witness

private abbrev Q := ℕ × ℕ

private def qOk (x : Q) : Prop := 0 < x.2
private noncomputable def qToR (x : Q) : ℝ := (x.1 : ℝ) / (x.2 : ℝ)

private def qZero : Q := (0, 1)
private def qOne : Q := (1, 1)

private def qInvNat (n : ℕ) : Q :=
  if n = 0 then (0, 1) else (1, n)

private def qGcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => qGcdAux fuel b (a % b)

private def qGcd (a b : ℕ) : ℕ := qGcdAux (b + 1) a b

private def qReduce (n d : ℕ) : Q :=
  if d = 0 then (0, 1)
  else if n = 0 then (0, 1)
  else
    let g := qGcd n d
    (n / g, d / g)

private def qAdd (a b : Q) : Q :=
  if a.1 == 0 then b
  else if b.1 == 0 then a
  else if a.2 == b.2 then (a.1 + b.1, a.2)
  else qReduce (a.1 * b.2 + b.1 * a.2) (a.2 * b.2)

private def qMul (a b : Q) : Q :=
  if a.1 == 0 || b.1 == 0 then qZero
  else if a.2 == 1 && a.1 == 1 then b
  else if b.2 == 1 && b.1 == 1 then a
  else qReduce (a.1 * b.1) (a.2 * b.2)

private def qDiv (a b : Q) : Q :=
  if a.1 == 0 || b.1 == 0 then (0, 1)
  else qReduce (a.1 * b.2) (a.2 * b.1)

private def qAbsDiff (a b : Q) : Q :=
  if a.2 == b.2 then
    (if a.1 ≤ b.1 then b.1 - a.1 else a.1 - b.1, a.2)
  else
    let x := a.1 * b.2
    let y := b.1 * a.2
    qReduce (if x ≤ y then y - x else x - y) (a.2 * b.2)

private def qEq (a b : Q) : Bool := a.1 * b.2 == b.1 * a.2
private def qLe (a b : Q) : Bool := decide (a.1 * b.2 ≤ b.1 * a.2)
private def qMin (a b : Q) : Q := if qLe a b then a else b

private def qSum : List Q → Q
  | [] => qZero
  | x :: xs => qAdd x (qSum xs)

private def qMinList : List Q → Q
  | [] => qZero
  | x :: xs => xs.foldl qMin x

private lemma qOk_qZero : qOk qZero := by simp [qOk, qZero]
private lemma qOk_qOne : qOk qOne := by simp [qOk, qOne]

private lemma qToR_qZero : qToR qZero = 0 := by simp [qToR, qZero]
private lemma qToR_qOne : qToR qOne = 1 := by simp [qToR, qOne]

private lemma qOk_qInvNat (n : ℕ) : qOk (qInvNat n) := by
  dsimp [qInvNat, qOk]
  split_ifs with h <;> omega

private lemma qToR_qInvNat (n : ℕ) : qToR (qInvNat n) = (n : ℝ)⁻¹ := by
  dsimp [qInvNat, qToR]
  split_ifs with h <;> simp [h]

private lemma qGcdAux_dvd_and_pos : ∀ (fuel a b : ℕ), b ≤ fuel + 1 → 0 < b →
    qGcdAux (fuel + 1) a b ∣ a ∧ qGcdAux (fuel + 1) a b ∣ b ∧ 0 < qGcdAux (fuel + 1) a b
  | 0, a, b, hbf, hb0 => by
    have hb1 : b = 1 := by omega
    subst hb1
    simp [qGcdAux]
  | fuel + 1, a, b, hbf, hb0 => by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
    change qGcdAux (fuel + 1) (b' + 1) (a % (b' + 1)) ∣ a ∧
      qGcdAux (fuel + 1) (b' + 1) (a % (b' + 1)) ∣ b' + 1 ∧
      0 < qGcdAux (fuel + 1) (b' + 1) (a % (b' + 1))
    by_cases hmod : a % (b' + 1) = 0
    · rw [hmod]
      have hq : qGcdAux (fuel + 1) (b' + 1) 0 = b' + 1 := by cases fuel <;> rfl
      rw [hq]
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, dvd_rfl, hb0⟩
    · have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a hb0
      have hpos : 0 < a % (b' + 1) := Nat.pos_of_ne_zero hmod
      have hle : a % (b' + 1) ≤ fuel + 1 := by omega
      obtain ⟨hd1, hd2, hdp⟩ := qGcdAux_dvd_and_pos fuel (b' + 1) (a % (b' + 1)) hle hpos
      refine ⟨?_, hd1, hdp⟩
      have hdvd := Nat.dvd_add (hd1.mul_right (a / (b' + 1))) hd2
      rwa [Nat.div_add_mod] at hdvd

private lemma qOk_qReduce (n d : ℕ) : qOk (qReduce n d) := by
  dsimp [qReduce, qOk]
  split_ifs with hd hn
  · omega
  · omega
  · have hd0 : 0 < d := Nat.pos_of_ne_zero hd
    dsimp [qGcd]
    obtain ⟨_, hdvd, hg⟩ := qGcdAux_dvd_and_pos d n d (Nat.le_succ d) hd0
    exact Nat.div_pos (Nat.le_of_dvd hd0 hdvd) hg

private lemma qToR_qReduce (n : ℕ) {d : ℕ} (hd : 0 < d) :
    qToR (qReduce n d) = (n : ℝ) / (d : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne'
  dsimp [qReduce, qToR]
  rw [ite_eq_right hd0]
  by_cases hn0 : n = 0
  · rw [ite_eq_left hn0]; simp [hn0]
  · rw [ite_eq_right hn0]
    dsimp [qGcd]
    obtain ⟨hgn, hgd, hg_pos⟩ := qGcdAux_dvd_and_pos d n d (Nat.le_succ d) hd
    set g := qGcdAux (d + 1) n d
    obtain ⟨k, hk⟩ := hgn
    obtain ⟨m, hm⟩ := hgd
    have hn_div : n / g = k := by rw [hk, Nat.mul_div_cancel_left _ hg_pos]
    have hd_div : d / g = m := by rw [hm, Nat.mul_div_cancel_left _ hg_pos]
    rw [hn_div, hd_div, hk, hm]
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hm; omega
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    push_cast; field_simp

private lemma qOk_qAdd {a b : Q} (ha : qOk a) (hb : qOk b) : qOk (qAdd a b) := by
  dsimp [qAdd]; split_ifs <;> first | exact hb | exact ha | exact qOk_qReduce _ _

private lemma qToR_qAdd {a b : Q} (ha : qOk a) (hb : qOk b) :
    qToR (qAdd a b) = qToR a + qToR b := by
  dsimp [qAdd]
  split_ifs with ha0 hb0 hden
  · simp [qToR, beq_iff_eq.mp ha0]
  · simp [qToR, beq_iff_eq.mp hb0]
  · have hdeq : a.2 = b.2 := beq_iff_eq.mp hden
    dsimp [qToR]; rw [hdeq]; push_cast; rw [add_div]
  · rw [qToR_qReduce _ (Nat.mul_pos ha hb)]
    dsimp [qToR]
    have haR : (a.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hbR : (b.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    push_cast; field_simp

private lemma qOk_qMul {a b : Q} (ha : qOk a) (hb : qOk b) : qOk (qMul a b) := by
  dsimp [qMul]
  split_ifs <;> first | exact qOk_qZero | exact hb | exact ha | exact qOk_qReduce _ _

private lemma qToR_qMul {a b : Q} (ha : qOk a) (hb : qOk b) :
    qToR (qMul a b) = qToR a * qToR b := by
  dsimp [qMul]
  split_ifs with h0 ha1 hb1
  · simp only [Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with h | h <;> simp [qToR, qZero, h]
  · simp only [Bool.and_eq_true, beq_iff_eq] at ha1; simp [qToR, ha1.1, ha1.2]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hb1; simp [qToR, hb1.1, hb1.2]
  · rw [qToR_qReduce _ (Nat.mul_pos ha hb)]; dsimp [qToR]; push_cast; ring

private lemma qOk_qDiv (a b : Q) : qOk (qDiv a b) := by
  dsimp [qDiv, qOk]; split_ifs <;> [omega; exact qOk_qReduce _ _]

private lemma qToR_qDiv {a b : Q} (ha : qOk a) (hb : qOk b) :
    qToR (qDiv a b) = qToR a / qToR b := by
  dsimp [qDiv]
  split_ifs with h0
  · simp only [Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with h | h <;> simp [qToR, h]
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
    have hb0 : b.1 ≠ 0 := h0.2
    rw [qToR_qReduce _ (Nat.mul_pos ha (Nat.pos_of_ne_zero hb0))]
    have hbR : (b.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    have ha2 : (a.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hb2 : (b.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    dsimp [qToR]; push_cast; field_simp

private lemma qOk_qAbsDiff {a b : Q} (ha : qOk a) : qOk (qAbsDiff a b) := by
  dsimp [qAbsDiff]
  split_ifs <;> [exact ha; exact ha; exact qOk_qReduce _ _; exact qOk_qReduce _ _]

private lemma qToR_qAbsDiff {a b : Q} (ha : qOk a) (hb : qOk b) :
    qToR (qAbsDiff a b) = |qToR a - qToR b| := by
  dsimp [qAbsDiff]
  split_ifs with hden hle1 hle2
  · have hdeq : a.2 = b.2 := beq_iff_eq.mp hden
    have hleR : qToR a ≤ qToR b := by
      dsimp [qToR]; rw [hdeq]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle1) (Nat.cast_nonneg _)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hleR)]
    dsimp [qToR]; rw [hdeq, Nat.cast_sub hle1, sub_div]
  · have hdeq : a.2 = b.2 := beq_iff_eq.mp hden
    have hlt1 : b.1 ≤ a.1 := (Nat.not_le.mp hle1).le
    have hleR : qToR b ≤ qToR a := by
      dsimp [qToR]; rw [hdeq]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt1) (Nat.cast_nonneg _)
    rw [abs_of_nonneg (sub_nonneg.mpr hleR)]
    dsimp [qToR]; rw [hdeq, Nat.cast_sub hlt1, sub_div]
  · rw [qToR_qReduce _ (Nat.mul_pos ha hb), Nat.cast_sub hle2]
    have ha2 : (0 : ℝ) < a.2 := Nat.cast_pos.mpr ha
    have hb2 : (0 : ℝ) < b.2 := Nat.cast_pos.mpr hb
    have hleR : qToR a ≤ qToR b := by
      dsimp [qToR]; rw [div_le_div_iff₀ ha2 hb2]; exact_mod_cast hle2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hleR)]
    dsimp [qToR]; push_cast; field_simp
  · have hlt2 : b.1 * a.2 ≤ a.1 * b.2 := (Nat.not_le.mp hle2).le
    rw [qToR_qReduce _ (Nat.mul_pos ha hb), Nat.cast_sub hlt2]
    have ha2 : (0 : ℝ) < a.2 := Nat.cast_pos.mpr ha
    have hb2 : (0 : ℝ) < b.2 := Nat.cast_pos.mpr hb
    have hleR : qToR b ≤ qToR a := by
      dsimp [qToR]; rw [div_le_div_iff₀ hb2 ha2]; exact_mod_cast hlt2
    rw [abs_of_nonneg (sub_nonneg.mpr hleR)]
    dsimp [qToR]; push_cast; field_simp

private lemma qEq_iff {a b : Q} (ha : qOk a) (hb : qOk b) :
    qEq a b = true ↔ qToR a = qToR b := by
  have ha2 : (a.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb2 : (b.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  dsimp [qEq, qToR]
  rw [beq_iff_eq, div_eq_div_iff ha2 hb2]
  exact_mod_cast Iff.rfl

private lemma qLe_iff {a b : Q} (ha : qOk a) (hb : qOk b) :
    qLe a b = true ↔ qToR a ≤ qToR b := by
  have ha2 : (0 : ℝ) < a.2 := Nat.cast_pos.mpr ha
  have hb2 : (0 : ℝ) < b.2 := Nat.cast_pos.mpr hb
  dsimp [qLe, qToR]
  rw [decide_eq_true_eq, div_le_div_iff₀ ha2 hb2]
  exact_mod_cast Iff.rfl

private lemma qOk_qMin {a b : Q} (ha : qOk a) (hb : qOk b) : qOk (qMin a b) := by
  dsimp [qMin]
  split_ifs <;> assumption

private lemma qToR_qMin {a b : Q} (ha : qOk a) (hb : qOk b) :
    qToR (qMin a b) = min (qToR a) (qToR b) := by
  dsimp [qMin]
  by_cases h : qLe a b = true
  · simp [h, (qLe_iff ha hb).mp h]
  · have hgt : qToR b < qToR a := not_le.mp fun hle ↦ h ((qLe_iff ha hb).mpr hle)
    simp [h, min_eq_right hgt.le]

private lemma qOk_qSum {xs : List Q} (hxs : ∀ x ∈ xs, qOk x) : qOk (qSum xs) := by
  induction xs with
  | nil => exact qOk_qZero
  | cons x xs ih =>
    exact qOk_qAdd (hxs x List.mem_cons_self)
      (ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy))

private lemma qToR_qSum {α : Type*} (l : List α) (qf : α → Q) (hok : ∀ a, qOk (qf a)) :
    qToR (qSum (l.map qf)) = (l.map fun a ↦ qToR (qf a)).sum := by
  induction l with
  | nil => simp [qSum, qToR_qZero]
  | cons x xs ih =>
    simp only [List.map_cons, qSum, List.sum_cons]
    have hsum_ok : qOk (qSum (xs.map qf)) :=
      qOk_qSum fun y hy ↦ by rcases List.mem_map.mp hy with ⟨c, _, rfl⟩; exact hok c
    rw [qToR_qAdd (hok x) hsum_ok, ih]

private lemma qOk_foldl_qMin (a : Q) (xs : List Q) (ha : qOk a) (hxs : ∀ x ∈ xs, qOk x) :
    qOk (xs.foldl qMin a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (qMin a x) (qOk_qMin ha (hxs x List.mem_cons_self))
      fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)

private lemma foldl_qMin_le_self (a : Q) (xs : List Q) (ha : qOk a) (hxs : ∀ x ∈ xs, qOk x) :
    qToR (xs.foldl qMin a) ≤ qToR a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    have h1 := ih (qMin a x) (qOk_qMin ha hx) fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
    rw [qToR_qMin ha hx] at h1
    exact h1.trans (min_le_left _ _)

private lemma foldl_qMin_le_mem (a : Q) (xs : List Q) (ha : qOk a)
    (hxs : ∀ x ∈ xs, qOk x) {z : Q} (hz : z ∈ a :: xs) :
    qToR (xs.foldl qMin a) ≤ qToR z := by
  induction xs generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hz
    subst hz; exact le_rfl
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, qOk y := fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact foldl_qMin_le_self _ (x :: xs) ha hxs
    · rcases List.mem_cons.mp hz' with rfl | hz''
      · have h1 := foldl_qMin_le_self (qMin a _) xs (qOk_qMin ha hx) hxs'
        rw [qToR_qMin ha hx] at h1
        exact h1.trans (min_le_right _ _)
      · exact ih (qMin a x) (qOk_qMin ha hx) hxs' (List.mem_cons_of_mem _ hz'')

private lemma exists_mem_foldl_qMin_eq (a : Q) (xs : List Q) :
    ∃ z ∈ a :: xs, xs.foldl qMin a = z := by
  induction xs generalizing a with
  | nil => exact ⟨a, List.mem_cons_self, rfl⟩
  | cons x xs ih =>
    obtain ⟨z, hz, heq⟩ := ih (qMin a x)
    rcases List.mem_cons.mp hz with hzm | hz'
    · by_cases hle : qLe a x = true
      · exact ⟨a, List.mem_cons_self, by rw [List.foldl_cons, heq, hzm]; simp [qMin, hle]⟩
      · exact ⟨x, List.mem_cons_of_mem _ List.mem_cons_self,
          by rw [List.foldl_cons, heq, hzm]; simp [qMin, hle]⟩
    · exact ⟨z, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz'), heq⟩

private lemma qOk_qMinList (xs : List Q) (hxs : ∀ x ∈ xs, qOk x) : qOk (qMinList xs) := by
  cases xs with
  | nil => exact qOk_qZero
  | cons x xs =>
    exact qOk_foldl_qMin x xs (hxs x List.mem_cons_self)
      fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)

private abbrev Ω3 : Fin 3 → Type := fun _ ↦ Bool
private abbrev FS3 := FullSpace Ω3
private abbrev B3 := Bool × Bool × Bool

private def threeBitNext (x : FS3) : FS3 :=
  fun i ↦ match i with
    | 0 => x 1 && x 2
    | 1 => x 0 == x 2
    | 2 => x 0 != x 1

private noncomputable def threeBitGateP : Matrix FS3 FS3 ℝ :=
  fun x y ↦ if y = threeBitNext x then 1 else 0

private lemma isDeterministicMatrix_threeBitGateP : IsDeterministicMatrix threeBitGateP := by
  refine ⟨?_, fun x ↦ ⟨threeBitNext x, by simp [threeBitGateP]⟩⟩
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ by dsimp [threeBitGateP]; split_ifs <;> norm_num, fun x ↦ ?_⟩
  simp [threeBitGateP]

private def gateXPrev : FS3 := fun _ ↦ false
private def gateX0 : FS3 := fun i ↦ decide (i = 1)

private def toB3 (x : FS3) : B3 := (x 0, x 1, x 2)

private def ofB3 (p : B3) : FS3
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2

private def eFS3 : FS3 ≃ B3 where
  toFun := toB3
  invFun := ofB3
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma ofB3_toB3 (x : FS3) : ofB3 (toB3 x) = x := eFS3.left_inv x

private def allB3 : List B3 :=
  [ (false, false, false), (false, false, true),
    (false, true, false),  (false, true, true),
    (true, false, false),  (true, false, true),
    (true, true, false),   (true, true, true) ]

private lemma allB3_nodup : allB3.Nodup := by decide

private lemma mem_allB3 (p : B3) : p ∈ allB3 := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private def mOf (S : Finset (Fin 3)) : B3 :=
  (decide ((0 : Fin 3) ∈ S), decide ((1 : Fin 3) ∈ S), decide ((2 : Fin 3) ∈ S))

private def mInter (a b : B3) : B3 :=
  (a.1 && b.1, a.2.1 && b.2.1, a.2.2 && b.2.2)

private def mSdiff (a b : B3) : B3 :=
  (a.1 && !b.1, a.2.1 && !b.2.1, a.2.2 && !b.2.2)

private def mCompl (a : B3) : B3 := (!a.1, !a.2.1, !a.2.2)

private def mSubset (a b : B3) : Bool :=
  (!a.1 || b.1) && (!a.2.1 || b.2.1) && (!a.2.2 || b.2.2)

private def mNonempty (a : B3) : Bool := a.1 || a.2.1 || a.2.2

private lemma mOf_inj {A B : Finset (Fin 3)} : mOf A = mOf B ↔ A = B := by
  constructor
  · intro h
    have h0 := congrArg (fun p : B3 ↦ p.1 = true) h
    have h1 := congrArg (fun p : B3 ↦ p.2.1 = true) h
    have h2 := congrArg (fun p : B3 ↦ p.2.2 = true) h
    ext i
    fin_cases i
    · simpa [mOf] using h0
    · simpa [mOf] using h1
    · simpa [mOf] using h2
  · intro h; subst h; rfl

private lemma mOf_inter (A B : Finset (Fin 3)) : mOf (A ∩ B) = mInter (mOf A) (mOf B) := by
  simp [mOf, mInter, Bool.decide_and]

private lemma mOf_sdiff (A B : Finset (Fin 3)) : mOf (A \ B) = mSdiff (mOf A) (mOf B) := by
  simp [mOf, mSdiff]

private lemma mOf_compl (A : Finset (Fin 3)) : mOf Aᶜ = mCompl (mOf A) := by
  simp [mOf, mCompl]

private lemma mSubset_iff (A B : Finset (Fin 3)) : mSubset (mOf A) (mOf B) = true ↔ A ⊆ B := by
  simp only [mSubset, mOf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Finset.subset_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ i hi
    fin_cases i
    · exact h0.resolve_left (not_not.mpr hi)
    · exact h1.resolve_left (not_not.mpr hi)
    · exact h2.resolve_left (not_not.mpr hi)
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hm : (0 : Fin 3) ∈ A
      · exact Or.inr (h hm)
      · exact Or.inl hm
    · by_cases hm : (1 : Fin 3) ∈ A
      · exact Or.inr (h hm)
      · exact Or.inl hm
    · by_cases hm : (2 : Fin 3) ∈ A
      · exact Or.inr (h hm)
      · exact Or.inl hm

private lemma mNonempty_iff (A : Finset (Fin 3)) : mNonempty (mOf A) = true ↔ A.Nonempty := by
  simp only [mNonempty, mOf, Bool.or_eq_true, decide_eq_true_eq, Finset.Nonempty]
  constructor
  · rintro ((h0 | h1) | h2)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

private lemma mOf_univ : mOf (Finset.univ : Finset (Fin 3)) = (true, true, true) := by
  simp [mOf]

private lemma mOf_pair01 : mOf ({0, 1} : Finset (Fin 3)) = (true, true, false) := by
  decide

private lemma mOf_singleton2 : mOf ({2} : Finset (Fin 3)) = (false, false, true) := by
  decide

private def qMaskEq (m a b : B3) : Bool :=
  (!m.1 || (a.1 == b.1)) && (!m.2.1 || (a.2.1 == b.2.1)) && (!m.2.2 || (a.2.2 == b.2.2))

private lemma qMaskEq_iff (S : Finset (Fin 3)) (a b : B3) :
    qMaskEq (mOf S) a b = true ↔ restrictSubsystem S (ofB3 a) = restrictSubsystem S (ofB3 b) := by
  constructor
  · intro h
    refine SubsystemSpace.ext fun ⟨i, hi⟩ ↦ ?_
    simp only [qMaskEq, mOf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq] at h
    fin_cases i
    · simpa [restrictSubsystem_apply, ofB3] using h.1.1.resolve_left (not_not.mpr hi)
    · simpa [restrictSubsystem_apply, ofB3] using h.1.2.resolve_left (not_not.mpr hi)
    · simpa [restrictSubsystem_apply, ofB3] using h.2.resolve_left (not_not.mpr hi)
  · intro h
    have h0 : (0 : Fin 3) ∈ S → a.1 = b.1 := fun hm ↦ by
      simpa [restrictSubsystem_apply, ofB3] using congrFun h ⟨0, hm⟩
    have h1 : (1 : Fin 3) ∈ S → a.2.1 = b.2.1 := fun hm ↦ by
      simpa [restrictSubsystem_apply, ofB3] using congrFun h ⟨1, hm⟩
    have h2 : (2 : Fin 3) ∈ S → a.2.2 = b.2.2 := fun hm ↦ by
      simpa [restrictSubsystem_apply, ofB3] using congrFun h ⟨2, hm⟩
    simp only [qMaskEq, mOf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hm : (0 : Fin 3) ∈ S
      · exact Or.inr (h0 hm)
      · exact Or.inl hm
    · by_cases hm : (1 : Fin 3) ∈ S
      · exact Or.inr (h1 hm)
      · exact Or.inl hm
    · by_cases hm : (2 : Fin 3) ∈ S
      · exact Or.inr (h2 hm)
      · exact Or.inl hm

private def qSplice (m u v : B3) : B3 :=
  (if m.1 then u.1 else v.1, if m.2.1 then u.2.1 else v.2.1, if m.2.2 then u.2.2 else v.2.2)

private lemma ofB3_qSplice (S : Finset (Fin 3)) (u v : B3) :
    ofB3 (qSplice (mOf S) u v) = spliceSubsystem S (restrictSubsystem S (ofB3 u)) (ofB3 v) := by
  ext i
  fin_cases i
  · by_cases h : (0 : Fin 3) ∈ S <;> simp [qSplice, mOf, ofB3, h]
  · by_cases h : (1 : Fin 3) ∈ S <;> simp [qSplice, mOf, ofB3, h]
  · by_cases h : (2 : Fin 3) ∈ S <;> simp [qSplice, mOf, ofB3, h]

private def isCanon (m p : B3) : Bool :=
  (m.1 || !p.1) && (m.2.1 || !p.2.1) && (m.2.2 || !p.2.2)

private def canonList (m : B3) : List B3 := allB3.filter (isCanon m)

private lemma canonList_nodup (m : B3) : (canonList m).Nodup := allB3_nodup.filter _

private lemma mem_canonList_iff (m p : B3) : p ∈ canonList m ↔ isCanon m p = true := by
  simp [canonList, mem_allB3]

private def canonSubEquiv (S : Finset (Fin 3)) :
    SubsystemSpace Ω3 S ≃ {p : B3 // isCanon (mOf S) p = true} where
  toFun u :=
    ⟨(if h0 : (0 : Fin 3) ∈ S then u ⟨0, h0⟩ else false,
      if h1 : (1 : Fin 3) ∈ S then u ⟨1, h1⟩ else false,
      if h2 : (2 : Fin 3) ∈ S then u ⟨2, h2⟩ else false), by
      simp only [isCanon, mOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true']
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> split_ifs with h <;> [exact Or.inl h; exact Or.inr rfl;
        exact Or.inl h; exact Or.inr rfl; exact Or.inl h; exact Or.inr rfl]⟩
  invFun p i := match i.1 with
    | 0 => p.1.1
    | 1 => p.1.2.1
    | 2 => p.1.2.2
  left_inv u := by
    refine SubsystemSpace.ext fun ⟨i, hi⟩ ↦ ?_
    fin_cases i
    · simp [show (0 : Fin 3) ∈ S from hi]
    · simp [show (1 : Fin 3) ∈ S from hi]
    · simp [show (2 : Fin 3) ∈ S from hi]
  right_inv p := by
    rcases p with ⟨⟨b0, b1, b2⟩, hp⟩
    apply Subtype.ext
    simp only [isCanon, mOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hp
    ext <;> dsimp only
    · split_ifs with h
      · rfl
      · exact (hp.1.1.resolve_left h).symm
    · split_ifs with h
      · rfl
      · exact (hp.1.2.resolve_left h).symm
    · split_ifs with h
      · rfl
      · exact (hp.2.resolve_left h).symm

private lemma canonSubEquiv_symm_eq (S : Finset (Fin 3))
    (p : {p : B3 // isCanon (mOf S) p = true}) :
    (canonSubEquiv S).symm p = restrictSubsystem S (ofB3 p.1) := by
  refine SubsystemSpace.ext fun ⟨i, hi⟩ ↦ ?_
  fin_cases i <;> rfl

private lemma card_subsystemSpace_eq_length (S : Finset (Fin 3)) :
    Fintype.card (SubsystemSpace Ω3 S) = (canonList (mOf S)).length := by
  rw [Fintype.card_congr (canonSubEquiv S),
    Fintype.card_of_subtype (canonList (mOf S)).toFinset (fun p ↦ by simp [mem_canonList_iff])]
  exact List.toFinset_card_of_nodup (canonList_nodup (mOf S))

private lemma sum_subsystem_eq_map_sum {S : Finset (Fin 3)} (f : SubsystemSpace Ω3 S → ℝ)
    (qf : B3 → Q) (hf : ∀ p : B3, f (restrictSubsystem S (ofB3 p)) = qToR (qf p))
    (hok : ∀ p : B3, qOk (qf p)) :
    (∑ u : SubsystemSpace Ω3 S, f u) = qToR (qSum ((canonList (mOf S)).map qf)) := by
  rw [qToR_qSum _ qf hok, ← Equiv.sum_comp (canonSubEquiv S).symm]
  simp_rw [canonSubEquiv_symm_eq, hf]
  let t : Finset B3 := (canonList (mOf S)).toFinset
  have ht : ∀ p : B3, p ∈ t ↔ isCanon (mOf S) p = true := fun p ↦ by
    simp [t, mem_canonList_iff]
  have hsub : (∑ x : {p : B3 // isCanon (mOf S) p = true}, qToR (qf x.1)) =
      ∑ p ∈ t, qToR (qf p) := by
    let e : t ≃ {p : B3 // isCanon (mOf S) p = true} :=
      { toFun := fun x ↦ ⟨x.1, (ht x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (ht x.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    trans ∑ p : t, qToR (qf p.1)
    · exact Equiv.sum_comp e.symm (fun p : t ↦ qToR (qf p.1))
    · exact Finset.sum_coe_sort t fun p ↦ qToR (qf p)
  exact (hsub.trans (List.sum_toFinset _ (canonList_nodup (mOf S))))

private lemma sum_fullSpace_eq_map_sum (f : FS3 → ℝ) (qf : B3 → Q)
    (hf : ∀ p : B3, f (ofB3 p) = qToR (qf p)) (hok : ∀ p : B3, qOk (qf p)) :
    (∑ x : FS3, f x) = qToR (qSum (allB3.map qf)) := by
  rw [qToR_qSum _ qf hok, ← Equiv.sum_comp eFS3.symm]
  change (∑ p : B3, f (ofB3 p)) = _
  simp_rw [hf]
  have huniv : (Finset.univ : Finset B3) = allB3.toFinset := by
    ext p; simp [mem_allB3]
  rw [huniv, List.sum_toFinset _ allB3_nodup]

private def qThreeBitNext (a : B3) : B3 :=
  (a.2.1 && a.2.2, a.1 == a.2.2, a.1 != a.2.1)

private lemma threeBitNext_ofB3 (a : B3) :
    threeBitNext (ofB3 a) = ofB3 (qThreeBitNext a) := by
  ext i
  fin_cases i <;> rfl

private def qSubMarginalGate (U a u : B3) : Q :=
  if qMaskEq U (qThreeBitNext a) u then qOne else qZero

private lemma qOk_qSubMarginalGate (U a u : B3) : qOk (qSubMarginalGate U a u) := by
  dsimp [qSubMarginalGate]
  split_ifs
  · exact qOk_qOne
  · exact qOk_qZero

private lemma subMatrixMarginal_threeBitGateP_eq_q (U : Finset (Fin 3)) (a u : B3) :
    subMatrixMarginal threeBitGateP U (ofB3 a) (restrictSubsystem U (ofB3 u)) =
      qToR (qSubMarginalGate (mOf U) a u) := by
  rw [subMatrixMarginal_def, Fintype.sum_eq_single (threeBitNext (ofB3 a))]
  · simp only [threeBitGateP, ↓reduceIte, threeBitNext_ofB3]
    dsimp [qSubMarginalGate]
    by_cases h : qMaskEq (mOf U) (qThreeBitNext a) u = true
    · simp [h, (qMaskEq_iff U (qThreeBitNext a) u).mp h, qToR_qOne]
    · have hne :
          restrictSubsystem U (ofB3 (qThreeBitNext a)) ≠ restrictSubsystem U (ofB3 u) :=
        fun heq ↦ h ((qMaskEq_iff U (qThreeBitNext a) u).mpr heq)
      simp [h, hne, qToR_qZero]
  · intro x' hx'
    have h0 : threeBitGateP (ofB3 a) x' = 0 := by simp [threeBitGateP, hx']
    simp [h0]

private def qCondEffect (qMarg : B3 → B3 → B3 → Q) (Y Z U a u : B3) : Q :=
  let d := mSdiff Y Z
  qMul (qInvNat (canonList d).length)
    (qSum ((canonList d).map fun w ↦ qMarg U (qSplice d w a) u))

private lemma qOk_qCondEffect {qMarg : B3 → B3 → B3 → Q} (hok : ∀ U a u, qOk (qMarg U a u))
    (Y Z U a u : B3) :
    qOk (qCondEffect qMarg Y Z U a u) :=
  qOk_qMul (qOk_qInvNat _)
    (qOk_qSum fun y hy ↦ by rcases List.mem_map.mp hy with ⟨w, _, rfl⟩; exact hok _ _ _)

private lemma condEffectDist_eq_q {P : Matrix FS3 FS3 ℝ} {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u))
    (hMarg : ∀ U : Finset (Fin 3), ∀ a u,
      subMatrixMarginal P U (ofB3 a) (restrictSubsystem U (ofB3 u)) =
        qToR (qMarg (mOf U) a u))
    (Y Z U : Finset (Fin 3)) (a u : B3) :
    condEffectDist P Y Z U (ofB3 a) (restrictSubsystem U (ofB3 u)) =
      qToR (qCondEffect qMarg (mOf Y) (mOf Z) (mOf U) a u) := by
  rw [condEffectDist_def, card_subsystemSpace_eq_length (Y \ Z)]
  have hsum := sum_subsystem_eq_map_sum
    (fun w : SubsystemSpace Ω3 (Y \ Z) ↦
      subMatrixMarginal P U (spliceSubsystem (Y \ Z) w (ofB3 a)) (restrictSubsystem U (ofB3 u)))
    (fun w ↦ qMarg (mOf U) (qSplice (mOf (Y \ Z)) w a) u)
    (fun w ↦ by rw [← ofB3_qSplice, hMarg U (qSplice (mOf (Y \ Z)) w a) u])
    (fun w ↦ hok _ _ _)
  rw [hsum]
  dsimp [qCondEffect]
  have hsum_ok : qOk (qSum ((canonList (mOf (Y \ Z))).map
      fun w ↦ qMarg (mOf U) (qSplice (mOf (Y \ Z)) w a) u)) :=
    qOk_qSum fun y hy ↦ by rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; exact hok _ _ _
  rw [mOf_sdiff, qToR_qMul (qOk_qInvNat _) (by simpa [mOf_sdiff] using hsum_ok), qToR_qInvNat]

private def qCauseLik (qMarg : B3 → B3 → B3 → Q) (V U Z aPrev a0 u : B3) : Q :=
  let d := mSdiff V U
  qSum ((canonList d).map fun w ↦ qMarg Z (qSplice U u (qSplice d w aPrev)) a0)

private lemma qOk_qCauseLik {qMarg : B3 → B3 → B3 → Q} (hok : ∀ U a u, qOk (qMarg U a u))
    (V U Z aPrev a0 u : B3) :
    qOk (qCauseLik qMarg V U Z aPrev a0 u) :=
  qOk_qSum fun y hy ↦ by rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; exact hok _ _ _

private lemma causeUnnormLikelihood_eq_q {P : Matrix FS3 FS3 ℝ} {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u))
    (hMarg : ∀ U : Finset (Fin 3), ∀ a u,
      subMatrixMarginal P U (ofB3 a) (restrictSubsystem U (ofB3 u)) =
        qToR (qMarg (mOf U) a u))
    (V U Z : Finset (Fin 3)) (aPrev a0 u : B3) :
    causeUnnormLikelihood P V U Z (ofB3 aPrev) (ofB3 a0) (restrictSubsystem U (ofB3 u)) =
      qToR (qCauseLik qMarg (mOf V) (mOf U) (mOf Z) aPrev a0 u) := by
  rw [causeUnnormLikelihood_def]
  have hsum := sum_subsystem_eq_map_sum
    (fun w : SubsystemSpace Ω3 (V \ U) ↦
      subMatrixMarginal P Z
        (spliceSubsystem U (restrictSubsystem U (ofB3 u))
          (spliceSubsystem (V \ U) w (ofB3 aPrev)))
        (restrictSubsystem Z (ofB3 a0)))
    (fun w ↦ qMarg (mOf Z) (qSplice (mOf U) u (qSplice (mOf (V \ U)) w aPrev)) a0)
    (fun w ↦ by rw [← ofB3_qSplice, ← ofB3_qSplice, hMarg])
    (fun w ↦ hok _ _ _)
  simpa [qCauseLik, mOf_sdiff] using hsum

private def qCondCause (qMarg : B3 → B3 → B3 → Q) (V U Z aPrev a0 u : B3) : Q :=
  let den := qSum ((canonList U).map fun u' ↦ qCauseLik qMarg V U Z aPrev a0 u')
  qDiv (qCauseLik qMarg V U Z aPrev a0 u) den

private lemma qOk_qCondCause {qMarg : B3 → B3 → B3 → Q} (_hok : ∀ U a u, qOk (qMarg U a u))
    (V U Z aPrev a0 u : B3) :
    qOk (qCondCause qMarg V U Z aPrev a0 u) :=
  qOk_qDiv _ _

private lemma condCauseDist_eq_q {P : Matrix FS3 FS3 ℝ} {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u))
    (hMarg : ∀ U : Finset (Fin 3), ∀ a u,
      subMatrixMarginal P U (ofB3 a) (restrictSubsystem U (ofB3 u)) =
        qToR (qMarg (mOf U) a u))
    (V U Z : Finset (Fin 3)) (aPrev a0 u : B3) :
    condCauseDist P V U Z (ofB3 aPrev) (ofB3 a0) (restrictSubsystem U (ofB3 u)) =
      qToR (qCondCause qMarg (mOf V) (mOf U) (mOf Z) aPrev a0 u) := by
  rw [condCauseDist_def]
  have hden := sum_subsystem_eq_map_sum
    (fun u' : SubsystemSpace Ω3 U ↦ causeUnnormLikelihood P V U Z (ofB3 aPrev) (ofB3 a0) u')
    (fun u' ↦ qCauseLik qMarg (mOf V) (mOf U) (mOf Z) aPrev a0 u')
    (fun u' ↦ causeUnnormLikelihood_eq_q hok hMarg V U Z aPrev a0 u')
    (fun u' ↦ qOk_qCauseLik hok _ _ _ _ _ _)
  have hnum := causeUnnormLikelihood_eq_q hok hMarg V U Z aPrev a0 u
  rw [hden, hnum]
  dsimp [qCondCause]
  have hden_ok : qOk (qSum ((canonList (mOf U)).map
      fun u' ↦ qCauseLik qMarg (mOf V) (mOf U) (mOf Z) aPrev a0 u')) :=
    qOk_qSum fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      exact qOk_qCauseLik hok _ _ _ _ _ _
  exact (qToR_qDiv (qOk_qCauseLik hok _ _ _ _ _ _) hden_ok).symm

private def qCauseFn (qMarg : B3 → B3 → B3 → Q) (V Y U Z aPrev a0 v : B3) : Q :=
  if U == V then
    qCondCause qMarg V V Z aPrev a0 v
  else if Z == Y then
    qMul (qCondCause qMarg V U Y aPrev a0 (qSplice V v aPrev))
      (qInvNat (canonList (mSdiff V U)).length)
  else
    qMul (qCondCause qMarg V U Z aPrev a0 (qSplice V v aPrev))
      (qCondCause qMarg V (mSdiff V U) (mSdiff Y Z) aPrev a0 (qSplice V v aPrev))

private lemma qOk_qCauseFn {qMarg : B3 → B3 → B3 → Q} (hok : ∀ U a u, qOk (qMarg U a u))
    (V Y U Z aPrev a0 v : B3) :
    qOk (qCauseFn qMarg V Y U Z aPrev a0 v) := by
  dsimp [qCauseFn]
  split_ifs
  · exact qOk_qCondCause hok _ _ _ _ _ _
  · exact qOk_qMul (qOk_qCondCause hok _ _ _ _ _ _) (qOk_qInvNat _)
  · exact qOk_qMul (qOk_qCondCause hok _ _ _ _ _ _) (qOk_qCondCause hok _ _ _ _ _ _)

private lemma restrictSubsystem_spliceSubsystem_sub (U V : Finset (Fin 3)) (v a : B3) :
    restrictSubsystem U (spliceSubsystem V (restrictSubsystem V (ofB3 v)) (ofB3 a)) =
      restrictSubsystem U (ofB3 (qSplice (mOf V) v a)) := by
  rw [ofB3_qSplice]

private lemma causeFunction_eq_q {P : Matrix FS3 FS3 ℝ} {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u))
    (hMarg : ∀ U : Finset (Fin 3), ∀ a u,
      subMatrixMarginal P U (ofB3 a) (restrictSubsystem U (ofB3 u)) =
        qToR (qMarg (mOf U) a u))
    (V Y U Z : Finset (Fin 3)) (aPrev a0 v : B3) :
    causeFunction P V Y U Z (ofB3 aPrev) (ofB3 a0) (restrictSubsystem V (ofB3 v)) =
      qToR (qCauseFn qMarg (mOf V) (mOf Y) (mOf U) (mOf Z) aPrev a0 v) := by
  rw [causeFunction_def]
  dsimp [qCauseFn]
  have hbUV : (mOf U == mOf V) = true ↔ U = V := by rw [beq_iff_eq, mOf_inj]
  have hbZY : (mOf Z == mOf Y) = true ↔ Z = Y := by rw [beq_iff_eq, mOf_inj]
  by_cases hUV : U = V
  · subst hUV
    simp only [↓reduceIte, beq_self_eq_true]
    exact condCauseDist_eq_q hok hMarg U U Z aPrev a0 v
  · have hmUV : ¬ ((mOf U == mOf V) = true) := fun h ↦ hUV (hbUV.mp h)
    rw [ite_eq_right hUV, ite_eq_right hmUV]
    by_cases hZY : Z = Y
    · subst hZY
      simp only [↓reduceIte, beq_self_eq_true]
      rw [restrictSubsystem_spliceSubsystem_sub, condCauseDist_eq_q hok hMarg,
        card_subsystemSpace_eq_length, mOf_sdiff,
        qToR_qMul (qOk_qCondCause hok _ _ _ _ _ _) (qOk_qInvNat _), qToR_qInvNat]
    · have hmZY : ¬ ((mOf Z == mOf Y) = true) := fun h ↦ hZY (hbZY.mp h)
      rw [ite_eq_right hZY, ite_eq_right hmZY]
      rw [restrictSubsystem_spliceSubsystem_sub, restrictSubsystem_spliceSubsystem_sub,
        condCauseDist_eq_q hok hMarg, condCauseDist_eq_q hok hMarg, mOf_sdiff, mOf_sdiff,
        qToR_qMul (qOk_qCondCause hok _ _ _ _ _ _) (qOk_qCondCause hok _ _ _ _ _ _)]

private def qEffectFn (qMarg : B3 → B3 → B3 → Q) (Y V Z U a0 v : B3) : Q :=
  if U == V then
    qCondEffect qMarg Y Z V a0 v
  else
    qMul (qCondEffect qMarg Y Z U a0 (qSplice V v a0))
      (qCondEffect qMarg Y (mSdiff Y Z) (mSdiff V U) a0 (qSplice V v a0))

private lemma qOk_qEffectFn {qMarg : B3 → B3 → B3 → Q} (hok : ∀ U a u, qOk (qMarg U a u))
    (Y V Z U a0 v : B3) :
    qOk (qEffectFn qMarg Y V Z U a0 v) := by
  dsimp [qEffectFn]
  split_ifs
  · exact qOk_qCondEffect hok _ _ _ _ _
  · exact qOk_qMul (qOk_qCondEffect hok _ _ _ _ _) (qOk_qCondEffect hok _ _ _ _ _)

private lemma effectFunction_eq_q {P : Matrix FS3 FS3 ℝ} {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u))
    (hMarg : ∀ U : Finset (Fin 3), ∀ a u,
      subMatrixMarginal P U (ofB3 a) (restrictSubsystem U (ofB3 u)) =
        qToR (qMarg (mOf U) a u))
    (Y V Z U : Finset (Fin 3)) (a0 v : B3) :
    effectFunction P Y V Z U (ofB3 a0) (restrictSubsystem V (ofB3 v)) =
      qToR (qEffectFn qMarg (mOf Y) (mOf V) (mOf Z) (mOf U) a0 v) := by
  rw [effectFunction_def]
  dsimp [qEffectFn]
  have hbUV : (mOf U == mOf V) = true ↔ U = V := by rw [beq_iff_eq, mOf_inj]
  by_cases hUV : U = V
  · subst hUV
    simp only [↓reduceIte, beq_self_eq_true]
    exact condEffectDist_eq_q hok hMarg Y Z U a0 v
  · have hmUV : ¬ ((mOf U == mOf V) = true) := fun h ↦ hUV (hbUV.mp h)
    rw [ite_eq_right hUV, ite_eq_right hmUV]
    rw [restrictSubsystem_spliceSubsystem_sub, restrictSubsystem_spliceSubsystem_sub,
      condEffectDist_eq_q hok hMarg, condEffectDist_eq_q hok hMarg, mOf_sdiff, mOf_sdiff,
      qToR_qMul (qOk_qCondEffect hok _ _ _ _ _) (qOk_qCondEffect hok _ _ _ _ _)]

private def qL1 (m : B3) (p q : B3 → Q) : Q :=
  qSum ((canonList m).map fun u ↦ qAbsDiff (p u) (q u))

private lemma qOk_qL1 {m : B3} {p q : B3 → Q} (hp : ∀ u, qOk (p u)) (_hq : ∀ u, qOk (q u)) :
    qOk (qL1 m p q) :=
  qOk_qSum fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨u, _, rfl⟩
    exact qOk_qAbsDiff (hp u)

private lemma l1ProbDistMetric_eq_q (S : Finset (Fin 3))
    (p q : SubsystemSpace Ω3 S → ℝ) (qp qq : B3 → Q)
    (hpok : ∀ u, qOk (qp u)) (hqok : ∀ u, qOk (qq u))
    (hp : ∀ u, p (restrictSubsystem S (ofB3 u)) = qToR (qp u))
    (hq : ∀ u, q (restrictSubsystem S (ofB3 u)) = qToR (qq u)) :
    l1ProbDistMetric (SubsystemSpace Ω3 S) p q = qToR (qL1 (mOf S) qp qq) := by
  rw [l1ProbDistMetric_apply]
  exact sum_subsystem_eq_map_sum _ (fun u ↦ qAbsDiff (qp u) (qq u))
    (fun u ↦ by rw [hp u, hq u, qToR_qAbsDiff (hpok u) (hqok u)])
    (fun u ↦ qOk_qAbsDiff (hpok u))

private def allB3Ne : List B3 := allB3.filter mNonempty

private def qPairs (a b : B3) : List (B3 × B3) :=
  let sa := allB3Ne.filter fun x ↦ mSubset x a
  let sb := allB3Ne.filter fun y ↦ mSubset y b
  (sa.flatMap fun x ↦ sb.map fun y ↦ (x, y)).filter fun p ↦ p != (a, b)

private def maskToFinset (m : B3) : Finset (Fin 3) :=
  (if m.1 then {0} else ∅) ∪ (if m.2.1 then {1} else ∅) ∪ (if m.2.2 then {2} else ∅)

private def pairOfMask (p : B3 × B3) : Finset (Fin 3) × Finset (Fin 3) :=
  (maskToFinset p.1, maskToFinset p.2)

private lemma mOf_maskToFinset (m : B3) : mOf (maskToFinset m) = m := by
  rcases m with ⟨b0, b1, b2⟩
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma mem_allB3Ne_iff (m : B3) : m ∈ allB3Ne ↔ mNonempty m = true := by
  simp [allB3Ne, mem_allB3]

private lemma mem_qPairs_map (A B : Finset (Fin 3)) (p : Finset (Fin 3) × Finset (Fin 3)) :
    p ∈ nontrivialSubPairs A B ↔ ∃ q ∈ qPairs (mOf A) (mOf B), pairOfMask q = p := by
  rw [mem_nontrivialSubPairs]
  constructor
  · rintro ⟨hne, h1, h1A, h2, h2B⟩
    refine ⟨(mOf p.1, mOf p.2), ?_, ?_⟩
    · simp only [qPairs, List.mem_filter, List.mem_flatMap, List.mem_map, mem_allB3Ne_iff,
        bne_iff_ne]
      refine ⟨⟨mOf p.1, ⟨(mNonempty_iff p.1).mpr h1, (mSubset_iff p.1 A).mpr h1A⟩,
        mOf p.2, ⟨(mNonempty_iff p.2).mpr h2, (mSubset_iff p.2 B).mpr h2B⟩, rfl⟩,
        fun h ↦ hne (Prod.ext (mOf_inj.mp (congrArg Prod.fst h))
          (mOf_inj.mp (congrArg Prod.snd h)))⟩
    · dsimp [pairOfMask]
      refine Prod.ext (mOf_inj.mp ?_) (mOf_inj.mp ?_) <;> rw [mOf_maskToFinset]
  · rintro ⟨⟨q1, q2⟩, hq, rfl⟩
    simp only [qPairs, List.mem_filter, List.mem_flatMap, List.mem_map, mem_allB3Ne_iff,
      bne_iff_ne] at hq
    rcases hq with ⟨⟨a, ⟨ha, hq1A⟩, b, ⟨hb, hq2B⟩, hab⟩, hne⟩
    obtain rfl : a = q1 := congrArg Prod.fst hab
    obtain rfl : b = q2 := congrArg Prod.snd hab
    have hm1 : mOf (maskToFinset a) = a := mOf_maskToFinset a
    have hm2 : mOf (maskToFinset b) = b := mOf_maskToFinset b
    refine ⟨fun heq ↦ hne ?_, (mNonempty_iff _).mp (hm1.symm ▸ ha),
      (mSubset_iff _ A).mp (hm1.symm ▸ hq1A), (mNonempty_iff _).mp (hm2.symm ▸ hb),
      (mSubset_iff _ B).mp (hm2.symm ▸ hq2B)⟩
    rw [← hm1, ← hm2]
    exact congrArg (fun p ↦ (mOf p.1, mOf p.2)) heq

private lemma min'_image_eq_qMinList {α β : Type*} (s : Finset α) (l : List β) (g : β → α)
    (hl : ∀ a, a ∈ s ↔ ∃ b ∈ l, g b = a) (f : α → ℝ) (qf : β → Q)
    (hok : ∀ b, qOk (qf b)) (hf : ∀ b, f (g b) = qToR (qf b)) :
    (if h : s.Nonempty then (s.image f).min' (h.image f) else 0) =
      qToR (qMinList (l.map qf)) := by
  cases hlist : l with
  | nil =>
    have hs : ¬ s.Nonempty := fun ⟨a, ha⟩ ↦ by
      obtain ⟨b, hb, _⟩ := (hl a).mp ha
      rw [hlist] at hb
      exact List.not_mem_nil hb
    rw [dite_eq_right hs]
    simp [qMinList, qToR_qZero]
  | cons x xs =>
    have hs : s.Nonempty :=
      ⟨g x, (hl (g x)).mpr ⟨x, by rw [hlist]; exact List.mem_cons_self, rfl⟩⟩
    rw [dite_eq_left hs]
    apply le_antisymm
    · obtain ⟨q, hqm, hqeq⟩ := exists_mem_foldl_qMin_eq (qf x) (xs.map qf)
      have hb : ∃ b ∈ x :: xs, q = qf b := by
        rcases List.mem_cons.mp hqm with rfl | hqm'
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hqm'
          exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩
      obtain ⟨b, hb, rfl⟩ := hb
      have has : g b ∈ s := (hl (g b)).mpr ⟨b, by rw [hlist]; exact hb, rfl⟩
      have hle := Finset.min'_le (s.image f) (f (g b)) (Finset.mem_image_of_mem f has)
      calc (s.image f).min' (hs.image f) ≤ f (g b) := hle
        _ = qToR (xs.map qf |>.foldl qMin (qf x)) := by rw [hf b, hqeq]
        _ = qToR (qMinList (List.map qf (x :: xs))) := rfl
    · rw [Finset.le_min'_iff]
      rintro _ hy
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      obtain ⟨b, hbl, rfl⟩ := (hl a).mp ha
      have hbl' : b ∈ x :: xs := by rw [← hlist]; exact hbl
      have hqm : qf b ∈ qf x :: xs.map qf := by
        rcases List.mem_cons.mp hbl' with rfl | hb'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hb')
      rw [hf b]
      exact foldl_qMin_le_mem (qf x) (xs.map qf) (hok x)
        (fun y hy ↦ by rcases List.mem_map.mp hy with ⟨c, _, rfl⟩; exact hok c) hqm

private def qInterCause (V : B3) (qMarg : B3 → B3 → B3 → Q) (M aPrev a0 : B3) : Q :=
  qMinList ((qPairs V M).map fun p ↦
    qL1 V (qCauseFn qMarg V M V M aPrev a0) (qCauseFn qMarg V M p.1 p.2 aPrev a0))

private lemma interCauseInfo_eq_q {P : Matrix FS3 FS3 ℝ} {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u))
    (hMarg : ∀ U : Finset (Fin 3), ∀ a u,
      subMatrixMarginal P U (ofB3 a) (restrictSubsystem U (ofB3 u)) =
        qToR (qMarg (mOf U) a u))
    (V M : Finset (Fin 3)) (aPrev a0 : B3) :
    interCauseInfo V (l1ProbDistMetric (SubsystemSpace Ω3 V)) P M (ofB3 aPrev) (ofB3 a0) =
      qToR (qInterCause (mOf V) qMarg (mOf M) aPrev a0) := by
  rw [interCauseInfo_def]
  exact min'_image_eq_qMinList (nontrivialSubPairs V M) (qPairs (mOf V) (mOf M)) pairOfMask
    (mem_qPairs_map V M)
    (fun p ↦ interCausePartDist V (l1ProbDistMetric _) P M p.1 p.2 (ofB3 aPrev) (ofB3 a0))
    (fun p ↦ qL1 (mOf V) (qCauseFn qMarg (mOf V) (mOf M) (mOf V) (mOf M) aPrev a0)
      (qCauseFn qMarg (mOf V) (mOf M) p.1 p.2 aPrev a0))
    (fun p ↦ qOk_qL1 (fun _ ↦ qOk_qCauseFn hok _ _ _ _ _ _ _)
      (fun _ ↦ qOk_qCauseFn hok _ _ _ _ _ _ _))
    fun p ↦ by
      rw [interCausePartDist_def]
      refine l1ProbDistMetric_eq_q V _ _ _ _
        (fun v ↦ qOk_qCauseFn hok _ _ _ _ _ _ _) (fun v ↦ qOk_qCauseFn hok _ _ _ _ _ _ _)
        (fun v ↦ causeFunction_eq_q hok hMarg V M V M aPrev a0 v)
        (fun v ↦ ?_)
      have hq := causeFunction_eq_q hok hMarg V M (pairOfMask p).1 (pairOfMask p).2 aPrev a0 v
      dsimp [pairOfMask] at hq ⊢
      rwa [mOf_maskToFinset, mOf_maskToFinset] at hq

private def qInterEffect (M V : B3) (qMarg : B3 → B3 → B3 → Q) (a0 : B3) : Q :=
  qMinList ((qPairs M V).map fun p ↦
    qL1 V (qEffectFn qMarg M V M V a0) (qEffectFn qMarg M V p.1 p.2 a0))

private lemma interEffectInfo_eq_q {P : Matrix FS3 FS3 ℝ} {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u))
    (hMarg : ∀ U : Finset (Fin 3), ∀ a u,
      subMatrixMarginal P U (ofB3 a) (restrictSubsystem U (ofB3 u)) =
        qToR (qMarg (mOf U) a u))
    (M V : Finset (Fin 3)) (a0 : B3) :
    interEffectInfo M V (l1ProbDistMetric (SubsystemSpace Ω3 V)) P (ofB3 a0) =
      qToR (qInterEffect (mOf M) (mOf V) qMarg a0) := by
  rw [interEffectInfo_def]
  exact min'_image_eq_qMinList (nontrivialSubPairs M V) (qPairs (mOf M) (mOf V)) pairOfMask
    (mem_qPairs_map M V)
    (fun p ↦ interEffectPartDist M V (l1ProbDistMetric _) P p.1 p.2 (ofB3 a0))
    (fun p ↦ qL1 (mOf V) (qEffectFn qMarg (mOf M) (mOf V) (mOf M) (mOf V) a0)
      (qEffectFn qMarg (mOf M) (mOf V) p.1 p.2 a0))
    (fun p ↦ qOk_qL1 (fun _ ↦ qOk_qEffectFn hok _ _ _ _ _ _)
      (fun _ ↦ qOk_qEffectFn hok _ _ _ _ _ _))
    fun p ↦ by
      rw [interEffectPartDist_def]
      refine l1ProbDistMetric_eq_q V _ _ _ _
        (fun v ↦ qOk_qEffectFn hok _ _ _ _ _ _) (fun v ↦ qOk_qEffectFn hok _ _ _ _ _ _)
        (fun v ↦ effectFunction_eq_q hok hMarg M V M V a0 v)
        (fun v ↦ ?_)
      have hq := effectFunction_eq_q hok hMarg M V (pairOfMask p).1 (pairOfMask p).2 a0 v
      dsimp [pairOfMask] at hq ⊢
      rwa [mOf_maskToFinset, mOf_maskToFinset] at hq

private def qCutFull (S Y a b : B3) : Q :=
  let Y' := mInter S Y
  qMul (qMul (qCondEffect qSubMarginalGate S Y' Y' a b)
      (qCondEffect qSubMarginalGate S (mSdiff S Y') (mSdiff S Y') a b))
    (qInvNat (canonList (mCompl S)).length)

private lemma qOk_qCutFull (S Y a b : B3) : qOk (qCutFull S Y a b) :=
  qOk_qMul
    (qOk_qMul (qOk_qCondEffect qOk_qSubMarginalGate _ _ _ _ _)
      (qOk_qCondEffect qOk_qSubMarginalGate _ _ _ _ _))
    (qOk_qInvNat _)

private def qCutSubMarginal (S Y U a u : B3) : Q :=
  qSum (allB3.map fun b ↦ if qMaskEq U b u then qCutFull S Y a b else qZero)

private lemma qOk_qCutSubMarginal (S Y U a u : B3) : qOk (qCutSubMarginal S Y U a u) :=
  qOk_qSum fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    split_ifs
    · exact qOk_qCutFull _ _ _ _
    · exact qOk_qZero

private lemma subMatrixMarginal_cut_eq_q (S Y : Finset (Fin 3))
    (U : Finset (Fin 3)) (a u : B3) :
    subMatrixMarginal (cutTransitionMatrix threeBitGateP S Y) U (ofB3 a)
        (restrictSubsystem U (ofB3 u)) =
      qToR (qCutSubMarginal (mOf S) (mOf Y) (mOf U) a u) := by
  rw [subMatrixMarginal_def]
  refine sum_fullSpace_eq_map_sum _
    (fun b ↦ if qMaskEq (mOf U) b u then qCutFull (mOf S) (mOf Y) a b else qZero)
    (fun b ↦ ?_)
    (fun b ↦ by split_ifs; exacts [qOk_qCutFull _ _ _ _, qOk_qZero])
  have hcut : cutTransitionMatrix threeBitGateP S Y (ofB3 a) (ofB3 b) =
      qToR (qCutFull (mOf S) (mOf Y) a b) := by
    rw [cutTransitionMatrix_def]
    dsimp only
    rw [condEffectDist_eq_q qOk_qSubMarginalGate subMatrixMarginal_threeBitGateP_eq_q,
      condEffectDist_eq_q qOk_qSubMarginalGate subMatrixMarginal_threeBitGateP_eq_q,
      card_subsystemSpace_eq_length, mOf_sdiff, mOf_inter, mOf_compl]
    dsimp [qCutFull]
    have hm1 : qOk (qMul
        (qCondEffect qSubMarginalGate (mOf S) (mInter (mOf S) (mOf Y)) (mInter (mOf S) (mOf Y))
          a b)
        (qCondEffect qSubMarginalGate (mOf S) (mSdiff (mOf S) (mInter (mOf S) (mOf Y)))
          (mSdiff (mOf S) (mInter (mOf S) (mOf Y))) a b)) :=
      qOk_qMul (qOk_qCondEffect qOk_qSubMarginalGate _ _ _ _ _)
        (qOk_qCondEffect qOk_qSubMarginalGate _ _ _ _ _)
    rw [qToR_qMul hm1 (qOk_qInvNat _),
      qToR_qMul (qOk_qCondEffect qOk_qSubMarginalGate _ _ _ _ _)
        (qOk_qCondEffect qOk_qSubMarginalGate _ _ _ _ _),
      qToR_qInvNat]
  by_cases h : qMaskEq (mOf U) b u = true
  · simp [h, (qMaskEq_iff U b u).mp h, hcut]
  · have hm : restrictSubsystem U (ofB3 b) ≠ restrictSubsystem U (ofB3 u) :=
      fun heq ↦ h ((qMaskEq_iff U b u).mpr heq)
    simp [h, hm, qToR_qZero]

private def qProperPairs2 : List B3 :=
  [(true, true, false), (true, false, true), (false, true, true)]

private def qCutsUniv : List B3 :=
  allB3Ne.filter fun Y ↦ Y != (true, true, true)

private lemma qToR_qMinList_le_of_mem {α : Type*} (l : List α) (qf : α → Q)
    (hok : ∀ x, qOk (qf x)) {x₀ : α} (hx₀ : x₀ ∈ l) :
    qToR (qMinList (l.map qf)) ≤ qToR (qf x₀) := by
  cases hl : l with
  | nil => rw [hl] at hx₀; exact False.elim (List.not_mem_nil hx₀)
  | cons x xs =>
    rw [hl] at hx₀
    change qToR ((xs.map qf).foldl qMin (qf x)) ≤ qToR (qf x₀)
    have hx' : qf x₀ ∈ qf x :: xs.map qf := by
      rcases List.mem_cons.mp hx₀ with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hmem)
    exact foldl_qMin_le_mem (qf x) (xs.map qf) (hok x)
      (fun y hy ↦ by rcases List.mem_map.mp hy with ⟨c, _, rfl⟩; exact hok c) hx'

private def qCauseZero (qMarg : B3 → B3 → B3 → Q) (V M aPrev a0 : B3) : Bool :=
  let ps := qPairs V M
  if ps.isEmpty then true
  else ps.any fun p ↦
    (canonList V).all fun v ↦
      qEq (qCauseFn qMarg V M V M aPrev a0 v)
        (qCauseFn qMarg V M p.1 p.2 aPrev a0 v)

private def qEffectZero (qMarg : B3 → B3 → B3 → Q) (M V a0 : B3) : Bool :=
  let ps := qPairs M V
  if ps.isEmpty then true
  else ps.any fun p ↦
    (canonList V).all fun v ↦
      qEq (qEffectFn qMarg M V M V a0 v)
        (qEffectFn qMarg M V p.1 p.2 a0 v)

private def qCauseLeOne (qMarg : B3 → B3 → B3 → Q) (V M aPrev a0 : B3) : Bool :=
  let ps := qPairs V M
  if ps.isEmpty then true
  else ps.any fun p ↦
    qLe (qL1 V (qCauseFn qMarg V M V M aPrev a0) (qCauseFn qMarg V M p.1 p.2 aPrev a0)) qOne

private def qEffectLeOne (qMarg : B3 → B3 → B3 → Q) (M V a0 : B3) : Bool :=
  let ps := qPairs M V
  if ps.isEmpty then true
  else ps.any fun p ↦
    qLe (qL1 V (qEffectFn qMarg M V M V a0) (qEffectFn qMarg M V p.1 p.2 a0)) qOne

private lemma qToR_qL1_zero_of_all_qEq {m : B3} {f g : B3 → Q}
    (hf : ∀ v, qOk (f v)) (hg : ∀ v, qOk (g v))
    (hall : (canonList m).all (fun v ↦ qEq (f v) (g v)) = true) :
    qToR (qL1 m f g) = 0 := by
  dsimp [qL1]
  rw [qToR_qSum _ (fun u ↦ qAbsDiff (f u) (g u)) (fun u ↦ qOk_qAbsDiff (hf u))]
  exact List.sum_eq_zero fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have heq := (qEq_iff (hf u) (hg u)).mp (List.all_eq_true.mp hall u hu)
    rw [qToR_qAbsDiff (hf u) (hg u), heq, sub_self, abs_zero]

private lemma qToR_qMinList_le_zero_of_any {α : Type*} (l : List α) (qf : α → Q)
    (hok : ∀ x, qOk (qf x)) (pred : α → Bool)
    (hpred : ∀ x, pred x = true → qToR (qf x) = 0)
    (h : (if l.isEmpty then true else l.any pred) = true) :
    qToR (qMinList (l.map qf)) ≤ 0 := by
  by_cases hem : l.isEmpty = true
  · rw [List.isEmpty_iff] at hem; simp [hem, qMinList, qToR_qZero]
  · rw [ite_eq_right hem, List.any_eq_true] at h
    rcases h with ⟨p, hp, hpt⟩
    exact (qToR_qMinList_le_of_mem l qf hok hp).trans_eq (hpred p hpt)

private lemma qToR_qMinList_le_one_of_any {α : Type*} (l : List α) (qf : α → Q)
    (hok : ∀ x, qOk (qf x))
    (h : (if l.isEmpty then true else l.any fun x ↦ qLe (qf x) qOne) = true) :
    qToR (qMinList (l.map qf)) ≤ 1 := by
  by_cases hem : l.isEmpty = true
  · rw [List.isEmpty_iff] at hem; simp [hem, qMinList, qToR_qZero]
  · rw [ite_eq_right hem, List.any_eq_true] at h
    rcases h with ⟨p, hp, hle⟩
    have hr := (qLe_iff (hok p) qOk_qOne).mp hle
    rw [qToR_qOne] at hr
    exact (qToR_qMinList_le_of_mem l qf hok hp).trans hr

private lemma qToR_qInterCause_le_zero_of_qCauseZero {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u)) {V M aPrev a0 : B3}
    (h : qCauseZero qMarg V M aPrev a0 = true) :
    qToR (qInterCause V qMarg M aPrev a0) ≤ 0 :=
  qToR_qMinList_le_zero_of_any (qPairs V M)
    (fun q ↦ qL1 V (qCauseFn qMarg V M V M aPrev a0) (qCauseFn qMarg V M q.1 q.2 aPrev a0))
    (fun _ ↦ qOk_qL1 (fun _ ↦ qOk_qCauseFn hok _ _ _ _ _ _ _)
      (fun _ ↦ qOk_qCauseFn hok _ _ _ _ _ _ _))
    _ (fun _ hq ↦ qToR_qL1_zero_of_all_qEq (fun _ ↦ qOk_qCauseFn hok _ _ _ _ _ _ _)
      (fun _ ↦ qOk_qCauseFn hok _ _ _ _ _ _ _) hq) h

private lemma qToR_qInterEffect_le_zero_of_qEffectZero {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u)) {M V a0 : B3}
    (h : qEffectZero qMarg M V a0 = true) :
    qToR (qInterEffect M V qMarg a0) ≤ 0 :=
  qToR_qMinList_le_zero_of_any (qPairs M V)
    (fun q ↦ qL1 V (qEffectFn qMarg M V M V a0) (qEffectFn qMarg M V q.1 q.2 a0))
    (fun _ ↦ qOk_qL1 (fun _ ↦ qOk_qEffectFn hok _ _ _ _ _ _)
      (fun _ ↦ qOk_qEffectFn hok _ _ _ _ _ _))
    _ (fun _ hq ↦ qToR_qL1_zero_of_all_qEq (fun _ ↦ qOk_qEffectFn hok _ _ _ _ _ _)
      (fun _ ↦ qOk_qEffectFn hok _ _ _ _ _ _) hq) h

private lemma qToR_qInterCause_le_one_of_qCauseLeOne {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u)) {V M aPrev a0 : B3}
    (h : qCauseLeOne qMarg V M aPrev a0 = true) :
    qToR (qInterCause V qMarg M aPrev a0) ≤ 1 :=
  qToR_qMinList_le_one_of_any (qPairs V M)
    (fun q ↦ qL1 V (qCauseFn qMarg V M V M aPrev a0) (qCauseFn qMarg V M q.1 q.2 aPrev a0))
    (fun _ ↦ qOk_qL1 (fun _ ↦ qOk_qCauseFn hok _ _ _ _ _ _ _)
      (fun _ ↦ qOk_qCauseFn hok _ _ _ _ _ _ _)) h

private lemma qToR_qInterEffect_le_one_of_qEffectLeOne {qMarg : B3 → B3 → B3 → Q}
    (hok : ∀ U a u, qOk (qMarg U a u)) {M V a0 : B3}
    (h : qEffectLeOne qMarg M V a0 = true) :
    qToR (qInterEffect M V qMarg a0) ≤ 1 :=
  qToR_qMinList_le_one_of_any (qPairs M V)
    (fun q ↦ qL1 V (qEffectFn qMarg M V M V a0) (qEffectFn qMarg M V q.1 q.2 a0))
    (fun _ ↦ qOk_qL1 (fun _ ↦ qOk_qEffectFn hok _ _ _ _ _ _)
      (fun _ ↦ qOk_qEffectFn hok _ _ _ _ _ _)) h

private lemma univ_witness_cause_pos :
    qEq (qInterCause (true, true, false) qSubMarginalGate (false, false, true)
      (toB3 gateXPrev) (toB3 gateX0)) qOne = true := by
  decide

private lemma univ_witness_effect_pos :
    qEq (qInterEffect (false, false, true) (true, true, false) qSubMarginalGate
      (toB3 gateX0)) qOne = true := by
  decide

private lemma univ_witness_cause_max :
    allB3Ne.all (fun V ↦
      qCauseLeOne qSubMarginalGate V (false, false, true)
        (toB3 gateXPrev) (toB3 gateX0)) = true := by
  decide

private lemma univ_witness_effect_max :
    allB3Ne.all (fun W ↦
      qEffectLeOne qSubMarginalGate (false, false, true) W (toB3 gateX0)) = true := by
  decide

private lemma univ_cuts_cause_le_zero :
    qCutsUniv.all (fun Y ↦
      qCauseZero (qCutSubMarginal (true, true, true) Y)
        (true, true, false) (false, false, true) (toB3 gateXPrev) (toB3 gateX0)) = true := by
  decide

private def qZeroSubCheck (qMarg : B3 → B3 → B3 → Q) (S : B3) : Bool :=
  let subs := allB3Ne.filter fun x ↦ mSubset x S
  subs.all fun M ↦
    (subs.all fun V ↦ qCauseZero qMarg V M (toB3 gateXPrev) (toB3 gateX0)) ||
    (subs.all fun W ↦ qEffectZero qMarg M W (toB3 gateX0))

private lemma proper_two_uncut_zero :
    qProperPairs2.all (qZeroSubCheck qSubMarginalGate) = true := by
  decide

private lemma cut_check_01_0 :
    qZeroSubCheck (qCutSubMarginal (true, true, false) (true, false, false))
      (true, true, false) = true := by decide

private lemma cut_check_01_1 :
    qZeroSubCheck (qCutSubMarginal (true, true, false) (false, true, false))
      (true, true, false) = true := by decide

private lemma cut_check_02_0 :
    qZeroSubCheck (qCutSubMarginal (true, false, true) (true, false, false))
      (true, false, true) = true := by decide

private lemma cut_check_02_2 :
    qZeroSubCheck (qCutSubMarginal (true, false, true) (false, false, true))
      (true, false, true) = true := by decide

private lemma cut_check_12_1 :
    qZeroSubCheck (qCutSubMarginal (false, true, true) (false, true, false))
      (false, true, true) = true := by decide

private lemma cut_check_12_2 :
    qZeroSubCheck (qCutSubMarginal (false, true, true) (false, false, true))
      (false, true, true) = true := by decide

private lemma proper_two_cuts_zero :
    qProperPairs2.all (fun S ↦
      (allB3Ne.filter (fun Y ↦ (Y != S) && mSubset Y S)).all fun Y ↦
        qZeroSubCheck (qCutSubMarginal S Y) S) = true := by
  simpa [qProperPairs2, allB3Ne, allB3, mNonempty, mSubset] using
    ⟨⟨cut_check_01_1, cut_check_01_0⟩,
     ⟨cut_check_02_2, cut_check_02_0⟩,
     ⟨cut_check_12_2, cut_check_12_1⟩⟩

private lemma mem_proper_pairs_of_ne_of_not_le_one (Z : Finset (Fin 3))
    (hne : Z ≠ Finset.univ) (hcard : ¬ Z.card ≤ 1) :
    mOf Z ∈ qProperPairs2 := by
  have hmem : ∀ A : Finset (Fin 3),
      (A ≠ Finset.univ → ¬ A.card ≤ 1 → mOf A ∈ qProperPairs2) := by
    decide
  exact hmem Z hne hcard

private lemma constellation_empty_of_qZeroSubCheck {P : Matrix FS3 FS3 ℝ}
    {qMarg : B3 → B3 → B3 → Q} (hok : ∀ U a u, qOk (qMarg U a u))
    (hMarg : ∀ U : Finset (Fin 3), ∀ a u,
      subMatrixMarginal P U (ofB3 a) (restrictSubsystem U (ofB3 u)) =
        qToR (qMarg (mOf U) a u))
    {S : Finset (Fin 3)} (hz : qZeroSubCheck qMarg (mOf S) = true) :
    constellationIn (fun V ↦ l1ProbDistMetric (SubsystemSpace Ω3 V)) P S gateXPrev gateX0 =
      ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rcases (mem_constellationIn_iff _ P S gateXPrev gateX0 e).mp he with ⟨hval, hpos, _⟩
  have hM : mOf e.1.mechanism ∈ allB3Ne.filter fun x ↦ mSubset x (mOf S) := by
    simp [mem_allB3Ne_iff, (mNonempty_iff _).mpr hval.1, (mSubset_iff _ _).mpr hval.2.1]
  have hV : mOf e.1.coreCause ∈ allB3Ne.filter fun x ↦ mSubset x (mOf S) := by
    simp [mem_allB3Ne_iff, (mNonempty_iff _).mpr hval.2.2.1.1,
      (mSubset_iff _ _).mpr hval.2.2.1.2.1]
  have hW : mOf e.1.coreEffect ∈ allB3Ne.filter fun x ↦ mSubset x (mOf S) := by
    simp [mem_allB3Ne_iff, (mNonempty_iff _).mpr hval.2.2.2.1.1,
      (mSubset_iff _ _).mpr hval.2.2.2.1.2.1]
  have hcheck := hz
  simp only [qZeroSubCheck, List.all_eq_true, Bool.or_eq_true] at hcheck
  rw [← ofB3_toB3 gateXPrev, ← ofB3_toB3 gateX0] at hpos
  rw [conceptIntegratedInfo_def, interCauseInfo_eq_q hok hMarg,
    interEffectInfo_eq_q hok hMarg] at hpos
  rcases hcheck _ hM with hC | hE
  · have hle := qToR_qInterCause_le_zero_of_qCauseZero hok (hC _ hV)
    linarith [min_le_left
      (qToR (qInterCause (mOf e.1.coreCause) qMarg (mOf e.1.mechanism)
        (toB3 gateXPrev) (toB3 gateX0)))
      (qToR (qInterEffect (mOf e.1.mechanism) (mOf e.1.coreEffect) qMarg (toB3 gateX0)))]
  · have hle := qToR_qInterEffect_le_zero_of_qEffectZero hok (hE _ hW)
    linarith [min_le_right
      (qToR (qInterCause (mOf e.1.coreCause) qMarg (mOf e.1.mechanism)
        (toB3 gateXPrev) (toB3 gateX0)))
      (qToR (qInterEffect (mOf e.1.mechanism) (mOf e.1.coreEffect) qMarg (toB3 gateX0)))]

/-- **Intended-domain non-vacuity witness for Chapter 2**: on the 3-bit deterministic logic-gate
network `(x₁ && x₂, x₀ == x₂, x₀ ^^ x₁)` over `Fin 3 → Bool` with the canonical $L^1$ repertoire
metric `l1ProbDistMetric`, Hausdorff constellation metric `constellationHausdorffMetric`, and
explicit bipartition edge-cutting matrices `cutTransitionMatrix`, the constellation of `Finset.univ`
at `(false, false, false) → (false, true, false)` contains `c₀ = ({0, 1}, {2}, {0, 1})`, satisfies
`Φ(Finset.univ) ≥ 1 / 2 > 0`, and makes `Finset.univ` a core complex (`IsCoreComplex`) beating
every overlapping proper subsystem (including all 2-element subsystems). -/
theorem exists_fin_three_constellation_and_coreComplex :
    let Ω : Fin 3 → Type := fun _ ↦ Bool
    let d : ∀ V : Finset (Fin 3), ProbDistMetric (SubsystemSpace Ω V) :=
      fun V ↦ l1ProbDistMetric (SubsystemSpace Ω V)
    let D : ∀ S : Finset (Fin 3), ConstellationMetric Ω S :=
      fun S ↦ constellationHausdorffMetric Ω S (l1ProbDistMetric _)
    ∃ (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (xPrev x0 : FullSpace Ω)
      (c₀ : Concept (Fin 3)),
      IsDeterministicMatrix P ∧
      (∀ S Y, IsStochasticMatrix (cutTransitionMatrix P S Y)) ∧
      (c₀, conceptRepertoireIn P Finset.univ c₀ xPrev x0) ∈
        constellationIn d P Finset.univ xPrev x0 ∧
      0 < integratedConceptualInfo D d P Finset.univ xPrev x0 ∧
      IsCoreComplex (fun S ↦ integratedConceptualInfo D d P S xPrev x0) Finset.univ := by
  let d : ∀ V : Finset (Fin 3), ProbDistMetric (SubsystemSpace Ω3 V) :=
    fun V ↦ l1ProbDistMetric (SubsystemSpace Ω3 V)
  let D : ∀ S : Finset (Fin 3), ConstellationMetric Ω3 S :=
    fun S ↦ constellationHausdorffMetric Ω3 S (l1ProbDistMetric _)
  let c₀ : Concept (Fin 3) := ⟨{0, 1}, {2}, {0, 1}⟩
  have hc_pos_ok : qOk (qInterCause (true, true, false) qSubMarginalGate (false, false, true)
      (toB3 gateXPrev) (toB3 gateX0)) :=
    qOk_qMinList _ fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      exact qOk_qL1 (fun _ ↦ qOk_qCauseFn qOk_qSubMarginalGate _ _ _ _ _ _ _)
        (fun _ ↦ qOk_qCauseFn qOk_qSubMarginalGate _ _ _ _ _ _ _)
  have hc_pos_r : qToR (qInterCause (true, true, false) qSubMarginalGate (false, false, true)
      (toB3 gateXPrev) (toB3 gateX0)) = 1 := by
    rw [← qToR_qOne]
    exact (qEq_iff hc_pos_ok qOk_qOne).mp univ_witness_cause_pos
  have he_pos_ok : qOk (qInterEffect (false, false, true) (true, true, false) qSubMarginalGate
      (toB3 gateX0)) :=
    qOk_qMinList _ fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      exact qOk_qL1 (fun _ ↦ qOk_qEffectFn qOk_qSubMarginalGate _ _ _ _ _ _)
        (fun _ ↦ qOk_qEffectFn qOk_qSubMarginalGate _ _ _ _ _ _)
  have he_pos_r : qToR (qInterEffect (false, false, true) (true, true, false) qSubMarginalGate
      (toB3 gateX0)) = 1 := by
    rw [← qToR_qOne]
    exact (qEq_iff he_pos_ok qOk_qOne).mp univ_witness_effect_pos
  have hP_pos : 0 < threeBitGateP gateXPrev gateX0 := by
    have h : threeBitNext gateXPrev = gateX0 := by ext i; fin_cases i <;> rfl
    simp [threeBitGateP, h]
  have hreach_pair : HasReachableCause threeBitGateP {0, 1} {0, 1} {2} gateXPrev gateX0 :=
    hasReachableCause_of_pos isDeterministicMatrix_threeBitGateP.1.nonneg _ _ _ hP_pos
  have hc_cause : IsCoreCauseIn d threeBitGateP Finset.univ {2} gateXPrev gateX0 {0, 1} := by
    refine ⟨by decide, Finset.subset_univ _, hreach_pair, fun V' hV' _ _ ↦ ?_⟩
    dsimp only [d]
    rw [← ofB3_toB3 gateXPrev, ← ofB3_toB3 gateX0,
      interCauseInfo_eq_q qOk_qSubMarginalGate subMatrixMarginal_threeBitGateP_eq_q,
      interCauseInfo_eq_q qOk_qSubMarginalGate subMatrixMarginal_threeBitGateP_eq_q,
      mOf_pair01, mOf_singleton2, hc_pos_r]
    have hVmem : mOf V' ∈ allB3Ne := (mem_allB3Ne_iff (mOf V')).mpr ((mNonempty_iff V').mpr hV')
    exact qToR_qInterCause_le_one_of_qCauseLeOne qOk_qSubMarginalGate
      (List.all_eq_true.mp univ_witness_cause_max (mOf V') hVmem)
  have hc_eff : IsCoreEffectIn d threeBitGateP Finset.univ {2} gateX0 {0, 1} := by
    refine ⟨by decide, Finset.subset_univ _, fun W' hW' _ ↦ ?_⟩
    dsimp only [d]
    rw [← ofB3_toB3 gateX0,
      interEffectInfo_eq_q qOk_qSubMarginalGate subMatrixMarginal_threeBitGateP_eq_q,
      interEffectInfo_eq_q qOk_qSubMarginalGate subMatrixMarginal_threeBitGateP_eq_q,
      mOf_pair01, mOf_singleton2, he_pos_r]
    have hWmem : mOf W' ∈ allB3Ne := (mem_allB3Ne_iff (mOf W')).mpr ((mNonempty_iff W').mpr hW')
    exact qToR_qInterEffect_le_one_of_qEffectLeOne qOk_qSubMarginalGate
      (List.all_eq_true.mp univ_witness_effect_max (mOf W') hWmem)
  have hreach : HasReachableCause threeBitGateP Finset.univ {0, 1} {2} gateXPrev gateX0 :=
    hasReachableCause_of_pos isDeterministicMatrix_threeBitGateP.1.nonneg _ _ _ hP_pos
  have hc_valid : IsValidConceptIn d threeBitGateP Finset.univ gateXPrev gateX0 c₀ :=
    ⟨by decide, Finset.subset_univ _, hc_cause, hc_eff, hreach⟩
  have hc_phi : 0 < conceptIntegratedInfo d threeBitGateP c₀ gateXPrev gateX0 := by
    dsimp only [d]
    rw [conceptIntegratedInfo_def, ← ofB3_toB3 gateXPrev, ← ofB3_toB3 gateX0,
      interCauseInfo_eq_q qOk_qSubMarginalGate subMatrixMarginal_threeBitGateP_eq_q,
      interEffectInfo_eq_q qOk_qSubMarginalGate subMatrixMarginal_threeBitGateP_eq_q,
      mOf_pair01, mOf_singleton2, hc_pos_r, he_pos_r]
    norm_num
  have hc_mem : (c₀, conceptRepertoireIn threeBitGateP Finset.univ c₀ gateXPrev gateX0) ∈
      constellationIn d threeBitGateP Finset.univ gateXPrev gateX0 :=
    (mem_constellationIn_iff d threeBitGateP Finset.univ gateXPrev gateX0 _).mpr
      ⟨hc_valid, hc_phi, rfl⟩
  have hPhi_ge : (1 / 2 : ℝ) ≤
      integratedConceptualInfo D d threeBitGateP Finset.univ gateXPrev gateX0 := by
    have hbp : (bipartitions (Finset.univ : Finset (Fin 3))).Nonempty := by
      rw [bipartitions_nonempty_iff]
      decide
    rw [integratedConceptualInfo_def, dite_eq_left hbp, Finset.le_min'_iff]
    rintro _ hy
    rcases Finset.mem_image.mp hy with ⟨Y, hY, rfl⟩
    refine half_le_constellationHausdorffMetric_of_not_fst _ hc_mem fun e₂ he₂ ↦ ?_
    intro hc_eq
    rcases (mem_constellationIn_iff _ _ _ _ _ e₂).mp he₂ with ⟨_, hpos2, _⟩
    rcases mem_bipartitions.mp hY with ⟨hYne, hYnonempty, _⟩
    have hYm : mOf Y ∈ qCutsUniv := by
      simp only [qCutsUniv, List.mem_filter, mem_allB3Ne_iff, bne_iff_ne]
      exact ⟨(mNonempty_iff Y).mpr hYnonempty, fun h ↦ hYne (mOf_inj.mp (h.trans mOf_univ.symm))⟩
    have hle_q := List.all_eq_true.mp univ_cuts_cause_le_zero (mOf Y) hYm
    have hcut_cause_le :
        interCauseInfo {0, 1} (d {0, 1})
          (cutTransitionMatrix threeBitGateP Finset.univ Y) {2} gateXPrev gateX0 ≤ 0 := by
      dsimp only [d]
      rw [← ofB3_toB3 gateXPrev, ← ofB3_toB3 gateX0]
      rw [interCauseInfo_eq_q (qOk_qCutSubMarginal _ _)
          (subMatrixMarginal_cut_eq_q Finset.univ Y),
        mOf_univ, mOf_pair01, mOf_singleton2]
      exact qToR_qInterCause_le_zero_of_qCauseZero (qOk_qCutSubMarginal _ _) hle_q
    have hle_zero : conceptIntegratedInfo d
        (cutTransitionMatrix threeBitGateP Finset.univ Y) e₂.1 gateXPrev gateX0 ≤ 0 := by
      rw [conceptIntegratedInfo_def, ← hc_eq]
      exact (min_le_left _ _).trans hcut_cause_le
    linarith
  refine ⟨threeBitGateP, gateXPrev, gateX0, c₀, isDeterministicMatrix_threeBitGateP,
    fun S Y ↦ isStochasticMatrix_cutTransitionMatrix isDeterministicMatrix_threeBitGateP.1 S Y,
    hc_mem, by linarith, Finset.univ_nonempty, fun Z _ hZne ↦ ?_⟩
  dsimp only
  by_cases hcard : Z.card ≤ 1
  · rw [integratedConceptualInfo_eq_zero_of_card_le_one D d threeBitGateP hcard gateXPrev gateX0]
    linarith
  · have hZ2 : mOf Z ∈ qProperPairs2 := mem_proper_pairs_of_ne_of_not_le_one Z hZne hcard
    have huncut : constellationIn d threeBitGateP Z gateXPrev gateX0 = ∅ :=
      constellation_empty_of_qZeroSubCheck qOk_qSubMarginalGate subMatrixMarginal_threeBitGateP_eq_q
        (List.all_eq_true.mp proper_two_uncut_zero (mOf Z) hZ2)
    have hcuts_all := List.all_eq_true.mp proper_two_cuts_zero (mOf Z) hZ2
    have hZ_bp : (bipartitions Z).Nonempty := by
      rw [bipartitions_nonempty_iff]
      omega
    have hPhi_Z : integratedConceptualInfo D d threeBitGateP Z gateXPrev gateX0 = 0 := by
      rw [integratedConceptualInfo_def, dite_eq_left hZ_bp]
      have hall : ∀ y ∈ (bipartitions Z).image (fun Y ↦ (D Z)
          (constellationIn d threeBitGateP Z gateXPrev gateX0)
          (constellationIn d (cutTransitionMatrix threeBitGateP Z Y) Z gateXPrev gateX0)),
          y = 0 := by
        rintro _ hy
        rcases Finset.mem_image.mp hy with ⟨Y, hY, rfl⟩
        rcases mem_bipartitions.mp hY with ⟨hYZ, hYne, hYS⟩
        have hYmem : mOf Y ∈ allB3Ne.filter fun Y' ↦ (Y' != mOf Z) && mSubset Y' (mOf Z) := by
          simp only [List.mem_filter, mem_allB3Ne_iff, Bool.and_eq_true, bne_iff_ne]
          exact ⟨(mNonempty_iff Y).mpr hYne,
            ⟨fun h ↦ hYZ (mOf_inj.mp h), (mSubset_iff Y Z).mpr hYS⟩⟩
        have hcut_empty := constellation_empty_of_qZeroSubCheck (qOk_qCutSubMarginal _ _)
          (subMatrixMarginal_cut_eq_q Z Y)
          (List.all_eq_true.mp hcuts_all (mOf Y) hYmem)
        rw [huncut, hcut_empty]
        exact (D Z).self_eq_zero ∅
      apply le_antisymm
      · obtain ⟨Y, hY⟩ := hZ_bp
        exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hY)).trans_eq
          (hall _ (Finset.mem_image_of_mem _ hY))
      · rw [Finset.le_min'_iff]
        intro y hy
        rw [hall y hy]
    linarith

end Chapter2Witness

end Papers.arxiv_2605_12536

end
