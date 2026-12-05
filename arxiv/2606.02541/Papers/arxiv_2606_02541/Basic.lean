module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Zach Hunter, "Three-color van
   der Waerden numbers grow super-exponentially", arXiv:2606.02541,
   https://arxiv.org/abs/2606.02541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IteratedLog
public import PaperLib.Combinatorics.Ramsey.GallaiArithProg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs

import PaperLib.Combinatorics.HypergraphRegularity.RemovalConsequences
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations, AP-Free Colorings, and Canonical van der Waerden Numbers

Foundational definitions and preliminary results for Jacob Fox and Zach Hunter,
*Three-color van der Waerden numbers grow super-exponentially* (`arXiv:2606.02541`),
formalized under standard Lean axioms:

1. **Tower and iterated logarithm**: `tower`, `logStarReal`, `logStar` (defined via
   `Real.iteratedLog`), monotonicity, unboundedness (`forall_exists_lt_logStar`),
   `tower_le_of_add_lt_logStar`, and the parameter bridge `exists_logStar_bound_for_superexp`.
2. **Abelian group APs and `k`-AP-freeness**: `IsKAPFree`, `IsKAPFreeColoring`, translation,
   `AddEquiv`, and product invariances, `ap_injective_of_no_small_prime_factor`,
   `card_image_ap_eq_of_no_small_prime_factor`, and `lt_vanDerWaerden_of_isKAPFreeColoring_zmod`.
3. **Canonical van der Waerden numbers**: `IsCanonicalAPRamsey`, existence for all `k` via
   Szemerédi's theorem (`exists_isCanonicalAPRamsey`), `canonicalVanDerWaerden`, small values
   `0, 1, 2`, monotonicity, and the elementary lower bound `w(k; k - 1) ≤ H(k)`.

## Main declarations

- `Papers.arxiv_2606_02541.tower`, `Papers.arxiv_2606_02541.logStarReal`,
  `Papers.arxiv_2606_02541.logStar`, `Papers.arxiv_2606_02541.exists_logStar_bound_for_superexp`
- `Papers.arxiv_2606_02541.IsKAPFree`, `Papers.arxiv_2606_02541.IsKAPFreeColoring`,
  `Papers.arxiv_2606_02541.ap_injective_of_no_small_prime_factor`,
  `Papers.arxiv_2606_02541.lt_vanDerWaerden_of_isKAPFreeColoring_zmod`
- `Papers.arxiv_2606_02541.IsCanonicalAPRamsey`,
  `Papers.arxiv_2606_02541.exists_isCanonicalAPRamsey`,
  `Papers.arxiv_2606_02541.canonicalVanDerWaerden`,
  `Papers.arxiv_2606_02541.vanDerWaerden_sub_one_le_canonicalVanDerWaerden`

## Source correspondence

- `main_5_.tex` (Sections 1, 2, and 5):
  - Iterated logarithm `log* k` (Section 1, L232; Section 5, L558): `logStar`,
    `exists_logStar_bound_for_superexp`.
  - Canonical van der Waerden number `H(k)` and `H(k) ≥ w(k; k - 1)` (Section 1.1, L253):
    `IsCanonicalAPRamsey`, `exists_isCanonicalAPRamsey`, `canonicalVanDerWaerden`,
    `vanDerWaerden_sub_one_le_canonicalVanDerWaerden`.
  - Abelian group `k`-AP-freeness and cyclic lower-bound bridge (Sections 2 and 5):
    `IsKAPFree`, `IsKAPFreeColoring`, `lt_vanDerWaerden_of_isKAPFreeColoring_zmod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02541

/-! ### 1. Tower and iterated logarithm -/

section TowerAndLogStar

/-- Base-`2` exponential tower: `tower 0 x = x`, `tower (n + 1) x = 2 ^ tower n x`. -/
noncomputable def tower : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => (2 : ℝ) ^ (tower n x)

/-- Definitional formula for `tower`. -/
theorem tower_def (n : ℕ) (x : ℝ) : tower n x = Nat.rec x (fun _ acc ↦ (2 : ℝ) ^ acc) n := by
  induction n with | zero => rfl | succ _ ih => simp only [tower, ih]

/-- Base case `tower 0 x = x`. -/
@[simp, grind =] theorem tower_zero (x : ℝ) : tower 0 x = x := rfl

/-- Recursive step `tower (n + 1) x = (2 : ℝ) ^ (tower n x)`. -/
@[simp, grind =] theorem tower_succ (n : ℕ) (x : ℝ) :
    tower (n + 1) x = (2 : ℝ) ^ (tower n x) := rfl

/-- Composition of tower heights: `tower m (tower n x) = tower (m + n) x`. -/
theorem tower_add (m n : ℕ) (x : ℝ) : tower m (tower n x) = tower (m + n) x := by
  induction m with | zero => simp | succ m ih => simp [ih, Nat.succ_add]

private lemma lt_two_rpow_self (y : ℝ) : y < (2 : ℝ) ^ y := by
  by_cases hy : 0 ≤ y
  · have hyn := Nat.lt_floor_add_one y
    have hpow : (Nat.floor y : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.floor y := by
      exact_mod_cast Nat.lt_two_pow_self (n := Nat.floor y)
    have hle := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hy)
    have hrpow : (2 : ℝ) ^ Nat.floor y = (2 : ℝ) ^ (Nat.floor y : ℝ) := by simp
    linarith
  · exact lt_trans (not_le.mp hy) (Real.rpow_pos_of_pos zero_lt_two y)

/-- Positivity of `tower n x` whenever `0 < x`. -/
theorem tower_pos_of_pos {n : ℕ} {x : ℝ} (hx : 0 < x) : 0 < tower n x := by
  induction n with | zero => exact hx | succ _ _ => exact Real.rpow_pos_of_pos zero_lt_two _

/-- Positivity of `tower n x` for `1 ≤ n` and arbitrary `x : ℝ`. -/
theorem tower_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 0 < tower n x := by
  cases n with | zero => omega | succ _ => exact Real.rpow_pos_of_pos zero_lt_two _

/-- Preservation of `1 ≤ x` under `tower n`. -/
theorem one_le_tower {n : ℕ} {x : ℝ} (hx : 1 ≤ x) : 1 ≤ tower n x := by
  induction n with | zero => exact hx | succ _ ih => exact Real.one_le_rpow one_le_two (by linarith)

/-- Lower bound `x ≤ tower n x`. -/
theorem le_tower (n : ℕ) (x : ℝ) : x ≤ tower n x := by
  induction n with | zero => simp | succ _ ih => exact le_trans ih (lt_two_rpow_self _).le

/-- Strict lower bound `x < tower n x` whenever `1 ≤ n`. -/
theorem lt_tower_of_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : x < tower n x := by
  cases n with | zero => omega | succ m => exact lt_of_le_of_lt (le_tower m x) (lt_two_rpow_self _)

/-- Monotonicity of `tower` in the height `n`. -/
theorem tower_mono_left {m n : ℕ} (hmn : m ≤ n) (x : ℝ) : tower m x ≤ tower n x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; rw [add_comm, ← tower_add]; exact le_tower d _

/-- Strict monotonicity of `tower` in the height `n`. -/
theorem tower_strictMono_left {m n : ℕ} (hmn : m < n) (x : ℝ) : tower m x < tower n x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  rw [Nat.add_assoc, add_comm m (d + 1), ← tower_add]; exact lt_tower_of_pos (by omega) _

/-- Monotonicity of `tower` in the base argument `x`. -/
theorem tower_mono_right (n : ℕ) {x y : ℝ} (hxy : x ≤ y) : tower n x ≤ tower n y := by
  induction n with
  | zero => exact hxy
  | succ _ ih => exact Real.rpow_le_rpow_of_exponent_le one_le_two ih

/-- Strict monotonicity of `tower` in the base argument `x`. -/
theorem tower_strictMono_right (n : ℕ) {x y : ℝ} (hxy : x < y) : tower n x < tower n y := by
  induction n with
  | zero => exact hxy
  | succ _ ih => exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two ih

private lemma iteratedLog_succ_right (t : ℕ) (x : ℝ) :
    Real.iteratedLog (t + 1) x = Real.iteratedLog t (Real.log x) := by
  simpa [Real.iteratedLog_one] using Real.iteratedLog_add t 1 x

/-- For every real `x`, iterating `Real.log` eventually produces a value at most `1`. -/
theorem exists_iteratedLog_le_one (x : ℝ) : ∃ t : ℕ, Real.iteratedLog t x ≤ 1 := by
  by_contra h; push Not at h
  have hbound : ∀ t : ℕ, Real.iteratedLog t x ≤ x - (t : ℝ) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one (h t))
      rw [Real.iteratedLog_succ]; push_cast; linarith
  have ht := le_trans (le_max_left x 0) (Nat.le_ceil (max x 0))
  exact (not_le_of_gt (h (Nat.ceil (max x 0)))) (le_trans (hbound _) (by linarith))

/-- Real-argument iterated logarithm `logStarReal x`: least `t` with `Real.iteratedLog t x ≤ 1`. -/
noncomputable def logStarReal (x : ℝ) : ℕ := Nat.find (exists_iteratedLog_le_one x)

/-- Definitional formula for `logStarReal`. -/
theorem logStarReal_def (x : ℝ) : logStarReal x = Nat.find (exists_iteratedLog_le_one x) := rfl

/-- Attainment of `≤ 1` at `logStarReal x`. -/
theorem iteratedLog_logStarReal_le_one (x : ℝ) : Real.iteratedLog (logStarReal x) x ≤ 1 :=
  Nat.find_spec (exists_iteratedLog_le_one x)

/-- Strict lower bound `1 < Real.iteratedLog t x` before `logStarReal x`. -/
theorem lt_iteratedLog_of_lt_logStarReal {x : ℝ} {t : ℕ} (ht : t < logStarReal x) :
    1 < Real.iteratedLog t x := by
  by_contra hle; push Not at hle
  have hmin : logStarReal x ≤ t := Nat.find_min' (exists_iteratedLog_le_one x) hle; omega

/-- Threshold equivalence `logStarReal x ≤ t ↔ ∃ s ≤ t, Real.iteratedLog s x ≤ 1`. -/
@[simp, grind =] theorem logStarReal_le_iff {x : ℝ} {t : ℕ} :
    logStarReal x ≤ t ↔ ∃ s ≤ t, Real.iteratedLog s x ≤ 1 :=
  ⟨fun h ↦ ⟨logStarReal x, h, iteratedLog_logStarReal_le_one x⟩,
   fun ⟨_, hst, hs⟩ ↦ le_trans (Nat.find_min' (exists_iteratedLog_le_one x) hs) hst⟩

/-- Strict lower-bound equivalence for `logStarReal`. -/
theorem lt_logStarReal_iff {x : ℝ} {t : ℕ} :
    t < logStarReal x ↔ ∀ s ≤ t, 1 < Real.iteratedLog s x := by
  rw [← not_le, logStarReal_le_iff]; push Not; rfl

private lemma logStarReal_le_of_le_of_iteratedLog_le_one :
    ∀ (t : ℕ) {x y : ℝ}, 0 < x → x ≤ y → Real.iteratedLog t y ≤ 1 → logStarReal x ≤ t := by
  intro t; induction t with
  | zero =>
    exact fun _ hxy hy ↦ logStarReal_le_iff.mpr ⟨0, le_rfl, le_trans hxy (by simpa using hy)⟩
  | succ t ih =>
    intro x y hx hxy hy; by_cases hx1 : x ≤ 1
    · exact logStarReal_le_iff.mpr ⟨0, Nat.zero_le _, by simpa using hx1⟩
    · push Not at hx1
      have hy' : Real.iteratedLog t (Real.log y) ≤ 1 := by rwa [← iteratedLog_succ_right]
      obtain ⟨s, hst, hs⟩ := logStarReal_le_iff.mp
        (ih (Real.log_pos hx1) (Real.log_le_log hx hxy) hy')
      rw [← iteratedLog_succ_right] at hs
      exact logStarReal_le_iff.mpr ⟨s + 1, Nat.succ_le_succ hst, hs⟩

/-- Monotonicity of `logStarReal` on `(0, ∞)`. -/
theorem logStarReal_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logStarReal x ≤ logStarReal y :=
  logStarReal_le_of_le_of_iteratedLog_le_one (logStarReal y) hx hxy
    (iteratedLog_logStarReal_le_one y)

/-- Iterated natural logarithm `log^* k` on natural numbers. -/
noncomputable def logStar (k : ℕ) : ℕ := logStarReal (k : ℝ)

/-- Definitional formula for `logStar`. -/
theorem logStar_def (k : ℕ) : logStar k = logStarReal (k : ℝ) := rfl

/-- Threshold equivalence for `logStar`. -/
@[simp, grind =] theorem logStar_le_iff {k t : ℕ} :
    logStar k ≤ t ↔ ∃ s ≤ t, Real.iteratedLog s (k : ℝ) ≤ 1 := logStarReal_le_iff

/-- Strict lower-bound equivalence for `logStar`. -/
theorem lt_logStar_iff {k t : ℕ} : t < logStar k ↔ ∀ s ≤ t, 1 < Real.iteratedLog s (k : ℝ) :=
  lt_logStarReal_iff

/-- Monotonicity of `logStar` for `1 ≤ m ≤ n`. -/
theorem logStar_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : logStar m ≤ logStar n :=
  logStarReal_mono (by exact_mod_cast hm) (by exact_mod_cast hmn)

/-- Base value `logStar 0 = 0`. -/
@[simp] theorem logStar_zero : logStar 0 = 0 :=
  Nat.eq_zero_of_le_zero (logStar_le_iff.mpr ⟨0, le_rfl, by simp⟩)

/-- Base value `logStar 1 = 0`. -/
@[simp] theorem logStar_one : logStar 1 = 0 :=
  Nat.eq_zero_of_le_zero (logStar_le_iff.mpr ⟨0, le_rfl, by simp⟩)

private lemma iteratedLog_lt_tower_sub {n : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hy : y < tower n x) :
    ∀ t ≤ n, t < logStarReal y → Real.iteratedLog t y < tower (n - t) x := by
  intro t; induction t with
  | zero => intro _ _; simpa using hy
  | succ t ih =>
    intro htn htl; have htl' := lt_of_le_of_lt (Nat.le_succ t) htl
    have hpos := lt_trans zero_lt_one (lt_iteratedLog_of_lt_logStarReal htl')
    let z := tower (n - (t + 1)) x
    have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one (one_le_tower hx)
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num); linarith
    have hlt_pow : Real.iteratedLog t y < (2 : ℝ) ^ z := by
      simpa [z, show n - t = (n - (t + 1)) + 1 by omega, tower_succ] using ih (by omega) htl'
    rw [Real.iteratedLog_succ]
    calc Real.log (Real.iteratedLog t y) < Real.log ((2 : ℝ) ^ z) := Real.log_lt_log hpos hlt_pow
      _ = z * Real.log 2 := Real.log_rpow zero_lt_two z
      _ < z * 1 := mul_lt_mul_of_pos_left hlog2 hz0
      _ = tower (n - (t + 1)) x := by simp [z]

/-- If `n + logStarReal x < logStar k` (with `1 ≤ x`), then `tower n x ≤ k`. -/
theorem tower_le_of_add_lt_logStar {n k : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (h : n + logStarReal x < logStar k) : tower n x ≤ (k : ℝ) := by
  by_contra hk; push Not at hk
  have hn_lt : n < logStarReal (k : ℝ) := by rw [logStar_def] at h; omega
  have hlt_x : Real.iteratedLog n (k : ℝ) < x := by
    simpa using iteratedLog_lt_tower_sub hx hk n le_rfl hn_lt
  have hpos_n := lt_trans zero_lt_one (lt_iteratedLog_of_lt_logStarReal hn_lt)
  obtain ⟨s, _, hs_one⟩ := logStarReal_le_iff.mp (logStarReal_mono hpos_n hlt_x.le)
  have hle_k : logStar k ≤ s + n :=
    logStar_le_iff.mpr ⟨s + n, le_rfl, by simpa [Real.iteratedLog_add] using hs_one⟩
  omega

/-- Unboundedness of `logStar`: for every `M : ℕ`, `M < logStar k` for all large `k`. -/
theorem forall_exists_lt_logStar (M : ℕ) : ∃ K₀ : ℕ, ∀ k ≥ K₀, M < logStar k := by
  refine ⟨Nat.ceil (Real.iteratedExp (M + 2) 1), fun k hk ↦ ?_⟩
  have hk_real : Real.iteratedExp (M + 2) 1 ≤ (k : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
  rw [lt_logStar_iff]
  intro s hsM
  have h1_lt : 1 < Real.iteratedExp (M + 2 - s) 1 :=
    lt_of_le_of_lt (Real.one_le_iteratedExp_one 0)
      (Real.iteratedExp_lt_of_lt (by omega : 0 < M + 2 - s) 1)
  have hmono : Real.iteratedLog s (Real.iteratedExp (M + 2) 1) ≤ Real.iteratedLog s (k : ℝ) := by
    have hexp0 : Real.iteratedExp s 0 < Real.iteratedExp (M + 2) 1 :=
      (Real.iteratedExp_zero_lt_one s).trans_le
        (Real.iteratedExp_le_of_le (by omega : s ≤ M + 2) 1)
    exact Real.monotoneOn_iteratedLog s hexp0 (hexp0.trans_le hk_real) hk_real
  rw [Real.iteratedLog_iteratedExp_of_le (by omega : s ≤ M + 2) 1] at hmono
  exact lt_of_lt_of_le h1_lt hmono

/-- Parameter bridge for the super-exponential lower bound: for any `ε : ℝ`, for all large `k`,
`b = ⌊(logStar k) / 3.5⌋` gives `1 ≤ b`, `tower (3 * b) (ε⁻¹) ≤ k`, `(logStar k) / 4 ≤ 0.9 * b`. -/
theorem exists_logStar_bound_for_superexp (ε : ℝ) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      let b := Nat.floor ((logStar k : ℝ) / 3.5)
      1 ≤ b ∧ tower (3 * b) (ε⁻¹) ≤ (k : ℝ) ∧ (logStar k : ℝ) / 4 ≤ 0.9 * (b : ℝ) := by
  let C := logStarReal (max 1 (ε⁻¹))
  obtain ⟨K₀, hK₀⟩ := forall_exists_lt_logStar (140 + 7 * C)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hL := hK₀ k hk
  have hL140 : (140 : ℝ) ≤ (logStar k : ℝ) := by exact_mod_cast (by omega : 140 ≤ logStar k)
  have hLC : (140 : ℝ) + 7 * (C : ℝ) < (logStar k : ℝ) := by exact_mod_cast hL
  have h35 : (logStar k : ℝ) / 3.5 = (2 : ℝ) / 7 * (logStar k : ℝ) := by
    norm_num [div_eq_mul_inv]; ring
  let b := Nat.floor ((logStar k : ℝ) / 3.5)
  have hb_eq : b = Nat.floor ((2 : ℝ) / 7 * (logStar k : ℝ)) := by simp only [b, h35]
  have hfloor : (b : ℝ) ≤ (2 : ℝ) / 7 * (logStar k : ℝ) := by
    rw [hb_eq]; exact Nat.floor_le (by positivity)
  have hlt_floor : (2 : ℝ) / 7 * (logStar k : ℝ) < (b : ℝ) + 1 := by
    rw [hb_eq]; exact Nat.lt_floor_add_one _
  have hb1 : 1 ≤ b := Nat.floor_pos.mpr (by rw [h35]; linarith)
  have h3b_add : 3 * b + C < logStar k :=
    by exact_mod_cast (by push_cast; linarith : ((3 * b + C : ℕ) : ℝ) < (logStar k : ℝ))
  have htower := le_trans (tower_mono_right (3 * b) (le_max_right 1 (ε⁻¹)))
    (tower_le_of_add_lt_logStar (le_max_left 1 (ε⁻¹)) h3b_add)
  have h09 : (logStar k : ℝ) / 4 ≤ 0.9 * (b : ℝ) := by
    rw [show (0.9 : ℝ) = 9 / 10 by norm_num]; linarith
  exact ⟨hb1, htower, h09⟩

end TowerAndLogStar

/-! ### 2. Abelian group arithmetic progressions and `k`-AP-freeness -/

section AbelianGroupAP

/-- `S` in a commutative additive monoid is `k`-AP-free if it contains no `a, ..., a + (k-1)•d`
with `d ≠ 0`. -/
def IsKAPFree {G : Type*} [AddCommMonoid G] (k : ℕ) (S : Set G) : Prop :=
  ∀ a d : G, d ≠ 0 → ∃ j : Fin k, a + j.1 • d ∉ S

/-- Definitional formula for `IsKAPFree`. -/
theorem isKAPFree_def {G : Type*} [AddCommMonoid G] (k : ℕ) (S : Set G) :
    IsKAPFree k S = (∀ a d : G, d ≠ 0 → ∃ j : Fin k, a + j.1 • d ∉ S) := rfl

/-- Unfolding equivalence for `IsKAPFree`. -/
@[simp, grind =] theorem isKAPFree_iff {G : Type*} [AddCommMonoid G] {k : ℕ} {S : Set G} :
    IsKAPFree k S ↔ ∀ a d : G, d ≠ 0 → ∃ j : Fin k, a + j.1 • d ∉ S := Iff.rfl

/-- Natural-number characterization of `IsKAPFree` on `Set ℕ`. -/
theorem isKAPFree_nat_iff {k : ℕ} {S : Set ℕ} :
    IsKAPFree k S ↔ ∀ a d : ℕ, 0 < d → ∃ j < k, a + j * d ∉ S :=
  ⟨fun h a d hd ↦
    let ⟨j, hj⟩ := h a d (Nat.ne_of_gt hd); ⟨j.1, j.2, by simpa [nsmul_eq_mul] using hj⟩,
   fun h a d hd ↦
    let ⟨j, hj, hm⟩ := h a d (Nat.pos_of_ne_zero hd); ⟨⟨j, hj⟩, by simpa [nsmul_eq_mul] using hm⟩⟩

/-- The empty set is `k`-AP-free whenever `1 ≤ k`. -/
theorem isKAPFree_empty {G : Type*} [AddCommMonoid G] {k : ℕ} (hk : 1 ≤ k) :
    IsKAPFree k (∅ : Set G) := fun _ _ _ ↦ ⟨⟨0, hk⟩, Set.notMem_empty _⟩

/-- Heredity of `IsKAPFree` to subsets. -/
theorem IsKAPFree.subset {G : Type*} [AddCommMonoid G] {k : ℕ} {S T : Set G}
    (hST : S ⊆ T) (hT : IsKAPFree k T) : IsKAPFree k S := fun a d hd ↦
  let ⟨j, hj⟩ := hT a d hd; ⟨j, fun hm ↦ hj (hST hm)⟩

/-- Monotonicity of `IsKAPFree` in the progression length `k`. -/
theorem IsKAPFree.mono {G : Type*} [AddCommMonoid G] {k₁ k₂ : ℕ} {S : Set G}
    (hk : k₁ ≤ k₂) (h : IsKAPFree k₁ S) : IsKAPFree k₂ S := fun a d hd ↦
  let ⟨j, hj⟩ := h a d hd; ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, hj⟩

/-- Translation invariance of `IsKAPFree` in an `AddCommGroup`. -/
theorem isKAPFree_image_addLeft {G : Type*} [AddCommGroup G] {k : ℕ} (t : G) (S : Set G) :
    IsKAPFree k ((fun x ↦ t + x) '' S) ↔ IsKAPFree k S := by
  refine ⟨fun h a d hd ↦ ?_, fun h a d hd ↦ ?_⟩
  · obtain ⟨j, hj⟩ := h (t + a) d hd; exact ⟨j, fun ha ↦ hj ⟨a + j.1 • d, ha, by abel_nf⟩⟩
  · obtain ⟨j, hj⟩ := h (a - t) d hd; refine ⟨j, ?_⟩; rintro ⟨y, hy, hyEq⟩
    exact hj ((add_left_cancel (by calc t + y = a + j.1 • d := hyEq
      _ = t + ((a - t) + j.1 • d) := by abel_nf) : y = (a - t) + j.1 • d) ▸ hy)

/-- Finset-level translation preservation of `IsKAPFree` in an `AddCommGroup`. -/
theorem isKAPFree_finset_image_addLeft {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (t : G) {S : Finset G} (hS : IsKAPFree k (S : Set G)) :
    IsKAPFree k ((S.image (t + ·) : Finset G) : Set G) := by
  rw [Finset.coe_image]; exact (isKAPFree_image_addLeft t (S : Set G)).mpr hS

/-- Shifting a subset of `ℕ` upward preserves `IsKAPFree` whenever `1 ≤ k`. -/
theorem isKAPFree_image_add_nat {k c : ℕ} (hk : 1 ≤ k) {S : Set ℕ} (hS : IsKAPFree k S) :
    IsKAPFree k ((fun x ↦ x + c) '' S) := by
  rw [isKAPFree_nat_iff] at hS ⊢; intro a d hd
  by_cases ha : a ∈ (fun x ↦ x + c) '' S
  · obtain ⟨a', _, ha_eq⟩ := ha; obtain ⟨j, hj, hmem⟩ := hS a' d hd
    refine ⟨j, hj, ?_⟩; rintro ⟨y, hy, hyEq⟩
    exact hmem ((by dsimp only at ha_eq hyEq; omega : y = a' + j * d) ▸ hy)
  · exact ⟨0, hk, by simpa using ha⟩

/-- Pushforward invariance of `IsKAPFree` along an `AddEquiv`. -/
theorem isKAPFree_image_addEquiv {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] {k : ℕ}
    (e : G ≃+ H) (S : Set G) : IsKAPFree k (e '' S) ↔ IsKAPFree k S := by
  refine ⟨fun h a d hd ↦ ?_, fun h a d hd ↦ ?_⟩
  · obtain ⟨j, hj⟩ := h (e a) (e d) (fun h0 ↦ hd (e.injective (by simpa using h0)))
    exact ⟨j, fun hm ↦ hj ⟨a + j.1 • d, hm, by simp⟩⟩
  · obtain ⟨j, hj⟩ := h (e.symm a) (e.symm d) (fun h0 ↦ hd (e.symm.injective (by simpa using h0)))
    refine ⟨j, ?_⟩; rintro ⟨y, hy, hyEq⟩
    exact hj ((e.injective (by simp [hyEq]) : y = e.symm a + j.1 • e.symm d) ▸ hy)

/-- Pullback invariance of `IsKAPFree` along an `AddEquiv`. -/
theorem isKAPFree_preimage_addEquiv {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] {k : ℕ}
    (e : G ≃+ H) (T : Set H) : IsKAPFree k (e ⁻¹' T) ↔ IsKAPFree k T := by
  have h : e '' (e ⁻¹' T) = T := e.toEquiv.image_preimage T
  simpa [h] using (isKAPFree_image_addEquiv e (e ⁻¹' T)).symm

/-- Finset-level preservation of `IsKAPFree` under `Finset.map e.toEquiv.toEmbedding`. -/
theorem isKAPFree_finset_map_addEquiv {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] {k : ℕ}
    (e : G ≃+ H) {S : Finset G} (hS : IsKAPFree k (S : Set G)) :
    IsKAPFree k ((S.map e.toEquiv.toEmbedding : Finset H) : Set H) := by
  rw [Finset.coe_map]; exact (isKAPFree_image_addEquiv e (S : Set G)).mpr hS

/-- Product sets in indexed products are `k`-AP-free when each coordinate set is `k`-AP-free. -/
theorem isKAPFree_pi {ι : Type*} {G : ι → Type*} [∀ i, AddCommMonoid (G i)] {k : ℕ}
    (S : ∀ i, Set (G i)) (hS : ∀ i, IsKAPFree k (S i)) :
    IsKAPFree k {x : ∀ i, G i | ∀ i, x i ∈ S i} := by
  intro a d hd
  obtain ⟨i, hi⟩ : ∃ i : ι, d i ≠ 0 := by by_contra h0; push Not at h0; exact hd (funext h0)
  obtain ⟨j, hj⟩ := hS i (a i) (d i) hi; exact ⟨j, fun hm ↦ hj (by simpa using hm i)⟩

/-- A coloring `c : G → κ` is `k`-AP-free if every color class is `k`-AP-free. -/
def IsKAPFreeColoring {G κ : Type*} [AddCommMonoid G] (k : ℕ) (c : G → κ) : Prop :=
  ∀ i : κ, IsKAPFree k {x : G | c x = i}

/-- Definitional formula for `IsKAPFreeColoring`. -/
theorem isKAPFreeColoring_def {G κ : Type*} [AddCommMonoid G] (k : ℕ) (c : G → κ) :
    IsKAPFreeColoring k c = (∀ i : κ, IsKAPFree k {x : G | c x = i}) := rfl

/-- Unfolding equivalence for `IsKAPFreeColoring`. -/
@[simp, grind =] theorem isKAPFreeColoring_iff {G κ : Type*} [AddCommMonoid G]
    {k : ℕ} {c : G → κ} :
    IsKAPFreeColoring k c ↔ ∀ i : κ, IsKAPFree k {x : G | c x = i} := Iff.rfl

/-- Alternative characterization of `IsKAPFreeColoring` for `1 ≤ k` without fixing `i`. -/
theorem isKAPFreeColoring_iff_forall {G κ : Type*} [AddCommMonoid G] {k : ℕ} (hk : 1 ≤ k)
    {c : G → κ} :
    IsKAPFreeColoring k c ↔ ∀ a d : G, d ≠ 0 → ∃ j : Fin k, c (a + j.1 • d) ≠ c a := by
  refine ⟨fun h a d hd ↦ h (c a) a d hd, fun h i a d hd ↦ ?_⟩
  by_cases hca : c a = i
  · obtain ⟨j, hj⟩ := h a d hd; exact ⟨j, by rwa [hca] at hj⟩
  · exact ⟨⟨0, hk⟩, by simpa using hca⟩

/-- Monotonicity of `IsKAPFreeColoring` in the progression length `k`. -/
theorem IsKAPFreeColoring.mono {G κ : Type*} [AddCommMonoid G] {k₁ k₂ : ℕ} {c : G → κ}
    (hk : k₁ ≤ k₂) (hc : IsKAPFreeColoring k₁ c) : IsKAPFreeColoring k₂ c := fun i ↦ (hc i).mono hk

/-- Invariance of `IsKAPFreeColoring` under composition with an `AddEquiv`. -/
theorem isKAPFreeColoring_comp_addEquiv {G H κ : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {k : ℕ} (e : G ≃+ H) (c : H → κ) : IsKAPFreeColoring k (c ∘ e) ↔ IsKAPFreeColoring k c :=
  ⟨fun h i ↦ (isKAPFree_preimage_addEquiv e {y : H | c y = i}).mp (h i),
   fun h i ↦ (isKAPFree_preimage_addEquiv e {y : H | c y = i}).mpr (h i)⟩

/-- Post-composition with an injective map preserves `IsKAPFreeColoring`. -/
theorem IsKAPFreeColoring.comp_injective {G κ κ' : Type*} [AddCommMonoid G] {k : ℕ}
    {c : G → κ} (hc : IsKAPFreeColoring k c) {f : κ → κ'} (hf : Function.Injective f) :
    IsKAPFreeColoring k (f ∘ c) := by
  intro i' a d hd; by_cases him : ∃ i : κ, f i = i'
  · obtain ⟨i, rfl⟩ := him; obtain ⟨j, hj⟩ := hc i a d hd; exact ⟨j, fun hEq ↦ hj (hf hEq)⟩
  · cases k with
    | zero => obtain ⟨j, _⟩ := hc (c a) a d hd; exact Fin.elim0 j
    | succ _ => exact ⟨0, fun hEq ↦ him ⟨c a, by simpa using hEq⟩⟩

/-- In a finite abelian group `G` whose order has no prime factor `< k`, every `k`-AP
`j ↦ a + j • d` (`d ≠ 0`) has `k` distinct elements. -/
theorem ap_injective_of_no_small_prime_factor {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hprime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p)
    (a : G) {d : G} (hd : d ≠ 0) : Function.Injective (fun j : Fin k ↦ a + j.1 • d) := by
  suffices hlt : ∀ j₁ j₂ : Fin k, j₁.1 < j₂.1 → a + j₁.1 • d ≠ a + j₂.1 • d by
    intro j₁ j₂ heq; rcases lt_trichotomy j₁.1 j₂.1 with h | h | h
    · exact absurd heq (hlt j₁ j₂ h)
    · exact Fin.ext h
    · exact absurd heq.symm (hlt j₂ j₁ h)
  intro j₁ j₂ h12 heq
  have hsmul : (j₂.1 - j₁.1) • d = 0 := by
    rw [show j₂.1 = j₁.1 + (j₂.1 - j₁.1) by omega, add_nsmul] at heq
    have h1 : (0 : G) + j₁.1 • d = (j₂.1 - j₁.1) • d + j₁.1 • d := by
      simpa [add_comm] using add_left_cancel heq
    exact (add_right_cancel h1).symm
  have hdvd_ord := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsmul
  have hord_ne_one : addOrderOf d ≠ 1 := (AddMonoid.addOrderOf_eq_one_iff).not.mpr hd
  let p := (addOrderOf d).minFac
  have hkp :=
    hprime p (Nat.minFac_prime hord_ne_one) (dvd_trans (Nat.minFac_dvd _) addOrderOf_dvd_card)
  have hp_le := Nat.le_of_dvd (by omega) (dvd_trans (Nat.minFac_dvd _) hdvd_ord)
  omega

/-- Cardinality of the image of a `k`-AP in a finite abelian group with no prime factor `< k`. -/
theorem card_image_ap_eq_of_no_small_prime_factor {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {k : ℕ} (hprime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p)
    (a : G) {d : G} (hd : d ≠ 0) :
    (Finset.univ.image (fun j : Fin k ↦ a + j.1 • d)).card = k := by
  rw [Finset.card_image_of_injective _ (ap_injective_of_no_small_prime_factor hprime a hd)]; simp

/-- A `k`-AP-free coloring of `ZMod N` (`2 ≤ k`) induces a coloring of `Fin N` with no
monochromatic `k`-AP. -/
theorem not_hasMonoArithProg_of_isKAPFreeColoring_zmod {N k : ℕ} {κ : Type*}
    (hk : 2 ≤ k) {c : ZMod N → κ} (hc : IsKAPFreeColoring k c) :
    ¬ Nat.HasMonoArithProg N (fun _ : κ ↦ k) (fun x : Fin N ↦ c (x.1 : ZMod N)) := by
  rintro ⟨i, a, d, hd, hu⟩; dsimp only at hu; obtain ⟨h1, _⟩ := hu 1 (by omega)
  have hd_ne : (d : ZMod N) ≠ 0 := fun h0 ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h0; have := Nat.le_of_dvd hd h0; omega
  obtain ⟨j, hj⟩ := hc i (a : ZMod N) (d : ZMod N) hd_ne; apply hj
  have hcast : ((a + j.1 * d : ℕ) : ZMod N) = (a : ZMod N) + j.1 • (d : ZMod N) := by
    simp [nsmul_eq_mul]
  simpa [hcast] using (hu j.1 j.2).2

/-- Any `k`-AP-free `r`-coloring of `ZMod N` (`2 ≤ k`) yields `N < Nat.vanDerWaerden r k`. -/
theorem lt_vanDerWaerden_of_isKAPFreeColoring_zmod {N r k : ℕ}
    (hk : 2 ≤ k) {c : ZMod N → Fin r} (hc : IsKAPFreeColoring k c) :
    N < Nat.vanDerWaerden r k := by
  rw [Nat.lt_vanDerWaerden_iff, Nat.not_isArithProgRamsey_iff]
  exact ⟨fun x : Fin N ↦ c (x.1 : ZMod N), not_hasMonoArithProg_of_isKAPFreeColoring_zmod hk hc⟩

end AbelianGroupAP

/-! ### 3. Canonical van der Waerden numbers -/

section CanonicalVanDerWaerden

/-- `N` is a canonical van der Waerden threshold for length `k` if every coloring `c : Fin N → κ`
(for `κ : Type`) admits a monochromatic or rainbow `k`-term AP. -/
def IsCanonicalAPRamsey (N k : ℕ) : Prop :=
  ∀ (κ : Type) (c : Fin N → κ), Nat.HasGallaiArithProg N k k c

/-- Definitional formula for `IsCanonicalAPRamsey`. -/
theorem isCanonicalAPRamsey_def (N k : ℕ) :
    IsCanonicalAPRamsey N k =
      (∀ (κ : Type) (c : Fin N → κ), Nat.HasGallaiArithProg N k k c) := rfl

/-- Unfolding equivalence for `IsCanonicalAPRamsey`. -/
@[simp, grind =] theorem isCanonicalAPRamsey_iff {N k : ℕ} :
    IsCanonicalAPRamsey N k ↔
      ∀ (κ : Type) (c : Fin N → κ), Nat.HasGallaiArithProg N k k c := Iff.rfl

/-- Universe-polymorphic equivalence for `IsCanonicalAPRamsey`, via color-image factorization. -/
theorem isCanonicalAPRamsey_iff_univ.{u} {N k : ℕ} :
    IsCanonicalAPRamsey N k ↔ ∀ (κ : Type u) (c : Fin N → κ), Nat.HasGallaiArithProg N k k c := by
  refine ⟨fun h κ c ↦ ?_, fun h κ c ↦ ?_⟩
  · obtain ⟨s, f, e, _, _, he, hce⟩ := Nat.exists_surjective_factor c
    rw [hce]; exact (h (Fin s) f).map_color_injective e he
  · obtain ⟨s, f, e, _, _, he, hce⟩ := Nat.exists_surjective_factor c
    have h2 : Nat.HasGallaiArithProg N k k f :=
      (Nat.hasGallaiArithProg_comp_equiv (κ := Fin s) (κ' := ULift.{u, 0} (Fin s))
        Equiv.ulift.symm).mp (h (ULift.{u, 0} (Fin s)) (ULift.up ∘ f))
    rw [hce]; exact h2.map_color_injective e he

/-- Upward persistence of `IsCanonicalAPRamsey` in `N`. -/
theorem IsCanonicalAPRamsey.mono_left {M N k : ℕ} (hMN : M ≤ N) (hM : IsCanonicalAPRamsey M k) :
    IsCanonicalAPRamsey N k := fun κ c ↦ (hM κ (fun x ↦ c (Fin.castLE hMN x))).of_castLE hMN

/-- Downward persistence of `IsCanonicalAPRamsey` in the progression length `k`. -/
theorem IsCanonicalAPRamsey.mono_length {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsCanonicalAPRamsey N k₂) : IsCanonicalAPRamsey N k₁ :=
  fun κ c ↦ (h κ c).mono_length hk hk

private lemma isCanonicalAPRamsey_two_two : IsCanonicalAPRamsey 2 2 := by
  intro κ c; by_cases h01 : c 0 = c 1
  · refine Nat.HasGallaiArithProg.of_mono ⟨c 0, 0, 1, Nat.zero_lt_one, fun u hu ↦ ?_⟩
    dsimp only at hu; rcases u with _ | _ | u
    · exact ⟨by omega, rfl⟩
    · exact ⟨by omega, h01.symm⟩
    · omega
  · refine Nat.HasGallaiArithProg.of_rainbow ⟨0, 1, Nat.zero_lt_one, fun u hu ↦ by omega, ?_⟩
    intro u₁ u₂ hu₁ hu₂ heq; rcases u₁ with _ | _ | u₁ <;> rcases u₂ with _ | _ | u₂
    all_goals first | rfl | omega | exact absurd (by simpa using heq) h01 |
      exact absurd (by simpa using heq.symm) h01

/-- Existence of canonical van der Waerden numbers (`H(k)` exists for all `k`), proved for `k ≥ 3`
from Szemerédi's theorem via the Erdős–Graham color-class density and pair-counting argument. -/
theorem exists_isCanonicalAPRamsey (k : ℕ) : ∃ N : ℕ, IsCanonicalAPRamsey N k := by
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨0, fun _ _ ↦ Nat.HasGallaiArithProg.of_rainbow (Nat.HasRainbowArithProg.of_zero rfl)⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkpos) with rfl | hk2
      · exact ⟨1, fun _ _ ↦
          Nat.HasGallaiArithProg.of_rainbow (Nat.HasRainbowArithProg.of_one 0 le_rfl)⟩
      · exact ⟨2, (show k = 2 by omega) ▸ isCanonicalAPRamsey_two_two⟩
  · classical
    let η : ℝ := 1 / (16 * (k : ℝ) ^ 3)
    obtain ⟨M₀, _, hszem⟩ := Nat.szemeredi_arithProg_range hk3 (by positivity : 0 < η)
    let M := max M₀ (4 * k); refine ⟨M, fun κ c ↦ ?_⟩
    by_contra hno; rw [Nat.not_hasGallaiArithProg_iff] at hno; rcases hno with ⟨hnoRain, hnoMono⟩
    let colors := Finset.univ.image c
    let colClass (i : κ) := Finset.univ.filter fun x : Fin M ↦ c x = i
    have hclass_lt : ∀ i : κ, ((colClass i).card : ℝ) < η * (M : ℝ) := fun i ↦ by
      by_contra hge; push Not at hge; let B := (colClass i).image Fin.val
      have hB_sub : B ⊆ Finset.range M := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact Finset.mem_range.mpr y.2
      obtain ⟨b, Δ, hΔ, hap⟩ := hszem M (le_max_left _ _) B hB_sub
        (by rwa [Finset.card_image_of_injective _ Fin.val_injective])
      apply hnoMono; refine ⟨i, b, Δ, hΔ, fun u hu ↦ ?_⟩
      obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp (hap u hu)
      have hltM : b + u * Δ < M := hyEq ▸ y.2
      exact ⟨hltM, (Fin.ext hyEq.symm : (⟨b + u * Δ, hltM⟩ : Fin M) = y) ▸
        (Finset.mem_filter.mp hy).2⟩
    let pSet := Finset.range (M / 2) ×ˢ Finset.Icc 1 (M / (2 * k))
    have hpSet_bound : ∀ p ∈ pSet, ∀ u : ℕ, u < k → p.1 + u * p.2 < M := by
      rintro ⟨a, d⟩ hp u hu; rcases Finset.mem_product.mp hp with ⟨ha, hd⟩
      have ha' := Finset.mem_range.mp ha; have hd' := (Finset.mem_Icc.mp hd).2
      have hk_div : k * (M / (2 * k)) ≤ M / 2 := by
        have := Nat.mul_div_le M (2 * k)
        have : 2 * (k * (M / (2 * k))) = (2 * k) * (M / (2 * k)) := by ring
        omega
      calc a + u * d < M / 2 + k * (M / (2 * k)) :=
            Nat.add_lt_add_of_lt_of_le ha' (Nat.mul_le_mul (by omega) hd')
        _ ≤ M / 2 + M / 2 := Nat.add_le_add_left hk_div _
        _ ≤ M := by omega
    have hpSet_pair : ∀ p, ∀ _hp : p ∈ pSet, ∃ uv : Fin k × Fin k, uv.1.1 < uv.2.1 ∧
        c ⟨p.1 + uv.1.1 * p.2, hpSet_bound p _hp uv.1.1 uv.1.2⟩ =
        c ⟨p.1 + uv.2.1 * p.2, hpSet_bound p _hp uv.2.1 uv.2.2⟩ := by
      rintro ⟨a, d⟩ hp; have hdpos := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
      rw [Nat.not_hasRainbowArithProg_iff] at hnoRain
      obtain ⟨u₁, u₂, hu₁, hu₂, hceq, hne⟩ :=
        hnoRain a d hdpos (fun u hu ↦ hpSet_bound (a, d) hp u hu)
      rcases lt_or_gt_of_ne hne with h12 | h21
      · exact ⟨(⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩), h12, hceq⟩
      · exact ⟨(⟨u₂, hu₂⟩, ⟨u₁, hu₁⟩), h21, hceq.symm⟩
    let samePairs := Finset.univ.filter fun xy : Fin M × Fin M ↦ xy.1.1 < xy.2.1 ∧ c xy.1 = c xy.2
    let f : ℕ × ℕ → (Fin M × Fin M) × (Fin k × Fin k) := fun p ↦
      if hp : p ∈ pSet then
        let uv := Classical.choose (hpSet_pair p hp)
        ((⟨p.1 + uv.1.1 * p.2, hpSet_bound p hp uv.1.1 uv.1.2⟩,
          ⟨p.1 + uv.2.1 * p.2, hpSet_bound p hp uv.2.1 uv.2.2⟩), uv)
      else ((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩))
    have hf_maps : ∀ p ∈ pSet, f p ∈ samePairs ×ˢ (Finset.univ ×ˢ Finset.univ) := fun p hp ↦ by
      simp only [f, dite_eq_left hp]; have hspec := Classical.choose_spec (hpSet_pair p hp)
      have hdpos := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hspec.1 hdpos) p.1, hspec.2⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    have hf_inj : Set.InjOn f (pSet : Set (ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hp₁' : p₁ ∈ pSet := hp₁; have hp₂' : p₂ ∈ pSet := hp₂
      have hspec₁ := Classical.choose_spec (hpSet_pair p₁ hp₁')
      simp only [f, dite_eq_left hp₁', dite_eq_left hp₂'] at heq
      have huv := (Prod.mk.inj heq).2
      have hx := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj heq).1).1
      have hy := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj heq).1).2
      rw [← huv] at hx hy; have hlt := hspec₁.1; zify at hx hy hlt
      exact Prod.ext (by nlinarith) (by nlinarith)
    have hcard_le : pSet.card ≤ samePairs.card * (k * k) :=
      (Finset.card_le_card_of_injOn f hf_maps hf_inj).trans (by simp [Finset.card_product])
    have hsame_sub : samePairs ⊆ colors.biUnion fun i ↦ colClass i ×ˢ colClass i := fun ⟨x, y⟩ h ↦
      Finset.mem_biUnion.mpr ⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ x),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp h).2.2.symm⟩⟩⟩
    have hsame_card : (samePairs.card : ℝ) ≤ η * (M : ℝ) ^ 2 := by
      have hnat : samePairs.card ≤ ∑ i ∈ colors, (colClass i).card * (colClass i).card :=
        (Finset.card_le_card hsame_sub).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ by rw [Finset.card_product]))
      have hsum_univ : ∑ i ∈ colors, ((colClass i).card : ℝ) = (M : ℝ) := by
        have hc := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := colors)
          (fun x _ ↦ Finset.mem_image_of_mem c (Finset.mem_univ x))
        exact_mod_cast
          (by simpa [colors, colClass] using hc.symm : ∑ i ∈ colors, (colClass i).card = M)
      calc (samePairs.card : ℝ) ≤ ∑ i ∈ colors, ((colClass i).card : ℝ) ^ 2 := by
            exact_mod_cast (by simpa [sq] using hnat)
        _ ≤ ∑ i ∈ colors, (η * (M : ℝ)) * ((colClass i).card : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hclass_lt i).le (Nat.cast_nonneg _)
        _ = η * (M : ℝ) ^ 2 := by rw [← Finset.mul_sum, hsum_univ]; ring
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hpSet_low : (M : ℝ) ^ 2 / (12 * (k : ℝ)) ≤ (pSet.card : ℝ) := by
      have hm2 : (M : ℝ) ≤ 3 * ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 3 * (M / 2))
      have hm2k : (M : ℝ) ≤ 4 * (k : ℝ) * ((M / (2 * k) : ℕ) : ℝ) := by
        have := Nat.mod_lt M (by omega : 0 < 2 * k); have := Nat.div_add_mod M (2 * k)
        have : 4 * k * (M / (2 * k)) = 2 * ((2 * k) * (M / (2 * k))) := by ring
        exact_mod_cast (by omega : M ≤ 4 * k * (M / (2 * k)))
      have hcard_p : (pSet.card : ℝ) = ((M / 2 : ℕ) : ℝ) * ((M / (2 * k) : ℕ) : ℝ) := by
        exact_mod_cast
          (by simp [pSet, Finset.card_product, Nat.card_Icc] : pSet.card = (M / 2) * (M / (2 * k)))
      have hmul : (M : ℝ) ^ 2 ≤ 12 * (k : ℝ) * (pSet.card : ℝ) :=
        calc (M : ℝ) ^ 2 = (M : ℝ) * (M : ℝ) := sq (M : ℝ)
          _ ≤ (3 * ((M / 2 : ℕ) : ℝ)) * (4 * (k : ℝ) * ((M / (2 * k) : ℕ) : ℝ)) :=
              mul_le_mul hm2 hm2k (by positivity) (by positivity)
          _ = 12 * (k : ℝ) * (pSet.card : ℝ) := by rw [hcard_p]; ring
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hpSet_up : (pSet.card : ℝ) ≤ (M : ℝ) ^ 2 / (16 * (k : ℝ)) :=
      calc (pSet.card : ℝ) ≤ (samePairs.card : ℝ) * ((k : ℝ) * (k : ℝ)) :=
          by exact_mod_cast hcard_le
        _ ≤ (η * (M : ℝ) ^ 2) * ((k : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hsame_card (by positivity)
        _ = (M : ℝ) ^ 2 / (16 * (k : ℝ)) := by simp only [η]; field_simp
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have h16_12 := (div_le_div_iff_of_pos_left (pow_pos hM_pos 2) (by positivity)
      (by positivity)).mp (le_trans hpSet_low hpSet_up)
    linarith

/-- The canonical van der Waerden number `H(k)`: least `N : ℕ` with `IsCanonicalAPRamsey N k`. -/
noncomputable def canonicalVanDerWaerden (k : ℕ) : ℕ := sInf {N : ℕ | IsCanonicalAPRamsey N k}

/-- Definitional formula for `canonicalVanDerWaerden`. -/
theorem canonicalVanDerWaerden_def (k : ℕ) :
    canonicalVanDerWaerden k = sInf {N : ℕ | IsCanonicalAPRamsey N k} := rfl

/-- Attainment of the canonical van der Waerden threshold. -/
theorem isCanonicalAPRamsey_canonicalVanDerWaerden (k : ℕ) :
    IsCanonicalAPRamsey (canonicalVanDerWaerden k) k :=
  Nat.sInf_mem (s := {N : ℕ | IsCanonicalAPRamsey N k}) (exists_isCanonicalAPRamsey k)

/-- Threshold equivalence for `canonicalVanDerWaerden`. -/
@[simp, grind =] theorem canonicalVanDerWaerden_le_iff {k N : ℕ} :
    canonicalVanDerWaerden k ≤ N ↔ IsCanonicalAPRamsey N k :=
  ⟨fun h ↦ (isCanonicalAPRamsey_canonicalVanDerWaerden k).mono_left h, fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization for `canonicalVanDerWaerden`. -/
theorem lt_canonicalVanDerWaerden_iff {k N : ℕ} :
    N < canonicalVanDerWaerden k ↔ ¬ IsCanonicalAPRamsey N k := by
  rw [← not_le, canonicalVanDerWaerden_le_iff]

/-- Exact value `H(0) = 0`. -/
@[simp] theorem canonicalVanDerWaerden_zero : canonicalVanDerWaerden 0 = 0 :=
  Nat.eq_zero_of_le_zero (canonicalVanDerWaerden_le_iff.mpr fun _ _ ↦
    Nat.HasGallaiArithProg.of_rainbow (Nat.HasRainbowArithProg.of_zero rfl))

/-- Exact value `H(1) = 1`. -/
@[simp] theorem canonicalVanDerWaerden_one : canonicalVanDerWaerden 1 = 1 := by
  refine le_antisymm (canonicalVanDerWaerden_le_iff.mpr fun _ _ ↦
    Nat.HasGallaiArithProg.of_rainbow (Nat.HasRainbowArithProg.of_one 0 le_rfl)) ?_
  by_contra! hlt
  obtain hr | hm := (canonicalVanDerWaerden_le_iff.mp (by omega : canonicalVanDerWaerden 1 ≤ 0))
    (Fin 1) Fin.elim0
  · obtain ⟨_, _, _, hlt0, _⟩ := hr; exact absurd (hlt0 0 Nat.zero_lt_one) (Nat.not_lt_zero _)
  · obtain ⟨_, _, _, _, hu⟩ := hm; exact absurd (hu 0 Nat.zero_lt_one).1 (Nat.not_lt_zero _)

/-- Exact value `H(2) = 2`. -/
@[simp] theorem canonicalVanDerWaerden_two : canonicalVanDerWaerden 2 = 2 := by
  refine le_antisymm (canonicalVanDerWaerden_le_iff.mpr isCanonicalAPRamsey_two_two) ?_
  by_contra! hlt
  obtain hr | hm := (canonicalVanDerWaerden_le_iff.mp (by omega : canonicalVanDerWaerden 2 ≤ 1))
    (Fin 1) (fun _ ↦ 0)
  · obtain ⟨_, _, _, hlt1, _⟩ := hr; have := hlt1 1 (by omega); omega
  · obtain ⟨_, _, _, _, hu⟩ := hm; dsimp only at hu; have := (hu 1 (by omega)).1; omega

/-- Monotonicity of `canonicalVanDerWaerden` in `k`. -/
theorem canonicalVanDerWaerden_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    canonicalVanDerWaerden k₁ ≤ canonicalVanDerWaerden k₂ :=
  canonicalVanDerWaerden_le_iff.mpr ((isCanonicalAPRamsey_canonicalVanDerWaerden k₂).mono_length hk)

/-- Elementary lower bound `w(k; k - 1) ≤ H(k)` for `1 ≤ k`. -/
theorem vanDerWaerden_sub_one_le_canonicalVanDerWaerden {k : ℕ} (hk : 1 ≤ k) :
    Nat.vanDerWaerden (k - 1) k ≤ canonicalVanDerWaerden k := by
  rw [Nat.vanDerWaerden_le_iff]; intro c
  obtain hr | hm := isCanonicalAPRamsey_canonicalVanDerWaerden k (Fin (k - 1)) c
  · exact absurd hr (Nat.not_hasRainbowArithProg_of_lt (by omega) c)
  · exact hm

end CanonicalVanDerWaerden

end Papers.arxiv_2606_02541
