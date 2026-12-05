module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.GeoLowerBounds
public import Papers.arxiv_2601_09489.GeoTabulation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Conditional Lower Bound from Fast-Query SetDisjointness (`thm:condlb1`)

This module formalizes Section 4.2 (`sec:condlb1`) of `arXiv:2601.09489`:

* **Conjecture 3** (`FastQuerySetDisjointnessConjecture`, `main.tex:727-731`):
  for fixed constants `β, s`, there exists a constant `c` such that answering `β`-SetDisjointness
  on `a` sets over a universe `|U| = ⌈(log a)^c⌉` in `O((log a)^s)` query time requires
  `Ω(a ^ (β - o(1)))` words of space.
* **The `2d`-chunk geometric construction** (`chunkPts`, `chunkGeoInstance`, `chunkQueryRect`,
  `chunkGeoInstance_geoClavCount`, `main.tex:741-791`): reduces `(2d - 1)`-SetDisjointness on `a`
  sets over `Fin u` to `d`-dimensional Geometric-CLAV on `m ≥ (6d - 2) a` points and `u` users
  (noting that `main.tex:745` writes `m = 4da`, whereas `main.tex:746-751` creates `2d - 1` chunks
  of `2a` points plus the last chunk `X_d^-` of `2da` points, totaling `(6d - 2) a = Θ(a)` points;
  padding handles every `m ≥ (6d - 2) a` uniformly).
* **Theorem 4.2 (`thm_condlb1`, `main.tex:793-797`)**:
  assuming Conjecture 3, any polylogarithmic-query-time cell-probe data structure for
  `d`-dimensional Geometric-CLAV (even restricted to polylogarithmic `n ≤ (log(m + 2))^c + 1`)
  requires `Ω(m ^ (2d - 1 - o(1)))` words of space.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe
open scoped BigOperators

/-- `T(m) = O((log(m + 2))^s)` polylogarithmic query-time predicate. -/
def IsPolyLog (T : ℕ → ℕ) (s : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (T m : ℝ) ≤ C * (Real.log (m + 2 : ℝ)) ^ s

/-- `S(m) = Ω(m ^ (β - o(1)))`: for every `ε > 0`, `S(m) ≥ C · m ^ (β - ε)` for all large `m`. -/
def IsPowerMinusLittleO (S : ℕ → ℕ) (β : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    C * (m : ℝ) ^ ((β : ℝ) - ε) ≤ (S m : ℝ)

/-- A uniform cell-probe solver family for `β`-SetDisjointness on `a` sets over universes
`u ∈ [(log(a + 2))^c, (log(a + 2))^c + 1]` achieving space `≤ S a` words and query probes `≤ T a`
in the standard word-RAM regime `w ≥ log₂(u + a + 2) + w₀`. -/
def SolvesFastQuerySetDisjointness (β c : ℕ) (S T : ℕ → ℕ) : Prop :=
  ∃ w₀ : ℕ, ∀ (a u w : ℕ), 1 ≤ a →
    (Real.log (a + 2 : ℝ)) ^ c ≤ (u : ℝ) → (u : ℝ) ≤ (Real.log (a + 2 : ℝ)) ^ c + 1 →
    w₀ + Nat.log 2 (u + a + 2) ≤ w →
    ∃ sch : StaticCellProbeScheme (SetFamilyInstance u a)
        {Q : Finset (Fin a) // Q.card = β} Bool,
      sch.space ≤ S a ∧ sch.wordBits = w ∧ sch.HasQueryTimeBound (T a) ∧
      ∀ sf q, sch.answer sf q = sf.isNotDisjoint q.val

/-- **Conjecture 3** (`Fast-Query-SetDisjointness Conjecture`, `main.tex:727-731`):
for fixed constants `β, s`, there exists a constant `c` (depending only on `β` and `s`) such that
answering `β`-SetDisjointness queries on `a` sets from a universe `|U| = ⌈(log a)^c⌉` in time
`O((log a)^s)` requires `Ω(a ^ (β - o(1)))` space in the worst case. -/
def FastQuerySetDisjointnessConjecture (β s : ℕ) : Prop :=
  ∃ c : ℕ, ∀ S T : ℕ → ℕ,
    SolvesFastQuerySetDisjointness β c S T → IsPolyLog T s → IsPowerMinusLittleO S β

/-- A uniform cell-probe solver family for `d`-dimensional Geometric-CLAV on `m` points with
`w`-bit integer coordinates and polylogarithmic `n` (`n ≤ (log(m + 2))^c + 1`), achieving space
`≤ S m` words and worst-case query probes `≤ T m` (with standard word width
`w ≥ log₂(n + m + 2) + 1`). Restricting to `w`-bit integer coordinates matches the word-RAM model
of `thm_tabulation`, `thm_1d`, and `thm_geometric`, ensuring the solver class is non-vacuous. -/
def SolvesGeoCLAVPolyLogUsers (d c : ℕ) (S T : ℕ → ℕ) : Prop :=
  ∀ (n m w : ℕ) (k : ℝ), 0 < k → (n : ℝ) ≤ (Real.log (m + 2 : ℝ)) ^ c + 1 →
    Nat.log 2 (n + m + 2) + 1 ≤ w →
    ∃ sch : StaticCellProbeScheme
        {inst : GeoCLAVInstance d n m //
          ∀ j c, ∃ x : Fin (2 ^ w), inst.pts j c = (x.val : ℝ)}
        (Fin d → Fin (2 ^ w) × Fin (2 ^ w)) ℕ,
      sch.space ≤ S m ∧ sch.wordBits = w ∧ sch.HasQueryTimeBound (T m) ∧
      ∀ inst Q, sch.answer inst Q = inst.val.geoClavCount (intHyperrect Q) k

/-- Semantic characterization of `IsPolyLog`. -/
theorem isPolyLog_iff {T : ℕ → ℕ} {s : ℕ} :
    IsPolyLog T s ↔
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (T m : ℝ) ≤ C * (Real.log (m + 2 : ℝ)) ^ s :=
  Iff.rfl

/-- Semantic characterization of `IsPowerMinusLittleO`. -/
theorem isPowerMinusLittleO_iff {S : ℕ → ℕ} {β : ℕ} :
    IsPowerMinusLittleO S β ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        C * (m : ℝ) ^ ((β : ℝ) - ε) ≤ (S m : ℝ) :=
  Iff.rfl

/-- Semantic characterization of `SolvesFastQuerySetDisjointness`. -/
theorem solvesFastQuerySetDisjointness_iff {β c : ℕ} {S T : ℕ → ℕ} :
    SolvesFastQuerySetDisjointness β c S T ↔
      ∃ w₀ : ℕ, ∀ (a u w : ℕ), 1 ≤ a →
        (Real.log (a + 2 : ℝ)) ^ c ≤ (u : ℝ) → (u : ℝ) ≤ (Real.log (a + 2 : ℝ)) ^ c + 1 →
        w₀ + Nat.log 2 (u + a + 2) ≤ w →
        ∃ sch : StaticCellProbeScheme (SetFamilyInstance u a)
            {Q : Finset (Fin a) // Q.card = β} Bool,
          sch.space ≤ S a ∧ sch.wordBits = w ∧ sch.HasQueryTimeBound (T a) ∧
          ∀ sf q, sch.answer sf q = sf.isNotDisjoint q.val :=
  Iff.rfl

/-- Semantic characterization of `FastQuerySetDisjointnessConjecture`. -/
theorem fastQuerySetDisjointnessConjecture_iff {β s : ℕ} :
    FastQuerySetDisjointnessConjecture β s ↔
      ∃ c : ℕ, ∀ S T : ℕ → ℕ,
        SolvesFastQuerySetDisjointness β c S T → IsPolyLog T s → IsPowerMinusLittleO S β :=
  Iff.rfl

/-- Semantic characterization of `SolvesGeoCLAVPolyLogUsers`. -/
theorem solvesGeoCLAVPolyLogUsers_iff {d c : ℕ} {S T : ℕ → ℕ} :
    SolvesGeoCLAVPolyLogUsers d c S T ↔
      ∀ (n m w : ℕ) (k : ℝ), 0 < k → (n : ℝ) ≤ (Real.log (m + 2 : ℝ)) ^ c + 1 →
        Nat.log 2 (n + m + 2) + 1 ≤ w →
        ∃ sch : StaticCellProbeScheme
            {inst : GeoCLAVInstance d n m //
              ∀ j c, ∃ x : Fin (2 ^ w), inst.pts j c = (x.val : ℝ)}
            (Fin d → Fin (2 ^ w) × Fin (2 ^ w)) ℕ,
          sch.space ≤ S m ∧ sch.wordBits = w ∧ sch.HasQueryTimeBound (T m) ∧
          ∀ inst Q, sch.answer inst Q = inst.val.geoClavCount (intHyperrect Q) k :=
  Iff.rfl

/-- The `m ≥ (6 * d - 2) * a` distinct axis points of the `2d`-chunk construction in Section 4.2
(`main.tex:745-752`):
- Chunks `0 .. 2d - 2` (`X_0^+, X_0^-, …, X_{d-1}^+`) each hold `2 a` points at `±1, …, ±(2a)`.
- Last chunk `2d - 1` (`X_{d-1}^-`) holds `2 d a` points at `-1, …, -(2da)`.
- Any remaining `m - (6d - 2)a` padding indices sit at `X_{0 : 2da + 1 + t}` outside all chunks. -/
def chunkPts (d a m : ℕ) (hd : 0 < d) (_ha : 0 < a) (_hm : (6 * d - 2) * a ≤ m)
    (idx : Fin m) : Fin d → ℝ :=
  if h1 : idx.val < (2 * d - 1) * (2 * a) then
    let c := idx.val / (2 * a)
    let pos := idx.val % (2 * a)
    let ax : Fin d := ⟨c / 2, by
      have hc : c < 2 * d - 1 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (2 * d - 1) (2 * a)])
      omega⟩
    let s : ℤ := if c % 2 = 0 then ((pos + 1 : ℕ) : ℤ) else -((pos + 1 : ℕ) : ℤ)
    axisPoint d ax s
  else if h2 : idx.val < (6 * d - 2) * a then
    let pos := idx.val - (2 * d - 1) * (2 * a)
    axisPoint d ⟨d - 1, by omega⟩ (-((pos + 1 : ℕ) : ℤ))
  else
    let t := idx.val - (6 * d - 2) * a
    axisPoint d ⟨0, hd⟩ ((2 * d * a + 1 + t : ℕ) : ℤ)

/-- All `m` points in `chunkPts d a m` are pairwise distinct. -/
theorem chunkPts_injective (d a m : ℕ) (hd : 0 < d) (ha : 0 < a) (hm : (6 * d - 2) * a ≤ m) :
    Function.Injective (chunkPts d a m hd ha hm) := by
  intro x y hxy
  have h2a : 0 < 2 * a := by omega
  have h6 : (2 * d - 1) * (2 * a) + 2 * d * a = (6 * d - 2) * a := by
    have : 2 ≤ 6 * d := by omega
    zify [show 1 ≤ 2 * d by omega, this]
    ring
  by_cases hx1 : x.val < (2 * d - 1) * (2 * a) <;>
    by_cases hy1 : y.val < (2 * d - 1) * (2 * a)
  · unfold chunkPts at hxy
    dsimp only at hxy
    simp only [hx1, hy1, ↓reduceDIte] at hxy
    set cx := x.val / (2 * a); set px := x.val % (2 * a)
    set cy := y.val / (2 * a); set py := y.val % (2 * a)
    have hcx : cx < 2 * d - 1 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (2 * d - 1) (2 * a)])
    have hcy : cy < 2 * d - 1 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (2 * d - 1) (2 * a)])
    have hsx : (if cx % 2 = 0 then ((px + 1 : ℕ) : ℤ) else -((px + 1 : ℕ) : ℤ)) ≠ 0 := by
      split_ifs <;> omega
    obtain ⟨hax, hs⟩ := axisPoint_inj hsx hxy
    have hdiv2 : cx / 2 = cy / 2 := Fin.mk.inj hax
    have hmod2 : cx % 2 = cy % 2 ∧ px = py := by
      split_ifs at hs with h1 h2 <;> omega
    have hc_eq : cx = cy := by omega
    exact Fin.ext (by
      rw [← Nat.div_add_mod x.val (2 * a), ← Nat.div_add_mod y.val (2 * a),
        show x.val / (2 * a) = y.val / (2 * a) from hc_eq,
        show x.val % (2 * a) = y.val % (2 * a) from hmod2.2])
  · exfalso
    by_cases hy2 : y.val < (6 * d - 2) * a
    · unfold chunkPts at hxy
      dsimp only at hxy
      simp only [hx1, hy1, hy2, ↓reduceDIte] at hxy
      set cx := x.val / (2 * a); set px := x.val % (2 * a)
      have hcx : cx < 2 * d - 1 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (2 * d - 1) (2 * a)])
      have hsx : (if cx % 2 = 0 then ((px + 1 : ℕ) : ℤ) else -((px + 1 : ℕ) : ℤ)) ≠ 0 := by
        split_ifs <;> omega
      obtain ⟨hax, hs⟩ := axisPoint_inj hsx hxy
      have hdiv2 : cx / 2 = d - 1 := Fin.mk.inj hax
      have hceven : cx % 2 = 0 := by omega
      simp only [hceven, ↓reduceIte] at hs
      omega
    · unfold chunkPts at hxy
      dsimp only at hxy
      simp only [hx1, hy1, hy2, ↓reduceDIte] at hxy
      set cx := x.val / (2 * a); set px := x.val % (2 * a)
      have hpx : px < 2 * a := Nat.mod_lt _ h2a
      have hsx : (if cx % 2 = 0 then ((px + 1 : ℕ) : ℤ) else -((px + 1 : ℕ) : ℤ)) ≠ 0 := by
        split_ifs <;> omega
      obtain ⟨_, hs⟩ := axisPoint_inj hsx hxy
      have h2a_le : 2 * a ≤ 2 * d * a := by nlinarith
      split_ifs at hs <;> omega
  · exfalso
    by_cases hx2 : x.val < (6 * d - 2) * a
    · unfold chunkPts at hxy
      dsimp only at hxy
      simp only [hx1, hx2, hy1, ↓reduceDIte] at hxy
      set cy := y.val / (2 * a); set py := y.val % (2 * a)
      have hcy : cy < 2 * d - 1 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (2 * d - 1) (2 * a)])
      obtain ⟨hax, hs⟩ := axisPoint_inj (by omega) hxy
      have hdiv2 : d - 1 = cy / 2 := Fin.mk.inj hax
      have hceven : y.val / (2 * a) % 2 = 0 := by omega
      simp only [hceven, ↓reduceIte] at hs
      omega
    · unfold chunkPts at hxy
      dsimp only at hxy
      simp only [hx1, hx2, hy1, ↓reduceDIte] at hxy
      set cy := y.val / (2 * a); set py := y.val % (2 * a)
      have hpy : py < 2 * a := Nat.mod_lt _ h2a
      obtain ⟨_, hs⟩ := axisPoint_inj (by omega) hxy
      have h2a_le : 2 * a ≤ 2 * d * a := by nlinarith
      split_ifs at hs <;> omega
  · by_cases hx2 : x.val < (6 * d - 2) * a <;> by_cases hy2 : y.val < (6 * d - 2) * a
    · unfold chunkPts at hxy
      dsimp only at hxy
      simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
      obtain ⟨_, hs⟩ := axisPoint_inj (by omega) hxy
      exact Fin.ext (by omega)
    · exfalso
      unfold chunkPts at hxy
      dsimp only at hxy
      simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
      obtain ⟨_, hs⟩ := axisPoint_inj (by omega) hxy
      omega
    · exfalso
      unfold chunkPts at hxy
      dsimp only at hxy
      simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
      obtain ⟨_, hs⟩ := axisPoint_inj (by omega) hxy
      omega
    · unfold chunkPts at hxy
      dsimp only at hxy
      simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
      obtain ⟨_, hs⟩ := axisPoint_inj (by omega) hxy
      exact Fin.ext (by omega)

/-- Geometric-CLAV instance encoding `sf : SetFamilyInstance u a` via the `2d`-chunk construction
of Section 4.2 (`main.tex:753-765`). -/
def chunkGeoInstance (d a m u : ℕ) (hd : 0 < d) (ha : 0 < a) (hm : (6 * d - 2) * a ≤ m)
    (sf : SetFamilyInstance u a) : GeoCLAVInstance d u m where
  pts := chunkPts d a m hd ha hm
  pts_injective := chunkPts_injective d a m hd ha hm
  time x idx :=
    if idx.val < (2 * d - 1) * (2 * a) then
      let pos := idx.val % (2 * a)
      let setIdx : Fin a := ⟨pos / 2, Nat.div_lt_of_lt_mul (Nat.mod_lt idx.val (by omega))⟩
      if pos % 2 = 0 then
        if x ∈ sf.sets setIdx then 1 else 0
      else
        if x ∉ sf.sets setIdx then 1 else 0
    else if idx.val < (6 * d - 2) * a then
      1
    else
      0
  time_nonneg x idx := by
    dsimp only
    split_ifs <;> norm_num

/-- Query hyperrectangle `Q(q)` for a `(2d - 1)`-tuple of set indices `q : Fin (2 * d - 1) → Fin a`
(`main.tex:770-778`). -/
def chunkQueryRect (d a : ℕ) (q : Fin (2 * d - 1) → Fin a) : Hyperrectangle d :=
  let w : ℕ := ∑ c : Fin (2 * d - 1), (q c).val
  let lastLen : ℕ := (2 * d * a + 1) - w - (2 * d - 1)
  { lo := fun ax =>
      if h : 2 * ax.val + 1 < 2 * d - 1 then
        -((2 * (q ⟨2 * ax.val + 1, h⟩).val + 1 : ℕ) : ℝ)
      else
        -((lastLen : ℕ) : ℝ)
    hi := fun ax =>
      ((2 * (q ⟨2 * ax.val, by omega⟩).val + 1 : ℕ) : ℝ) }

/-- Exactness of the Section 4.2 `2d`-chunk reduction (`main.tex:779-791`):
querying `chunkGeoInstance` with `chunkQueryRect d a q` at threshold `k = 2 * d * a + 1` returns
`|⋂_{c} S_{q c}|`. -/
theorem chunkGeoInstance_geoClavCount (d a m u : ℕ) (hd : 0 < d) (ha : 0 < a)
    (hm : (6 * d - 2) * a ≤ m) (sf : SetFamilyInstance u a) (q : Fin (2 * d - 1) → Fin a) :
    (chunkGeoInstance d a m u hd ha hm sf).geoClavCount (chunkQueryRect d a q)
      ((2 * d * a + 1 : ℕ) : ℝ) = sf.interCount (univ.image q) := by
  classical
  let inst := chunkGeoInstance d a m u hd ha hm sf
  let Q := chunkQueryRect d a q
  set w : ℕ := ∑ c : Fin (2 * d - 1), (q c).val
  set lastLen : ℕ := (2 * d * a + 1) - w - (2 * d - 1)
  have hw_le : w ≤ (2 * d - 1) * (a - 1) := by
    calc w = ∑ c : Fin (2 * d - 1), (q c).val := rfl
      _ ≤ ∑ _c : Fin (2 * d - 1), (a - 1) := sum_le_sum fun c _ => Nat.le_sub_one_of_lt (q c).isLt
      _ = (2 * d - 1) * (a - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hlast_le : lastLen ≤ 2 * d * a := by
    dsimp only [lastLen]; omega
  have hlast_add : lastLen + w + (2 * d - 1) = 2 * d * a + 1 := by
    have hmul : (2 * d - 1) * (a - 1) + (2 * d - 1) = (2 * d - 1) * a := by
      have ha1 : a - 1 + 1 = a := by omega
      rw [← mul_add_one, ha1]
    have hle1 : (2 * d - 1) * a ≤ 2 * d * a := Nat.mul_le_mul_right a (Nat.sub_le _ _)
    dsimp only [lastLen]
    omega
  have h2a : 0 < 2 * a := by omega
  have h6 : (2 * d - 1) * (2 * a) + 2 * d * a = (6 * d - 2) * a := by
    have : 2 ≤ 6 * d := by omega
    zify [show 1 ≤ 2 * d by omega, this]
    ring
  have hmem_Q : ∀ idx : Fin m, idx ∈ inst.queryRegions Q ↔
      (∃ h1 : idx.val < (2 * d - 1) * (2 * a),
        let c : Fin (2 * d - 1) := ⟨idx.val / (2 * a),
          Nat.div_lt_of_lt_mul (by linarith [mul_comm (2 * d - 1) (2 * a)])⟩
        idx.val % (2 * a) ≤ 2 * (q c).val) ∨
      ((2 * d - 1) * (2 * a) ≤ idx.val ∧ idx.val < (2 * d - 1) * (2 * a) + lastLen) := by
    intro idx
    rw [inst.mem_queryRegions_iff, Hyperrectangle.mem_iff]
    by_cases h1 : idx.val < (2 * d - 1) * (2 * a)
    · have hnot2 : ¬ (2 * d - 1) * (2 * a) ≤ idx.val := not_le.mpr h1
      simp only [h1, hnot2, false_and, or_false, exists_true_left]
      let c := idx.val / (2 * a)
      let pos := idx.val % (2 * a)
      have hc : c < 2 * d - 1 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (2 * d - 1) (2 * a)])
      let ax : Fin d := ⟨c / 2, by omega⟩
      constructor
      · intro hall
        have hax := hall ax
        unfold inst chunkGeoInstance chunkPts Q chunkQueryRect at hax
        dsimp only at hax
        simp only [h1, ↓reduceDIte, axisPoint_apply] at hax
        have hax_self : ax = ⟨idx.val / (2 * a) / 2, by omega⟩ := rfl
        simp only [hax_self, ↓reduceIte] at hax
        change (if h : 2 * ax.val + 1 < 2 * d - 1 then
            -((2 * (q ⟨2 * ax.val + 1, h⟩).val + 1 : ℕ) : ℝ)
          else -((lastLen : ℕ) : ℝ)) ≤ _ ∧
          _ ≤ ((2 * (q ⟨2 * ax.val, by omega⟩).val + 1 : ℕ) : ℝ) at hax
        by_cases heven : idx.val / (2 * a) % 2 = 0
        · simp only [heven, ↓reduceIte] at hax
          have hc_eq : (⟨2 * ax.val, by omega⟩ : Fin (2 * d - 1)) = ⟨c, hc⟩ :=
            Fin.ext (by dsimp only [ax, c]; omega)
          rw [hc_eq] at hax
          have hR : ((pos + 1 : ℕ) : ℝ) ≤ ((2 * (q ⟨c, hc⟩).val + 1 : ℕ) : ℝ) := by
            simpa only [Int.cast_natCast] using hax.2
          have hN : pos + 1 ≤ 2 * (q ⟨c, hc⟩).val + 1 := by exact_mod_cast hR
          dsimp only [c, pos] at hN ⊢
          omega
        · simp only [heven, ↓reduceIte] at hax
          have hodd : 2 * ax.val + 1 = c := by dsimp only [ax, c]; omega
          have hlt2 : 2 * ax.val + 1 < 2 * d - 1 := by omega
          simp only [hlt2, ↓reduceDIte] at hax
          have hc_eq : (⟨2 * ax.val + 1, hlt2⟩ : Fin (2 * d - 1)) = ⟨c, hc⟩ := Fin.ext hodd
          rw [hc_eq] at hax
          have hR : -((2 * (q ⟨c, hc⟩).val + 1 : ℕ) : ℝ) ≤ -((pos + 1 : ℕ) : ℝ) := by
            simpa only [Int.cast_neg, Int.cast_natCast] using hax.1
          have hN : pos + 1 ≤ 2 * (q ⟨c, hc⟩).val + 1 := by
            exact_mod_cast (by linarith :
              ((pos + 1 : ℕ) : ℝ) ≤ ((2 * (q ⟨c, hc⟩).val + 1 : ℕ) : ℝ))
          dsimp only [c, pos] at hN ⊢
          omega
      · intro hle ax'
        have hle' : pos ≤ 2 * (q ⟨c, hc⟩).val := hle
        unfold inst chunkGeoInstance chunkPts Q chunkQueryRect
        dsimp only
        simp only [h1, ↓reduceDIte, axisPoint_apply]
        by_cases hax' : ax' = ax
        · subst hax'
          have hax_self : ax = ⟨idx.val / (2 * a) / 2, by omega⟩ := rfl
          simp only [hax_self, ↓reduceIte]
          by_cases heven : idx.val / (2 * a) % 2 = 0
          · simp only [heven, ↓reduceIte]
            have hc_eq : (⟨2 * ax.val, by omega⟩ : Fin (2 * d - 1)) = ⟨c, hc⟩ :=
              Fin.ext (by dsimp only [ax, c]; omega)
            rw [hc_eq]
            constructor
            · split_ifs with hlt2
              · exact_mod_cast (by omega :
                  -((2 * (q ⟨2 * (idx.val / (2 * a) / 2) + 1, hlt2⟩).val + 1 : ℕ) : ℤ) ≤
                    ((pos + 1 : ℕ) : ℤ))
              · exact_mod_cast (by omega : -((lastLen : ℕ) : ℤ) ≤ ((pos + 1 : ℕ) : ℤ))
            · exact_mod_cast (by omega : pos + 1 ≤ 2 * (q ⟨c, hc⟩).val + 1)
          · simp only [heven, ↓reduceIte]
            have hodd : 2 * (idx.val / (2 * a) / 2) + 1 = c := by dsimp only [c]; omega
            have hlt2 : 2 * (idx.val / (2 * a) / 2) + 1 < 2 * d - 1 := by omega
            simp only [hlt2, ↓reduceDIte]
            have hc_eq : (⟨2 * (idx.val / (2 * a) / 2) + 1, hlt2⟩ : Fin (2 * d - 1)) = ⟨c, hc⟩ :=
              Fin.ext hodd
            rw [hc_eq]
            constructor
            · exact_mod_cast (by omega :
                -((2 * (q ⟨c, hc⟩).val + 1 : ℕ) : ℤ) ≤ -((pos + 1 : ℕ) : ℤ))
            · exact_mod_cast (by omega :
                -((pos + 1 : ℕ) : ℤ) ≤
                  ((2 * (q ⟨2 * (idx.val / (2 * a) / 2), by omega⟩).val + 1 : ℕ) : ℤ))
        · have hne_ax : ax' ≠ ⟨idx.val / (2 * a) / 2, by omega⟩ := hax'
          simp only [hne_ax, ↓reduceIte]
          constructor
          · split_ifs with hlt2
            · linarith [Nat.cast_nonneg (α := ℝ) (2 * (q ⟨2 * ax'.val + 1, hlt2⟩).val + 1)]
            · linarith [Nat.cast_nonneg (α := ℝ) lastLen]
          · positivity
    · have hge1 : (2 * d - 1) * (2 * a) ≤ idx.val := not_lt.mp h1
      simp only [h1, IsEmpty.exists_iff, false_or, hge1, true_and]
      by_cases h2 : idx.val < (6 * d - 2) * a
      · constructor
        · intro hall
          have hax := hall ⟨d - 1, by omega⟩
          unfold inst chunkGeoInstance chunkPts Q chunkQueryRect at hax
          dsimp only at hax
          simp only [h1, h2, ↓reduceDIte, axisPoint_apply, ↓reduceIte] at hax
          have hnot_lt : ¬ 2 * (d - 1) + 1 < 2 * d - 1 := by omega
          simp only [hnot_lt, ↓reduceDIte] at hax
          have hR : -((lastLen : ℕ) : ℝ) ≤
              -((idx.val - (2 * d - 1) * (2 * a) + 1 : ℕ) : ℝ) := by
            simpa using hax.1
          have hN : idx.val - (2 * d - 1) * (2 * a) + 1 ≤ lastLen := by
            exact_mod_cast (by linarith :
              ((idx.val - (2 * d - 1) * (2 * a) + 1 : ℕ) : ℝ) ≤ lastLen)
          omega
        · intro hlt ax'
          unfold inst chunkGeoInstance chunkPts Q chunkQueryRect
          dsimp only
          simp only [h1, h2, ↓reduceDIte, axisPoint_apply]
          by_cases hax' : ax' = ⟨d - 1, by omega⟩
          · subst hax'
            simp only [↓reduceIte]
            have hnot_lt : ¬ 2 * (d - 1) + 1 < 2 * d - 1 := by omega
            simp only [hnot_lt, ↓reduceDIte]
            constructor
            · have : ((idx.val - (2 * d - 1) * (2 * a) + 1 : ℕ) : ℝ) ≤ lastLen := by
                exact_mod_cast (by omega : idx.val - (2 * d - 1) * (2 * a) + 1 ≤ lastLen)
              push_cast at this ⊢
              linarith
            · push_cast
              linarith [Nat.cast_nonneg (α := ℝ) (idx.val - (2 * d - 1) * (2 * a)),
                Nat.cast_nonneg (α := ℝ) (q ⟨2 * (d - 1), by omega⟩).val]
          · simp only [hax', ↓reduceIte]
            constructor
            · split_ifs with hlt2
              · linarith [Nat.cast_nonneg (α := ℝ) (2 * (q ⟨2 * ax'.val + 1, hlt2⟩).val + 1)]
              · linarith [Nat.cast_nonneg (α := ℝ) lastLen]
            · positivity
      · have hnot_lt : ¬ idx.val < (2 * d - 1) * (2 * a) + lastLen := by omega
        simp only [hnot_lt, iff_false]
        intro hall
        have hax := hall ⟨0, hd⟩
        unfold inst chunkGeoInstance chunkPts Q chunkQueryRect at hax
        dsimp only at hax
        simp only [h1, h2, ↓reduceDIte, axisPoint_apply, ↓reduceIte] at hax
        have hR : ((2 * d * a + 1 + (idx.val - (6 * d - 2) * a) : ℕ) : ℝ) ≤
            ((2 * (q ⟨0, by omega⟩).val + 1 : ℕ) : ℝ) := by
          simpa using hax.2
        have hN : 2 * d * a + 1 + (idx.val - (6 * d - 2) * a) ≤
            2 * (q ⟨0, by omega⟩).val + 1 := by
          exact_mod_cast hR
        have hq0 : (q ⟨0, by omega⟩).val < a := (q _).isLt
        have h2a_le : 2 * a ≤ 2 * d * a := by nlinarith
        omega
  have hagg : ∀ x : Fin u,
      inst.toCLAVInstance.aggTime x (inst.queryRegions Q) =
        ((lastLen + w : ℕ) : ℝ) +
          ∑ c : Fin (2 * d - 1), (if x ∈ sf.sets (q c) then (1 : ℝ) else 0) := by
    intro x
    rw [CLAVInstance.aggTime_eq_sum]
    let pieceC : Fin (2 * d - 1) → Finset (Fin m) := fun c =>
      (Finset.range (2 * (q c).val + 1)).attach.image fun p =>
        ⟨c.val * (2 * a) + p.val, by
          have hp : p.val < 2 * (q c).val + 1 := mem_range.mp p.property
          have hq : (q c).val < a := (q c).isLt
          have h1 : (c.val + 1) * (2 * a) ≤ (2 * d - 1) * (2 * a) := Nat.mul_le_mul_right _ c.isLt
          have hexp : (c.val + 1) * (2 * a) = c.val * (2 * a) + 2 * a := by ring
          omega⟩
    let pieceLast : Finset (Fin m) :=
      (Finset.range lastLen).attach.image fun p =>
        ⟨(2 * d - 1) * (2 * a) + p.val, by
          have hp : p.val < lastLen := mem_range.mp p.property
          omega⟩
    have hdecomp : inst.queryRegions Q = (univ.biUnion pieceC) ∪ pieceLast := by
      ext idx
      rw [hmem_Q, mem_union, mem_biUnion]
      constructor
      · rintro (⟨h1, hle⟩ | ⟨hge, hlt⟩)
        · left
          let c : Fin (2 * d - 1) := ⟨idx.val / (2 * a),
            Nat.div_lt_of_lt_mul (by linarith [mul_comm (2 * d - 1) (2 * a)])⟩
          have hle' : idx.val % (2 * a) ≤ 2 * (q c).val := hle
          refine ⟨c, mem_univ c, mem_image.mpr ?_⟩
          refine ⟨⟨idx.val % (2 * a), mem_range.mpr (by omega)⟩, mem_attach _ _, ?_⟩
          exact Fin.ext (by
            dsimp only [c]
            have := Nat.div_add_mod idx.val (2 * a)
            linarith [mul_comm (idx.val / (2 * a)) (2 * a)])
        · right
          refine mem_image.mpr ⟨⟨idx.val - (2 * d - 1) * (2 * a), mem_range.mpr (by omega)⟩,
            mem_attach _ _, Fin.ext (by dsimp; omega)⟩
      · rintro (⟨c, _, hmem⟩ | hmem)
        · left
          obtain ⟨p, _, rfl⟩ := mem_image.mp hmem
          have hp : p.val < 2 * (q c).val + 1 := mem_range.mp p.property
          have hq : (q c).val < a := (q c).isLt
          have h1 : c.val * (2 * a) + p.val < (2 * d - 1) * (2 * a) := by
            have hle1 : (c.val + 1) * (2 * a) ≤ (2 * d - 1) * (2 * a) :=
              Nat.mul_le_mul_right _ c.isLt
            have hexp : (c.val + 1) * (2 * a) = c.val * (2 * a) + 2 * a := by ring
            omega
          refine ⟨h1, ?_⟩
          have hdiv : (c.val * (2 * a) + p.val) / (2 * a) = c.val := by
            rw [Nat.mul_comm c.val (2 * a), Nat.mul_add_div h2a, Nat.div_eq_of_lt (by omega),
              Nat.add_zero]
          have hmod : (c.val * (2 * a) + p.val) % (2 * a) = p.val := by
            rw [Nat.mul_comm c.val (2 * a), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hc_eq : (⟨(c.val * (2 * a) + p.val) / (2 * a),
              Nat.div_lt_of_lt_mul (by linarith [mul_comm (2 * d - 1) (2 * a)])⟩ :
              Fin (2 * d - 1)) = c := Fin.ext hdiv
          simp only [hmod, hc_eq]
          omega
        · right
          obtain ⟨p, _, rfl⟩ := mem_image.mp hmem
          have hp : p.val < lastLen := mem_range.mp p.property
          dsimp only
          omega
    have hdisj_union : Disjoint (univ.biUnion pieceC) pieceLast := by
      refine Finset.disjoint_left.mpr fun idx h1 h2 => ?_
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp h1
      obtain ⟨p, _, rfl⟩ := mem_image.mp hc
      obtain ⟨p2, _, heq⟩ := mem_image.mp h2
      have hp : p.val < 2 * (q c).val + 1 := mem_range.mp p.property
      have hq : (q c).val < a := (q c).isLt
      have hle1 : (c.val + 1) * (2 * a) ≤ (2 * d - 1) * (2 * a) := Nat.mul_le_mul_right _ c.isLt
      have hexp : (c.val + 1) * (2 * a) = c.val * (2 * a) + 2 * a := by ring
      have hval := Fin.mk.inj heq
      omega
    have hdisj_C : Set.PairwiseDisjoint (univ : Finset (Fin (2 * d - 1))) pieceC := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun idx h1 h2 => ?_
      obtain ⟨p₁, _, rfl⟩ := mem_image.mp h1
      obtain ⟨p₂, _, heq⟩ := mem_image.mp h2
      have hp₁ : p₁.val < 2 * a := lt_of_lt_of_le (mem_range.mp p₁.property) (by
        have := (q c₁).isLt; omega)
      have hp₂ : p₂.val < 2 * a := lt_of_lt_of_le (mem_range.mp p₂.property) (by
        have := (q c₂).isLt; omega)
      have hval := Fin.mk.inj heq
      have hdiv1 : (c₁.val * (2 * a) + p₁.val) / (2 * a) = c₁.val := by
        rw [Nat.mul_comm c₁.val (2 * a), Nat.mul_add_div h2a, Nat.div_eq_of_lt hp₁, Nat.add_zero]
      have hdiv2 : (c₂.val * (2 * a) + p₂.val) / (2 * a) = c₂.val := by
        rw [Nat.mul_comm c₂.val (2 * a), Nat.mul_add_div h2a, Nat.div_eq_of_lt hp₂, Nat.add_zero]
      exact hne (Fin.ext (by rw [← hdiv1, ← hdiv2, hval]))
    rw [hdecomp, sum_union hdisj_union, sum_biUnion hdisj_C]
    have hsum_last : ∑ idx ∈ pieceLast, inst.time x idx = (lastLen : ℝ) := by
      rw [sum_image (fun p₁ _ p₂ _ h => Subtype.ext (by have := Fin.mk.inj h; omega))]
      have hterm : ∀ p ∈ (Finset.range lastLen).attach,
          inst.time x ⟨(2 * d - 1) * (2 * a) + p.val, by
            have hp : p.val < lastLen := mem_range.mp p.property
            omega⟩ = 1 := by
        intro p _
        have hp : p.val < lastLen := mem_range.mp p.property
        unfold inst chunkGeoInstance
        dsimp only
        have hnot1 : ¬ (2 * d - 1) * (2 * a) + p.val < (2 * d - 1) * (2 * a) := by omega
        have hlt2 : (2 * d - 1) * (2 * a) + p.val < (6 * d - 2) * a := by omega
        simp only [hnot1, hlt2, ↓reduceIte]
      rw [sum_congr rfl hterm, sum_const, card_attach, card_range, nsmul_eq_mul, mul_one]
    have hsum_C : ∀ c : Fin (2 * d - 1),
        ∑ idx ∈ pieceC c, inst.time x idx =
          ((q c).val : ℝ) + (if x ∈ sf.sets (q c) then (1 : ℝ) else 0) := by
      intro c
      rw [sum_image (fun p₁ _ p₂ _ h => Subtype.ext (by have := Fin.mk.inj h; omega))]
      have hterm : ∀ p : {y // y ∈ Finset.range (2 * (q c).val + 1)},
          inst.time x ⟨c.val * (2 * a) + p.val, by
            have hp : p.val < 2 * (q c).val + 1 := mem_range.mp p.property
            have hq : (q c).val < a := (q c).isLt
            have h1 : (c.val + 1) * (2 * a) ≤ (2 * d - 1) * (2 * a) :=
              Nat.mul_le_mul_right _ c.isLt
            have hexp : (c.val + 1) * (2 * a) = c.val * (2 * a) + 2 * a := by ring
            omega⟩ =
          (if p.val % 2 = 0 then
            if x ∈ sf.sets ⟨p.val / 2, by
              have hp : p.val < 2 * (q c).val + 1 := mem_range.mp p.property
              have hq : (q c).val < a := (q c).isLt
              omega⟩ then 1 else 0
          else
            if x ∉ sf.sets ⟨p.val / 2, by
              have hp : p.val < 2 * (q c).val + 1 := mem_range.mp p.property
              have hq : (q c).val < a := (q c).isLt
              omega⟩ then 1 else 0) := by
        intro p
        have hp : p.val < 2 * (q c).val + 1 := mem_range.mp p.property
        have hq : (q c).val < a := (q c).isLt
        have h1 : c.val * (2 * a) + p.val < (2 * d - 1) * (2 * a) := by
          have hle1 : (c.val + 1) * (2 * a) ≤ (2 * d - 1) * (2 * a) :=
            Nat.mul_le_mul_right _ c.isLt
          have hexp : (c.val + 1) * (2 * a) = c.val * (2 * a) + 2 * a := by ring
          omega
        have hmod : (c.val * (2 * a) + p.val) % (2 * a) = p.val := by
          rw [Nat.mul_comm c.val (2 * a), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        unfold inst chunkGeoInstance
        dsimp only
        simp only [h1, ↓reduceIte, hmod]
      rw [sum_congr rfl fun p _ => hterm p]
      let g : ℕ → ℝ := fun k =>
        if hk : k / 2 < a then
          if k % 2 = 0 then
            if x ∈ sf.sets ⟨k / 2, hk⟩ then 1 else 0
          else
            if x ∉ sf.sets ⟨k / 2, hk⟩ then 1 else 0
        else 0
      have hg_eq : ∑ p ∈ (Finset.range (2 * (q c).val + 1)).attach,
          (if p.val % 2 = 0 then
            if x ∈ sf.sets ⟨p.val / 2, by
              have hp : p.val < 2 * (q c).val + 1 := mem_range.mp p.property
              have hq : (q c).val < a := (q c).isLt
              omega⟩ then (1 : ℝ) else 0
          else
            if x ∉ sf.sets ⟨p.val / 2, by
              have hp : p.val < 2 * (q c).val + 1 := mem_range.mp p.property
              have hq : (q c).val < a := (q c).isLt
              omega⟩ then 1 else 0) =
          ∑ k ∈ Finset.range (2 * (q c).val + 1), g k := by
        rw [← Finset.sum_attach (Finset.range (2 * (q c).val + 1)) g]
        refine sum_congr rfl fun p _ => ?_
        have hp : p.val < 2 * (q c).val + 1 := mem_range.mp p.property
        have hq : (q c).val < a := (q c).isLt
        have hdiv : p.val / 2 < a := by omega
        simp only [g, hdiv, ↓reduceDIte]
      rw [hg_eq, sum_range_succ]
      have hpair_sum : ∀ m₀ : ℕ, m₀ ≤ (q c).val →
          ∑ k ∈ Finset.range (2 * m₀), g k = (m₀ : ℝ) := by
        intro m₀
        induction m₀ with
        | zero => intro _; simp
        | succ m₀ ih =>
          intro hle
          have h2 : 2 * (m₀ + 1) = 2 * m₀ + 1 + 1 := by omega
          rw [h2, sum_range_succ, sum_range_succ, ih (by omega)]
          have hm₀a : m₀ < a := lt_of_lt_of_le (by omega) (Nat.le_of_lt (q c).isLt)
          have hpair1 : g (2 * m₀) + g (2 * m₀ + 1) = 1 := by
            have hd1 : (2 * m₀) / 2 = m₀ := by omega
            have hd2 : (2 * m₀ + 1) / 2 = m₀ := by omega
            have hm1 : (2 * m₀) % 2 = 0 := by omega
            have hm2 : (2 * m₀ + 1) % 2 ≠ 0 := by omega
            have hlt1 : (2 * m₀) / 2 < a := by omega
            have hlt2 : (2 * m₀ + 1) / 2 < a := by omega
            simp only [g, hlt1, hlt2, ↓reduceDIte, hm1, hm2, ↓reduceIte]
            have hf1 : (⟨(2 * m₀) / 2, hlt1⟩ : Fin a) = ⟨m₀, hm₀a⟩ := Fin.ext hd1
            have hf2 : (⟨(2 * m₀ + 1) / 2, hlt2⟩ : Fin a) = ⟨m₀, hm₀a⟩ := Fin.ext hd2
            rw [hf1, hf2]
            by_cases hmem : x ∈ sf.sets ⟨m₀, hm₀a⟩ <;> simp [hmem]
          push_cast
          linarith
      rw [hpair_sum (q c).val le_rfl]
      have hlast_g : g (2 * (q c).val) = if x ∈ sf.sets (q c) then 1 else 0 := by
        have hd1 : (2 * (q c).val) / 2 = (q c).val := by omega
        have hlt1 : (2 * (q c).val) / 2 < a := by rw [hd1]; exact (q c).isLt
        have hm1 : (2 * (q c).val) % 2 = 0 := by omega
        simp only [g, hlt1, ↓reduceDIte, hm1, ↓reduceIte]
        have hf1 : (⟨(2 * (q c).val) / 2, hlt1⟩ : Fin a) = q c := Fin.ext hd1
        rw [hf1]
      rw [hlast_g]
    rw [hsum_last, sum_congr rfl fun c _ => hsum_C c, sum_add_distrib]
    have hw_eq : ∑ c : Fin (2 * d - 1), ((q c).val : ℝ) = (w : ℝ) := by
      rw [← Nat.cast_sum]
    rw [hw_eq, Nat.cast_add]
    ring
  rw [GeoCLAVInstance.geoClavCount_eq, CLAVInstance.clavCount_eq_card_qualifyingUsers,
    SetFamilyInstance.interCount_eq_card_queryInter]
  congr 1
  ext x
  rw [CLAVInstance.mem_qualifyingUsers_iff, SetFamilyInstance.mem_queryInter_iff, hagg x]
  have hsum_card : ∑ c : Fin (2 * d - 1), (if x ∈ sf.sets (q c) then (1 : ℝ) else 0) =
      ((univ.filter fun c : Fin (2 * d - 1) => x ∈ sf.sets (q c)).card : ℝ) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [hsum_card, ← Nat.cast_add, Nat.cast_le]
  have hiff : 2 * d * a + 1 ≤
      lastLen + w + (univ.filter fun c : Fin (2 * d - 1) => x ∈ sf.sets (q c)).card ↔
      2 * d - 1 ≤ (univ.filter fun c : Fin (2 * d - 1) => x ∈ sf.sets (q c)).card := by omega
  rw [hiff]
  constructor
  · intro hge j hj
    obtain ⟨c, _, rfl⟩ := mem_image.mp hj
    have heq : (univ.filter fun c : Fin (2 * d - 1) => x ∈ sf.sets (q c)) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simpa [Fintype.card_fin] using hge)
    have hmem : c ∈ univ.filter (fun c : Fin (2 * d - 1) => x ∈ sf.sets (q c)) := by
      rw [heq]; exact mem_univ c
    exact (mem_filter.mp hmem).2
  · intro hall
    have heq : (univ.filter fun c : Fin (2 * d - 1) => x ∈ sf.sets (q c)) = univ :=
      filter_true_of_mem fun c _ => hall (q c) (mem_image.mpr ⟨c, mem_univ c, rfl⟩)
    rw [heq, card_univ, Fintype.card_fin]

/-- Nonnegative `w`-bit integer-coordinate translate of `chunkGeoInstance`: shifts every point
coordinate by `+(2 * d * a + 1)` so all coordinates lie in `[0, m + 1] ⊆ Fin (2 ^ w)`. -/
def shiftedChunkGeoInstance (d a m u : ℕ) (hd : 0 < d) (ha : 0 < a) (hm : (6 * d - 2) * a ≤ m)
    (sf : SetFamilyInstance u a) : GeoCLAVInstance d u m where
  toCLAVInstance := (chunkGeoInstance d a m u hd ha hm sf).toCLAVInstance
  pts idx c := chunkPts d a m hd ha hm idx c + ((2 * d * a + 1 : ℕ) : ℝ)
  pts_injective := fun i j hij => chunkPts_injective d a m hd ha hm (funext fun c => by
    have h := congrFun hij c
    linarith)

/-- Every coordinate of `shiftedChunkGeoInstance` is a nonnegative integer `< m + 2 < 2 ^ w`. -/
theorem shiftedChunkGeoInstance_intPts (d a m u w : ℕ) (hd : 0 < d) (ha : 0 < a)
    (hm : (6 * d - 2) * a ≤ m) (hmw : m + 2 < 2 ^ w) (sf : SetFamilyInstance u a)
    (idx : Fin m) (c : Fin d) :
    ∃ x : Fin (2 ^ w),
      (shiftedChunkGeoInstance d a m u hd ha hm sf).pts idx c = (x.val : ℝ) := by
  have h2da : 2 * d * a ≤ m := by
    have : 2 * d ≤ 6 * d - 2 := by omega
    exact (Nat.mul_le_mul_right a this).trans hm
  have h4da : 4 * d * a ≤ (6 * d - 2) * a := by
    have : 4 * d ≤ 6 * d - 2 := by omega
    exact Nat.mul_le_mul_right a this
  have h2a_le : 2 * d * a + 2 * a ≤ m := by
    have : (2 * d + 2) * a ≤ (6 * d - 2) * a := Nat.mul_le_mul_right a (by omega)
    nlinarith
  have h2a_pos : 0 < 2 * a := by omega
  change ∃ x : Fin (2 ^ w),
    chunkPts d a m hd ha hm idx c + ((2 * d * a + 1 : ℕ) : ℝ) = (x.val : ℝ)
  unfold chunkPts
  split_ifs with h1 h2
  · rw [axisPoint_apply]
    split_ifs with hax hce
    · refine ⟨⟨2 * d * a + 1 + (idx.val % (2 * a) + 1), ?_⟩, ?_⟩
      · have hmod : idx.val % (2 * a) < 2 * a := Nat.mod_lt _ h2a_pos
        omega
      · rw [Int.cast_natCast]; push_cast; ring
    · refine ⟨⟨2 * d * a + 1 - (idx.val % (2 * a) + 1), ?_⟩, ?_⟩
      · omega
      · have hmod : idx.val % (2 * a) < 2 * a := Nat.mod_lt _ h2a_pos
        have hle : idx.val % (2 * a) + 1 ≤ 2 * d * a + 1 := by nlinarith
        rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub hle]
        push_cast; ring
    · refine ⟨⟨2 * d * a + 1, by omega⟩, by simp⟩
  · rw [axisPoint_apply]
    split_ifs with hax
    · have hle : idx.val - (2 * d - 1) * (2 * a) + 1 ≤ 2 * d * a + 1 := by
        have h6 : (2 * d - 1) * (2 * a) + 2 * d * a = (6 * d - 2) * a := by
          zify [show 1 ≤ 2 * d by omega, show 2 ≤ 6 * d by omega]; ring
        omega
      refine ⟨⟨2 * d * a + 1 - (idx.val - (2 * d - 1) * (2 * a) + 1), by omega⟩, ?_⟩
      rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub hle]
      push_cast; ring
    · refine ⟨⟨2 * d * a + 1, by omega⟩, by simp⟩
  · rw [axisPoint_apply]
    split_ifs with hax
    · refine ⟨⟨2 * d * a + 1 + (2 * d * a + 1 + (idx.val - (6 * d - 2) * a)), ?_⟩, ?_⟩
      · have := idx.isLt
        have h24 : 2 * d * a + 2 * d * a = 4 * d * a := by ring
        omega
      · rw [Int.cast_natCast]; push_cast; ring
    · refine ⟨⟨2 * d * a + 1, by omega⟩, by simp⟩

/-- Integer-coordinate `w`-bit translate of `chunkQueryRect d a q` by `+(2 * d * a + 1)`. -/
def shiftedChunkQueryRect (d a m w : ℕ) (hd : 0 < d) (ha : 0 < a) (hm : (6 * d - 2) * a ≤ m)
    (hmw : m + 2 < 2 ^ w) (q : Fin (2 * d - 1) → Fin a) :
    Fin d → Fin (2 ^ w) × Fin (2 ^ w) :=
  let wq : ℕ := ∑ c : Fin (2 * d - 1), (q c).val
  let lastLen : ℕ := (2 * d * a + 1) - wq - (2 * d - 1)
  have h2da : 2 * d * a ≤ m := by
    have : 2 * d ≤ 6 * d - 2 := by omega
    exact (Nat.mul_le_mul_right a this).trans hm
  have h2a_le : 2 * d * a + 2 * a ≤ m := by
    have : (2 * d + 2) * a ≤ (6 * d - 2) * a := Nat.mul_le_mul_right a (by omega)
    nlinarith
  fun ax =>
    let lo : Fin (2 ^ w) :=
      if h : 2 * ax.val + 1 < 2 * d - 1 then
        ⟨2 * d * a + 1 - (2 * (q ⟨2 * ax.val + 1, h⟩).val + 1), by omega⟩
      else
        ⟨2 * d * a + 1 - lastLen, by omega⟩
    let hi : Fin (2 ^ w) :=
      ⟨2 * d * a + 1 + (2 * (q ⟨2 * ax.val, by omega⟩).val + 1), by
        have := (q ⟨2 * ax.val, by omega⟩).isLt
        omega⟩
    (lo, hi)

/-- Exactness of the integer-coordinate shifted `2d`-chunk reduction (`main.tex:779-791`). -/
theorem shiftedChunkGeoInstance_geoClavCount (d a m u w : ℕ) (hd : 0 < d) (ha : 0 < a)
    (hm : (6 * d - 2) * a ≤ m) (hmw : m + 2 < 2 ^ w)
    (sf : SetFamilyInstance u a) (q : Fin (2 * d - 1) → Fin a) :
    (shiftedChunkGeoInstance d a m u hd ha hm sf).geoClavCount
        (intHyperrect (shiftedChunkQueryRect d a m w hd ha hm hmw q))
        ((2 * d * a + 1 : ℕ) : ℝ) =
      sf.interCount (univ.image q) := by
  rw [← chunkGeoInstance_geoClavCount d a m u hd ha hm sf q]
  rw [GeoCLAVInstance.geoClavCount_eq, GeoCLAVInstance.geoClavCount_eq]
  change (chunkGeoInstance d a m u hd ha hm sf).toCLAVInstance.clavCount _ _ = _
  congr 1
  ext idx
  rw [GeoCLAVInstance.mem_queryRegions_iff, GeoCLAVInstance.mem_queryRegions_iff,
    Hyperrectangle.mem_iff, Hyperrectangle.mem_iff]
  refine forall_congr' fun ax => ?_
  simp only [intHyperrect_lo, intHyperrect_hi, shiftedChunkQueryRect, shiftedChunkGeoInstance,
    chunkGeoInstance, chunkQueryRect]
  have hloEq :
      ((if h : 2 * ax.val + 1 < 2 * d - 1 then
          (⟨2 * d * a + 1 - (2 * (q ⟨2 * ax.val + 1, h⟩).val + 1), by
            have : 2 * d ≤ 6 * d - 2 := by omega
            have : 2 * d * a ≤ m := (Nat.mul_le_mul_right a this).trans hm
            omega⟩ : Fin (2 ^ w))
        else
          ⟨2 * d * a + 1 - ((2 * d * a + 1) - (∑ c : Fin (2 * d - 1), (q c).val) - (2 * d - 1)),
            by
            have : 2 * d ≤ 6 * d - 2 := by omega
            have : 2 * d * a ≤ m := (Nat.mul_le_mul_right a this).trans hm
            omega⟩).val : ℝ) =
      (if h : 2 * ax.val + 1 < 2 * d - 1 then
        -((2 * (q ⟨2 * ax.val + 1, h⟩).val + 1 : ℕ) : ℝ)
      else
        -(((2 * d * a + 1) - (∑ c : Fin (2 * d - 1), (q c).val) - (2 * d - 1) : ℕ) : ℝ)) +
      ((2 * d * a + 1 : ℕ) : ℝ) := by
    split_ifs with h
    · have hqlt : (q ⟨2 * ax.val + 1, h⟩).val < a := (q _).isLt
      have hle : 2 * (q ⟨2 * ax.val + 1, h⟩).val + 1 ≤ 2 * d * a + 1 := by nlinarith
      dsimp only
      rw [Nat.cast_sub hle]
      push_cast; ring
    · have hle : (2 * d * a + 1) - (∑ c : Fin (2 * d - 1), (q c).val) - (2 * d - 1) ≤
          2 * d * a + 1 := by omega
      dsimp only
      rw [Nat.cast_sub hle]
      push_cast; ring
  have hhiEq :
      ((2 * d * a + 1 + (2 * (q ⟨2 * ax.val, by omega⟩).val + 1) : ℕ) : ℝ) =
      ((2 * (q ⟨2 * ax.val, by omega⟩).val + 1 : ℕ) : ℝ) +
      ((2 * d * a + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hloEq, hhiEq]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)

/-- **Theorem 4.2 (`thm:condlb1`, `main.tex:793-797`)**:
assume Conjecture 3 (`FastQuerySetDisjointnessConjecture (2 * d - 1) s`) holds for fixed `d ≥ 1`
and `s`. Then there exists a polylogarithmic user cap `c` such that ANY static cell-probe data
structure for `d`-dimensional Geometric-CLAV with `m` points (with `w`-bit integer coordinates,
even restricted to `n ≤ (log(m + 2))^c + 1` users) achieving `O((log m)^s)` query time requires
`Ω(m ^ (2 * d - 1 - o(1)))` words of space. -/
theorem thm_condlb1 {d s : ℕ} (hd : 1 ≤ d)
    (hconj : FastQuerySetDisjointnessConjecture (2 * d - 1) s) :
    ∃ c : ℕ, ∀ S T : ℕ → ℕ,
      SolvesGeoCLAVPolyLogUsers d c S T → IsPolyLog T s →
      IsPowerMinusLittleO S (2 * d - 1) := by
  classical
  obtain ⟨c, hc⟩ := hconj
  refine ⟨c, fun S T hgeo hpoly => ?_⟩
  set K : ℕ := 6 * d - 2
  have hKpos : 0 < K := by omega
  have hres : ∀ r : Fin K, IsPowerMinusLittleO (fun a => S (K * a + r.val)) (2 * d - 1) := by
    intro r
    let Sr : ℕ → ℕ := fun a => S (K * a + r.val)
    let Tr : ℕ → ℕ := fun a => T (K * a + r.val)
    have hsol : SolvesFastQuerySetDisjointness (2 * d - 1) c Sr Tr := by
      refine ⟨Nat.log 2 (K + 2) + 2, fun a u w ha _hu_lo hu_hi hw => ?_⟩
      set m := K * a + r.val
      have hm_ge : (6 * d - 2) * a ≤ m := Nat.le_add_right _ _
      have ha_le_m : a ≤ m := by
        calc a = 1 * a := (one_mul a).symm
          _ ≤ K * a := Nat.mul_le_mul_right a hKpos
          _ ≤ m := hm_ge
      have hu_m : (u : ℝ) ≤ (Real.log (m + 2 : ℝ)) ^ c + 1 := by
        have hlog_le : Real.log (a + 2 : ℝ) ≤ Real.log (m + 2 : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + 2 ≤ m + 2))
        have hlog_nn : 0 ≤ Real.log (a + 2 : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + 2))
        have hpow_le := pow_le_pow_left₀ hlog_nn hlog_le c
        linarith
      have hw_m : Nat.log 2 (u + m + 2) + 1 ≤ w := by
        have hm_le : u + m + 2 ≤ (K + 2) * (u + a + 2) := by
          have hr_lt : r.val < K := r.isLt
          have hm_def : m = K * a + r.val := rfl
          nlinarith
        have hpow_le : K + 2 < 2 ^ (Nat.log 2 (K + 2) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (K + 2)
        have hmul_le : u + m + 2 ≤ 2 ^ (Nat.log 2 (K + 2) + 1) * (u + a + 2) :=
          hm_le.trans (Nat.mul_le_mul_right _ hpow_le.le)
        have hlog_pow_mul :
            ∀ t : ℕ, Nat.log 2 ((u + a + 2) * 2 ^ t) = Nat.log 2 (u + a + 2) + t := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ, ← mul_assoc, Nat.log_mul_base (by decide) (by positivity), ih]
            omega
        have hlog_mul : Nat.log 2 (2 ^ (Nat.log 2 (K + 2) + 1) * (u + a + 2)) =
            Nat.log 2 (K + 2) + 1 + Nat.log 2 (u + a + 2) := by
          rw [mul_comm, hlog_pow_mul, add_comm]
        have hlog_le : Nat.log 2 (u + m + 2) ≤
            Nat.log 2 (K + 2) + 1 + Nat.log 2 (u + a + 2) :=
          (Nat.log_mono_right hmul_le).trans_eq hlog_mul
        omega
      have hkpos : (0 : ℝ) < ((2 * d * a + 1 : ℕ) : ℝ) := by positivity
      have hmw : m + 2 < 2 ^ w := by
        have h1 : u + m + 2 < 2 ^ (Nat.log 2 (u + m + 2) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (u + m + 2)
        have h2 : 2 ^ (Nat.log 2 (u + m + 2) + 1) ≤ 2 ^ w :=
          Nat.pow_le_pow_right (by decide) hw_m
        omega
      obtain ⟨sch, hS, hw_eq, hT, hans⟩ :=
        hgeo u m w ((2 * d * a + 1 : ℕ) : ℝ) hkpos hu_m hw_m
      let encInst : SetFamilyInstance u a →
          {inst : GeoCLAVInstance d u m //
            ∀ j c, ∃ x : Fin (2 ^ w), inst.pts j c = (x.val : ℝ)} := fun sf =>
        ⟨shiftedChunkGeoInstance d a m u hd ha hm_ge sf,
          shiftedChunkGeoInstance_intPts d a m u w hd ha hm_ge hmw sf⟩
      let encQuery : {Q : Finset (Fin a) // Q.card = 2 * d - 1} →
          (Fin d → Fin (2 ^ w) × Fin (2 ^ w)) :=
        fun q => shiftedChunkQueryRect d a m w hd ha hm_ge hmw (fun c : Fin (2 * d - 1) =>
          (q.val.equivFin.symm ⟨c.val, q.property.symm ▸ c.isLt⟩).val)
      refine ⟨sch.reduce encInst encQuery (fun cnt => decide (0 < cnt)),
        by simpa [Sr] using hS, by simpa using hw_eq,
        sch.reduce_hasQueryTimeBound encInst encQuery _ hT, fun sf q => ?_⟩
      rw [sch.reduce_answer, hans, shiftedChunkGeoInstance_geoClavCount]
      have himg : univ.image (fun c : Fin (2 * d - 1) =>
          (q.val.equivFin.symm ⟨c.val, q.property.symm ▸ c.isLt⟩).val) = q.val := by
        ext x
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨c, rfl⟩
          exact (q.val.equivFin.symm _).property
        · intro hx
          let idx := q.val.equivFin ⟨x, hx⟩
          have hidx_lt : idx.val < 2 * d - 1 := lt_of_lt_of_eq idx.isLt q.property
          refine ⟨⟨idx.val, hidx_lt⟩, ?_⟩
          simp [idx]
      rw [himg, sf.isNotDisjoint_eq_decide]
      simp only [SetFamilyInstance.interCount_pos_iff]
    have hpoly_r : IsPolyLog Tr s := by
      obtain ⟨C, hC, hT⟩ := hpoly
      have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
      set α : ℝ := Real.log (K + 1 : ℝ) / Real.log 3 + 1
      have hα_pos : 0 < α := by
        have : 0 ≤ Real.log (K + 1 : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 1))
        positivity
      refine ⟨C * α ^ s, by positivity, fun a ha => ?_⟩
      have hm1 : 1 ≤ K * a + r.val := by nlinarith
      have hT_a := hT (K * a + r.val) hm1
      have hm_le : (K * a + r.val + 2 : ℝ) ≤ (K + 1 : ℝ) * (a + 2 : ℝ) := by
        have hr_lt : r.val < K := r.isLt
        exact_mod_cast (by nlinarith : K * a + r.val + 2 ≤ (K + 1) * (a + 2))
      have hlog_ge3 : Real.log 3 ≤ Real.log (a + 2 : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ a + 2))
      have hlog_m : Real.log (K * a + r.val + 2 : ℝ) ≤ α * Real.log (a + 2 : ℝ) := by
        have h1 : Real.log (K * a + r.val + 2 : ℝ) ≤ Real.log ((K + 1 : ℝ) * (a + 2 : ℝ)) :=
          Real.log_le_log (by positivity) hm_le
        rw [Real.log_mul (by positivity) (by positivity)] at h1
        have h2 : Real.log (K + 1 : ℝ) ≤
            (Real.log (K + 1 : ℝ) / Real.log 3) * Real.log (a + 2 : ℝ) := by
          have hnn : 0 ≤ Real.log (K + 1 : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 1))
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog3_pos]
          exact mul_le_mul_of_nonneg_left hlog_ge3 hnn
        dsimp only [α]
        linarith
      have hlog_nn : 0 ≤ Real.log (K * a + r.val + 2 : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K * a + r.val + 2))
      calc (Tr a : ℝ) = (T (K * a + r.val) : ℝ) := rfl
        _ ≤ C * (Real.log ((K * a + r.val : ℕ) + 2 : ℝ)) ^ s := hT_a
        _ = C * (Real.log (K * a + r.val + 2 : ℝ)) ^ s := by push_cast; rfl
        _ ≤ C * (α * Real.log (a + 2 : ℝ)) ^ s := by gcongr
        _ = C * α ^ s * (Real.log (a + 2 : ℝ)) ^ s := by rw [mul_pow]; ring
    exact hc Sr Tr hsol hpoly_r
  intro ε hε
  have : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
  choose Cr hCr_pos a0r ha0r using fun r : Fin K => hres r ε hε
  let Cmin : ℝ := (univ.image Cr).min' (univ_nonempty.image _)
  have hCmin_pos : 0 < Cmin := by
    obtain ⟨r, _, hr⟩ := mem_image.mp (min'_mem (univ.image Cr) (univ_nonempty.image _))
    dsimp only [Cmin]
    rw [← hr]
    exact hCr_pos r
  have hCmin_le : ∀ r : Fin K, Cmin ≤ Cr r :=
    fun r => min'_le (univ.image Cr) (Cr r) (mem_image.mpr ⟨r, mem_univ r, rfl⟩)
  let Amax : ℕ := (univ.image fun r : Fin K => max 1 (a0r r)).max' (univ_nonempty.image _)
  have hAmax_ge : ∀ r : Fin K, max 1 (a0r r) ≤ Amax :=
    fun r => le_max' (univ.image fun r : Fin K => max 1 (a0r r)) _
      (mem_image.mpr ⟨r, mem_univ r, rfl⟩)
  set factor : ℝ := if 0 ≤ ((2 * d - 1 : ℕ) : ℝ) - ε then
      ((2 * (K : ℝ)) ^ (((2 * d - 1 : ℕ) : ℝ) - ε))⁻¹ else 1
  have hfactor_pos : 0 < factor := by
    dsimp only [factor]; split_ifs <;> positivity
  refine ⟨Cmin * factor, by positivity, K * Amax, fun m hm => ?_⟩
  let a := m / K
  let r : Fin K := ⟨m % K, Nat.mod_lt m hKpos⟩
  have hm_eq : K * a + r.val = m := Nat.div_add_mod m K
  have ha_ge : max 1 (a0r r) ≤ a := by
    have h1 : Amax ≤ a := (Nat.le_div_iff_mul_le hKpos).mpr (by linarith [mul_comm K Amax])
    exact (hAmax_ge r).trans h1
  have ha1 : 1 ≤ a := le_trans (le_max_left _ _) ha_ge
  have ha0 : a0r r ≤ a := le_trans (le_max_right _ _) ha_ge
  have hbound_a : Cr r * (a : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) - ε) ≤ (S m : ℝ) := by
    simpa only [hm_eq] using ha0r r a ha0
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hm_le_Ka : (m : ℝ) ≤ (2 * (K : ℝ)) * (a : ℝ) := by
    have hr_lt : r.val < K := r.isLt
    have hnat : m ≤ 2 * K * a := by nlinarith
    exact_mod_cast hnat
  have hm_ge_a : (a : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by nlinarith : a ≤ m)
  have hpow_cmp : factor * (m : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) - ε) ≤
      (a : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) - ε) := by
    dsimp only [factor]
    split_ifs with hexp
    · rw [inv_mul_le_iff₀ (by positivity)]
      calc (m : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) - ε)
          ≤ ((2 * (K : ℝ)) * (a : ℝ)) ^ (((2 * d - 1 : ℕ) : ℝ) - ε) :=
            Real.rpow_le_rpow (by positivity) hm_le_Ka hexp
        _ = (2 * (K : ℝ)) ^ (((2 * d - 1 : ℕ) : ℝ) - ε) *
              (a : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) - ε) :=
            Real.mul_rpow (by positivity) ha_pos.le
    · rw [one_mul]
      exact Real.rpow_le_rpow_of_nonpos ha_pos hm_ge_a (le_of_not_ge hexp)
  calc Cmin * factor * (m : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) - ε)
      = Cmin * (factor * (m : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) - ε)) := by ring
    _ ≤ Cr r * (a : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) - ε) :=
        mul_le_mul (hCmin_le r) hpow_cmp (by positivity) (hCr_pos r).le
    _ ≤ (S m : ℝ) := hbound_a

end Papers.arxiv_2601_09489
