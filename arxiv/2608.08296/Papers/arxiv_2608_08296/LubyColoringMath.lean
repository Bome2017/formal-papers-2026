module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.BitPair
public import Papers.arxiv_2608_08296.GraphCSR
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mathematical Core of Luby's Deterministic `(deg + 1)`-List Coloring Algorithm

This module proves the pure mathematical foundations for the deterministic CREW PRAM sorted
`(deg + 1)`-list coloring subroutine used to instantiate Property (B) in
`Corollary~\ref{cor:coloring-linear}` (`main.tex` L479–488), following Luby (1993) §4:

- `SortedPalette`: CSR-like flat storage of strictly increasing vertex palettes `C(v)` of size
  `H.degree v + 1` with colors `< colorBound`.
- `bit_mono_of_prefix_eq` and `paletteBitSplit`: monotonicity of color bit `b` across any sorted
  slice sharing bits `> b`, enabling `O(log n)` binary-search bisection.
- `luby_bisect_ineq` and `luby_rounded_bisect_ineq`: Luby's collision-probability potential
  inequality and its `M_t`-dyadic rounding bound.
- `splitAlpha0`, `splitAlpha1`, `edgePot_avg_eq`, and `luby_bitPair_min_step`: exact `t`-bit
  uniform bit-splitting reduction from biased edge penalties to `bitPair_linear`.
- `luby_initial_potential`, `luby_conflict_resolution_progress`, and `five_eighths_rounds_zero`:
  initial potential `≤ n'/2`, deterministic conflict resolution coloring `≥ 3/8` of remaining
  vertices per round, and `O(log n')` round termination.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Sorted `(deg + 1)`-Palette CSR Representation -/

/-- Flat CSR storage of strictly increasing palettes `C(v)` of size `H.degree v + 1` with
all colors `< colorBound`. -/
structure SortedPalette {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (w colorBound : ℕ) (mem : Mem) (palOff palData : ArrId) : Prop where
  /-- Initial palette offset is `0`. -/
  off_zero : mem palOff 0 = 0
  /-- Vertex `v`'s palette has exact size `H.degree v + 1`. -/
  off_succ : ∀ v : Fin n, mem palOff (v.1 + 1) = mem palOff v.1 + (H.degree v + 1)
  /-- Total palette entries fit in `w` bits. -/
  total_lt : mem palOff n < 2 ^ w
  /-- Each vertex's palette slice is strictly increasing. -/
  strict_inc : ∀ v : Fin n, ∀ i j,
    mem palOff v.1 ≤ i → i < j → j < mem palOff (v.1 + 1) →
    mem palData i < mem palData j
  /-- Every color stored in `palData` is `< colorBound`. -/
  color_lt : ∀ v : Fin n, ∀ i,
    mem palOff v.1 ≤ i → i < mem palOff (v.1 + 1) →
    mem palData i < colorBound

/-- `mem palOff` is monotone on `0..n`. -/
theorem SortedPalette.off_mono {n w colorBound : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {mem : Mem} {palOff palData : ArrId}
    (hP : SortedPalette H w colorBound mem palOff palData)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : mem palOff a ≤ mem palOff b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_refl _
  | succ k ih =>
    by_cases hEq : a = k + 1
    · subst hEq; exact le_refl _
    · have hk : k < n := by omega
      have hStep := hP.off_succ ⟨k, hk⟩
      dsimp only at hStep
      have hih := ih (by omega) (by omega)
      omega

/-- The final palette offset equals `n + 2 * H.edgeFinset.card`. -/
theorem SortedPalette.off_end {n w colorBound : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {mem : Mem} {palOff palData : ArrId}
    (hP : SortedPalette H w colorBound mem palOff palData) :
    mem palOff n = n + 2 * H.edgeFinset.card := by
  have hsum : ∀ k (hk : k ≤ n),
      mem palOff k = ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < k), (H.degree v + 1) := by
    intro k hk
    induction k with
    | zero => simp [hP.off_zero]
    | succ k ih =>
      have hklt : k < n := Nat.lt_of_succ_le hk
      let vk : Fin n := ⟨k, hklt⟩
      have hfilt : Finset.univ.filter (fun v : Fin n ↦ v.1 < k + 1) =
          insert vk (Finset.univ.filter (fun v : Fin n ↦ v.1 < k)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, vk,
          Fin.ext_iff]
        omega
      have hnotmem : vk ∉ Finset.univ.filter (fun v : Fin n ↦ v.1 < k) := by simp [vk]
      rw [hP.off_succ vk, ih (Nat.le_of_lt hklt), hfilt, Finset.sum_insert hnotmem, add_comm]
  have hall : Finset.univ.filter (fun v : Fin n ↦ v.1 < n) = Finset.univ := by ext v; simp
  rw [hsum n (le_refl n), hall, Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm]

/-! ### Color-Bit Monotonicity and Binary Search Split -/

/-- If `c₁ < c₂` and `c₁, c₂` share bits `> b`, then bit `b` of `c₁` is `≤` bit `b` of `c₂`. -/
theorem bit_mono_of_prefix_eq {c₁ c₂ b : ℕ}
    (hlt : c₁ < c₂) (hpref : c₁ / 2 ^ (b + 1) = c₂ / 2 ^ (b + 1)) :
    (c₁ / 2 ^ b) % 2 ≤ (c₂ / 2 ^ b) % 2 := by
  have hpow : 0 < 2 ^ b := Nat.two_pow_pos b
  have hdiv : c₁ / 2 ^ b ≤ c₂ / 2 ^ b := Nat.div_le_div_right (le_of_lt hlt)
  have h1 : (c₁ / 2 ^ b) / 2 = c₁ / 2 ^ (b + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have h2 : (c₂ / 2 ^ b) / 2 = c₂ / 2 ^ (b + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  omega

/-- Split index in `[lo, hi]` separating bit-`b = 0` entries (prefix) from bit-`b = 1` entries
(suffix) on a palette array `f`. -/
def paletteBitSplit (f : ℕ → ℕ) (lo hi b : ℕ) : ℕ :=
  lo + ((List.range (hi - lo)).filter (fun j ↦ decide ((f (lo + j) / 2 ^ b) % 2 = 0))).length

/-- Exact characterization of `paletteBitSplit` when `f` is strictly increasing on `[lo, hi)`
and all entries share the same quotient `f i / 2 ^ (b + 1) = pref`. -/
theorem paletteBitSplit_spec {f : ℕ → ℕ} {lo hi b pref : ℕ}
    (hle : lo ≤ hi)
    (hinc : ∀ i j, lo ≤ i → i < j → j < hi → f i < f j)
    (hpref : ∀ i, lo ≤ i → i < hi → f i / 2 ^ (b + 1) = pref) :
    let mid := paletteBitSplit f lo hi b
    lo ≤ mid ∧ mid ≤ hi ∧
    (∀ i, lo ≤ i → i < mid → (f i / 2 ^ b) % 2 = 0 ∧ f i / 2 ^ b = 2 * pref) ∧
    (∀ i, mid ≤ i → i < hi → (f i / 2 ^ b) % 2 = 1 ∧ f i / 2 ^ b = 2 * pref + 1) := by
  intro mid
  have hMono : ∀ i j, lo ≤ i → i < j → j < hi →
      (f i / 2 ^ b) % 2 ≤ (f j / 2 ^ b) % 2 := fun i j hi1 hij hj2 ↦
    bit_mono_of_prefix_eq (hinc i j hi1 hij hj2)
      ((hpref i hi1 (lt_trans hij hj2)).trans
        (hpref j (le_of_lt (lt_of_le_of_lt hi1 hij)) hj2).symm)
  have hLenLe : ((List.range (hi - lo)).filter
      (fun j ↦ decide ((f (lo + j) / 2 ^ b) % 2 = 0))).length ≤ hi - lo := by
    calc _ ≤ (List.range (hi - lo)).length := List.length_filter_le _ _
      _ = hi - lo := List.length_range
  have hMidBnd : lo ≤ mid ∧ mid ≤ hi :=
    ⟨Nat.le_add_right _ _, by dsimp only [mid, paletteBitSplit]; omega⟩
  have hPrefixEq : ∀ k, k ≤ hi - lo →
      (∀ j < k, (f (lo + j) / 2 ^ b) % 2 = 0) →
      (∀ j, k ≤ j → j < hi - lo → (f (lo + j) / 2 ^ b) % 2 = 1) →
      mid = lo + k := by
    intro k hk h0 h1
    dsimp only [mid, paletteBitSplit]
    congr 1
    have hEq : (List.range (hi - lo)).filter (fun j ↦ decide ((f (lo + j) / 2 ^ b) % 2 = 0)) =
        List.range k := by
      have hSplit : List.range (hi - lo) =
          List.range k ++ (List.range (hi - lo - k)).map (k + ·) := by
        have hSub : k + (hi - lo - k) = hi - lo := by omega
        conv_lhs => rw [← hSub, List.range_add]
      rw [hSplit, List.filter_append]
      have hL : (List.range k).filter (fun j ↦ decide ((f (lo + j) / 2 ^ b) % 2 = 0)) =
          List.range k :=
        List.filter_eq_self.mpr fun j hj ↦ by simp [h0 j (List.mem_range.mp hj)]
      have hR : ((List.range (hi - lo - k)).map (k + ·)).filter
          (fun j ↦ decide ((f (lo + j) / 2 ^ b) % 2 = 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        rcases List.mem_map.mp hj with ⟨t, ht, rfl⟩
        have htLt := List.mem_range.mp ht
        have := h1 (k + t) (by omega) (by omega)
        simp [this]
      rw [hL, hR, List.append_nil]
    rw [hEq, List.length_range]
  -- Find the exact transition index `k` by classical existence of first bit-1 index
  have hTrans : ∃ k ≤ hi - lo,
      (∀ j < k, (f (lo + j) / 2 ^ b) % 2 = 0) ∧
      (∀ j, k ≤ j → j < hi - lo → (f (lo + j) / 2 ^ b) % 2 = 1) := by
    by_cases hex : ∃ j < hi - lo, (f (lo + j) / 2 ^ b) % 2 = 1
    · classical
      let k := Nat.find hex
      have hkSpec := Nat.find_spec hex
      have hkMin := fun j (hj : j < k) ↦ Nat.find_min hex hj
      refine ⟨k, le_of_lt hkSpec.1, fun j hj ↦ ?_, fun j hkj hjLt ↦ ?_⟩
      · have hne := hkMin j hj
        have hlt2 : (f (lo + j) / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hnot1 : (f (lo + j) / 2 ^ b) % 2 ≠ 1 := fun h1 ↦ hne ⟨lt_trans hj hkSpec.1, h1⟩
        omega
      · by_cases hEq : j = k
        · subst hEq; exact hkSpec.2
        · have hkLt : k < hi - lo := hkSpec.1
          have hm := hMono (lo + k) (lo + j) (by omega) (by omega) (by omega)
          have hlt2 : (f (lo + j) / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by omega)
          have hk1 : (f (lo + k) / 2 ^ b) % 2 = 1 := hkSpec.2
          omega
    · push Not at hex
      refine ⟨hi - lo, le_refl _, fun j hj ↦ ?_, fun j h1 h2 ↦ by omega⟩
      have hne := hex j hj
      have hlt2 : (f (lo + j) / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by omega)
      omega
  rcases hTrans with ⟨k, hkLe, h0, h1⟩
  have hMidEq : mid = lo + k := hPrefixEq k hkLe h0 h1
  refine ⟨hMidBnd.1, hMidBnd.2, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
  · have hb0 : (f i / 2 ^ b) % 2 = 0 := by
      have := h0 (i - lo) (by omega)
      rwa [show lo + (i - lo) = i by omega] at this
    have hdiv2 : (f i / 2 ^ b) / 2 = pref := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      exact hpref i hi1 (lt_of_lt_of_le hi2 hMidBnd.2)
    exact ⟨hb0, by omega⟩
  · have hb1 : (f i / 2 ^ b) % 2 = 1 := by
      have := h1 (i - lo) (by omega) (by omega)
      rwa [show lo + (i - lo) = i by omega] at this
    have hdiv2 : (f i / 2 ^ b) / 2 = pref := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      exact hpref i (le_trans hMidBnd.1 hi1) hi2
    exact ⟨hb1, by omega⟩

/-- One step of binary search preserves `[l, r] ∋ mid` and halves `r - l`
(`2 * (r' - l') ≤ r - l`). -/
theorem bsearch_bit_step {f : ℕ → ℕ} {lo hi mid b l r : ℕ}
    (hMid : lo ≤ mid ∧ mid ≤ hi)
    (h0 : ∀ i, lo ≤ i → i < mid → (f i / 2 ^ b) % 2 = 0)
    (h1 : ∀ i, mid ≤ i → i < hi → (f i / 2 ^ b) % 2 = 1)
    (hl : lo ≤ l) (hlm : l ≤ mid) (hmr : mid ≤ r) (hr : r ≤ hi) :
    let m := (l + r) / 2
    let l' := if l < r then (if (f m / 2 ^ b) % 2 = 0 then m + 1 else l) else l
    let r' := if l < r then (if (f m / 2 ^ b) % 2 = 0 then r else m) else r
    lo ≤ l' ∧ l' ≤ mid ∧ mid ≤ r' ∧ r' ≤ hi ∧ 2 * (r' - l') ≤ r - l := by
  intro m l' r'
  by_cases hlt : l < r
  · have hmLo : lo ≤ m := by omega
    have hmHi : m < hi := by omega
    by_cases hmBit : (f m / 2 ^ b) % 2 = 0
    · have hmLtMid : m < mid := by
        by_contra hGe
        have := h1 m (by omega) hmHi
        omega
      simp only [l', r', hlt, hmBit, ↓reduceIte]
      omega
    · have hmGeMid : mid ≤ m := by
        by_contra hLt
        have := h0 m hmLo (by omega)
        omega
      simp only [l', r', hlt, hmBit, ↓reduceIte]
      omega
  · simp only [l', r', hlt, ↓reduceIte]
    omega

/-- After `steps` halvings with `r₀ - l₀ < 2 ^ steps`, binary search converges to `l = r = mid`. -/
theorem bsearch_converges {l r mid steps : ℕ}
    (hlm : l ≤ mid) (hmr : mid ≤ r) (hgap : 2 ^ steps * (r - l) < 2 ^ steps) :
    l = mid ∧ r = mid := by
  have hpos : 0 < 2 ^ steps := Nat.two_pow_pos steps
  have h0 : r - l = 0 := by
    by_contra hne
    have hge : 1 ≤ r - l := by omega
    have := Nat.mul_le_mul_left (2 ^ steps) hge
    omega
  omega

/-! ### Luby's Color-Bit Bisection Inequality and Dyadic Rounding -/

/-- Exact Luby (1993) §4 bisection inequality:
`(a₀/a)*(b₀/b)*w₀ + (a₁/a)*(b₁/b)*w₁ ≤ 1 / max(a, b)`. -/
theorem luby_bisect_ineq {a₀ a₁ b₀ b₁ : ℕ} (ha : 0 < a₀ + a₁) (hb : 0 < b₀ + b₁) :
    let a := a₀ + a₁
    let b := b₀ + b₁
    let w₀ : ℝ := if a₀ = 0 ∨ b₀ = 0 then 0 else (1 : ℝ) / max (a₀ : ℝ) b₀
    let w₁ : ℝ := if a₁ = 0 ∨ b₁ = 0 then 0 else (1 : ℝ) / max (a₁ : ℝ) b₁
    ((a₀ : ℝ) / a) * ((b₀ : ℝ) / b) * w₀ + ((a₁ : ℝ) / a) * ((b₁ : ℝ) / b) * w₁ ≤
      (1 : ℝ) / max (a : ℝ) b := by
  intro a b w₀ w₁
  have haPos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbPos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hTerm : ∀ x y : ℕ,
      (x : ℝ) * y * (if x = 0 ∨ y = 0 then 0 else (1 : ℝ) / max (x : ℝ) y) =
        min (x : ℝ) y := fun x y ↦ by
    by_cases hxy : x = 0 ∨ y = 0
    · rcases hxy with rfl | rfl <;> simp
    · push Not at hxy
      have hx : (0 : ℝ) < x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxy.1)
      have hy : (0 : ℝ) < y := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxy.2)
      have hmax : (0 : ℝ) < max (x : ℝ) y := lt_max_of_lt_left hx
      simp only [hxy.1, hxy.2, or_self, ↓reduceIte]
      have hprod : min (x : ℝ) y * max (x : ℝ) y = (x : ℝ) * y := min_mul_max (x : ℝ) y
      field_simp [ne_of_gt hmax]
      linarith
  have h0 := hTerm a₀ b₀
  have h1 := hTerm a₁ b₁
  have hMinAdd : min (a₀ : ℝ) b₀ + min (a₁ : ℝ) b₁ ≤ min (a : ℝ) b := by
    have haEq : (a : ℝ) = a₀ + a₁ := by push_cast [a]; rfl
    have hbEq : (b : ℝ) = b₀ + b₁ := by push_cast [b]; rfl
    rw [haEq, hbEq]
    exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
      (add_le_add (min_le_right _ _) (min_le_right _ _))
  have hMaxPos : (0 : ℝ) < max (a : ℝ) b := lt_max_of_lt_left haPos
  have hMinMax : min (a : ℝ) b / ((a : ℝ) * b) = (1 : ℝ) / max (a : ℝ) b := by
    have hprod : min (a : ℝ) b * max (a : ℝ) b = (a : ℝ) * b := min_mul_max (a : ℝ) b
    field_simp [ne_of_gt haPos, ne_of_gt hbPos, ne_of_gt hMaxPos]
    linarith
  have hLHS : ((a₀ : ℝ) / a) * ((b₀ : ℝ) / b) * w₀ + ((a₁ : ℝ) / a) * ((b₁ : ℝ) / b) * w₁ =
      (min (a₀ : ℝ) b₀ + min (a₁ : ℝ) b₁) / ((a : ℝ) * b) := by
    have haNe : (a : ℝ) ≠ 0 := ne_of_gt haPos
    have hbNe : (b : ℝ) ≠ 0 := ne_of_gt hbPos
    calc ((a₀ : ℝ) / a) * ((b₀ : ℝ) / b) * w₀ + ((a₁ : ℝ) / a) * ((b₁ : ℝ) / b) * w₁
        = ((a₀ : ℝ) * b₀ * w₀ + (a₁ : ℝ) * b₁ * w₁) / ((a : ℝ) * b) := by field_simp [haNe, hbNe]
      _ = (min (a₀ : ℝ) b₀ + min (a₁ : ℝ) b₁) / ((a : ℝ) * b) := by rw [h0, h1]
  rw [hLHS, ← hMinMax]
  exact div_le_div_of_nonneg_right hMinAdd (le_of_lt (mul_pos haPos hbPos))

/-- Dyadic-rounded version of `luby_bisect_ineq`: replacing `a₀/a, b₀/b` with
`α_u / M_t = ⌊M_t * a₀ / a⌋ / M_t` and `α_v / M_t = ⌊M_t * b₀ / b⌋ / M_t` increases the
collision potential by at most `3 / M_t`. -/
theorem luby_rounded_bisect_ineq {a₀ a₁ b₀ b₁ M_t : ℕ}
    (ha : 0 < a₀ + a₁) (hb : 0 < b₀ + b₁) (hM : 0 < M_t) :
    let a := a₀ + a₁
    let b := b₀ + b₁
    let αu := (M_t * a₀) / a
    let αv := (M_t * b₀) / b
    let w₀ : ℝ := if a₀ = 0 ∨ b₀ = 0 then 0 else (1 : ℝ) / max (a₀ : ℝ) b₀
    let w₁ : ℝ := if a₁ = 0 ∨ b₁ = 0 then 0 else (1 : ℝ) / max (a₁ : ℝ) b₁
    ((αu : ℝ) / M_t) * ((αv : ℝ) / M_t) * w₀ +
      (((M_t - αu : ℕ) : ℝ) / M_t) * (((M_t - αv : ℕ) : ℝ) / M_t) * w₁ ≤
      (1 : ℝ) / max (a : ℝ) b + (3 : ℝ) / M_t := by
  intro a b αu αv w₀ w₁
  have hMPos : (0 : ℝ) < M_t := Nat.cast_pos.mpr hM
  have haPos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbPos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hαuLe : αu ≤ M_t := by
    have h1 : M_t * a₀ ≤ M_t * a := Nat.mul_le_mul_left M_t (Nat.le_add_right a₀ a₁)
    have h2 := Nat.div_le_div_right (c := a) h1
    rwa [Nat.mul_div_cancel M_t ha] at h2
  have hαvLe : αv ≤ M_t := by
    have h1 : M_t * b₀ ≤ M_t * b := Nat.mul_le_mul_left M_t (Nat.le_add_right b₀ b₁)
    have h2 := Nat.div_le_div_right (c := b) h1
    rwa [Nat.mul_div_cancel M_t hb] at h2
  have hquLe : (αu : ℝ) / M_t ≤ (a₀ : ℝ) / a := by
    rw [div_le_div_iff₀ hMPos haPos]
    have hNat : αu * a ≤ a₀ * M_t := by
      rw [mul_comm αu a, mul_comm a₀ M_t]
      exact Nat.mul_div_le (M_t * a₀) a
    exact_mod_cast hNat
  have hqvLe : (αv : ℝ) / M_t ≤ (b₀ : ℝ) / b := by
    rw [div_le_div_iff₀ hMPos hbPos]
    have hNat : αv * b ≤ b₀ * M_t := by
      rw [mul_comm αv b, mul_comm b₀ M_t]
      exact Nat.mul_div_le (M_t * b₀) b
    exact_mod_cast hNat
  have hquGe : (a₀ : ℝ) / a - (1 : ℝ) / M_t ≤ (αu : ℝ) / M_t := by
    have hNat : M_t * a₀ < (αu + 1) * a := by
      simpa [mul_comm, αu] using Nat.lt_mul_div_succ (M_t * a₀) ha
    have hR : (M_t : ℝ) * a₀ ≤ ((αu : ℝ) + 1) * a := by exact_mod_cast le_of_lt hNat
    rw [sub_le_iff_le_add]
    have : (a₀ : ℝ) / a ≤ ((αu : ℝ) + 1) / M_t := by
      rw [div_le_div_iff₀ haPos hMPos]; linarith
    linarith [add_div (αu : ℝ) 1 (M_t : ℝ)]
  have hqvGe : (b₀ : ℝ) / b - (1 : ℝ) / M_t ≤ (αv : ℝ) / M_t := by
    have hNat : M_t * b₀ < (αv + 1) * b := by
      simpa [mul_comm, αv] using Nat.lt_mul_div_succ (M_t * b₀) hb
    have hR : (M_t : ℝ) * b₀ ≤ ((αv : ℝ) + 1) * b := by exact_mod_cast le_of_lt hNat
    rw [sub_le_iff_le_add]
    have : (b₀ : ℝ) / b ≤ ((αv : ℝ) + 1) / M_t := by
      rw [div_le_div_iff₀ hbPos hMPos]; linarith
    linarith [add_div (αv : ℝ) 1 (M_t : ℝ)]
  have hCompU : ((M_t - αu : ℕ) : ℝ) / M_t = 1 - (αu : ℝ) / M_t := by
    rw [Nat.cast_sub hαuLe, sub_div, div_self (ne_of_gt hMPos)]
  have hCompV : ((M_t - αv : ℕ) : ℝ) / M_t = 1 - (αv : ℝ) / M_t := by
    rw [Nat.cast_sub hαvLe, sub_div, div_self (ne_of_gt hMPos)]
  have ha1Eq : 1 - (a₀ : ℝ) / a = (a₁ : ℝ) / a := by
    have : (a : ℝ) = a₀ + a₁ := by push_cast [a]; rfl
    field_simp [ne_of_gt haPos]; linarith
  have hb1Eq : 1 - (b₀ : ℝ) / b = (b₁ : ℝ) / b := by
    have : (b : ℝ) = b₀ + b₁ := by push_cast [b]; rfl
    field_simp [ne_of_gt hbPos]; linarith
  have h1uLe : 1 - (αu : ℝ) / M_t ≤ (a₁ : ℝ) / a + 1 / M_t := by linarith
  have h1vLe : 1 - (αv : ℝ) / M_t ≤ (b₁ : ℝ) / b + 1 / M_t := by linarith
  have hw0NN : 0 ≤ w₀ := by
    dsimp only [w₀]; split_ifs
    · exact le_refl 0
    · positivity
  have hw1NN : 0 ≤ w₁ := by
    dsimp only [w₁]; split_ifs
    · exact le_refl 0
    · positivity
  have hw1Le1 : w₁ ≤ 1 := by
    dsimp only [w₁]
    split_ifs with h
    · norm_num
    · push Not at h
      have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast Nat.pos_of_ne_zero h.1
      have hmax : (1 : ℝ) ≤ max (a₁ : ℝ) b₁ := le_max_of_le_left h1
      exact div_le_one_of_le₀ hmax (by linarith)
  have hTerm0 : ((αu : ℝ) / M_t) * ((αv : ℝ) / M_t) * w₀ ≤
      ((a₀ : ℝ) / a) * ((b₀ : ℝ) / b) * w₀ := by
    refine mul_le_mul_of_nonneg_right ?_ hw0NN
    exact mul_le_mul hquLe hqvLe (by positivity) (by positivity)
  have h1MLe1 : (1 : ℝ) / M_t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hM) (by positivity)
  have ha1Le1 : (a₁ : ℝ) / a ≤ 1 := by
    rw [div_le_one haPos]; exact_mod_cast Nat.le_add_left a₁ a₀
  have hb1Le1 : (b₁ : ℝ) / b ≤ 1 := by
    rw [div_le_one hbPos]; exact_mod_cast Nat.le_add_left b₁ b₀
  have hTerm1 : (1 - (αu : ℝ) / M_t) * (1 - (αv : ℝ) / M_t) * w₁ ≤
      ((a₁ : ℝ) / a) * ((b₁ : ℝ) / b) * w₁ + 3 / M_t := by
    have hNonnegU : 0 ≤ 1 - (αu : ℝ) / M_t := by
      rw [← hCompU]; positivity
    have hNonnegV : 0 ≤ 1 - (αv : ℝ) / M_t := by
      rw [← hCompV]; positivity
    have hProd : (1 - (αu : ℝ) / M_t) * (1 - (αv : ℝ) / M_t) ≤
        ((a₁ : ℝ) / a + 1 / M_t) * ((b₁ : ℝ) / b + 1 / M_t) :=
      mul_le_mul h1uLe h1vLe hNonnegV (by positivity)
    have hExp : ((a₁ : ℝ) / a + 1 / M_t) * ((b₁ : ℝ) / b + 1 / M_t) ≤
        ((a₁ : ℝ) / a) * ((b₁ : ℝ) / b) + 3 / M_t := by
      have hA : (a₁ : ℝ) / a * (1 / M_t) ≤ 1 / M_t := by
        simpa using mul_le_mul_of_nonneg_right ha1Le1 (by positivity : (0 : ℝ) ≤ 1 / M_t)
      have hB : (1 / M_t) * ((b₁ : ℝ) / b) ≤ 1 / M_t := by
        simpa using mul_le_mul_of_nonneg_left hb1Le1 (by positivity : (0 : ℝ) ≤ 1 / M_t)
      have hC : ((1 : ℝ) / M_t) * ((1 : ℝ) / M_t) ≤ (1 : ℝ) / M_t := by
        simpa using mul_le_mul_of_nonneg_right h1MLe1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / M_t)
      have hExpand : ((a₁ : ℝ) / a + 1 / M_t) * ((b₁ : ℝ) / b + 1 / M_t) =
          ((a₁ : ℝ) / a) * ((b₁ : ℝ) / b) + (a₁ : ℝ) / a * (1 / M_t) +
          (1 / M_t) * ((b₁ : ℝ) / b) + ((1 : ℝ) / M_t) * ((1 : ℝ) / M_t) := by ring
      have h3Eq : (3 : ℝ) / M_t = (1 : ℝ) / M_t + (1 : ℝ) / M_t + (1 : ℝ) / M_t := by ring
      linarith
    have hMul := mul_le_mul_of_nonneg_right (le_trans hProd hExp) hw1NN
    have h3 : (3 : ℝ) / M_t * w₁ ≤ 3 / M_t := by
      simpa using mul_le_mul_of_nonneg_left hw1Le1 (by positivity : (0 : ℝ) ≤ 3 / M_t)
    linarith
  have hBase := luby_bisect_ineq ha hb
  rw [hCompU, hCompV]
  linarith

/-- Non-empty half-selection invariants for `α = (M_t * a₀) / (a₀ + a₁)`. -/
theorem luby_alpha_bounds {a₀ a₁ M_t : ℕ} (ha : 0 < a₀ + a₁) :
    let α := (M_t * a₀) / (a₀ + a₁)
    α ≤ M_t ∧
    (a₀ = 0 → α = 0) ∧
    (a₁ = 0 → α = M_t) ∧
    (0 < α → 0 < a₀) ∧
    (α < M_t → 0 < a₁) := by
  intro α
  have hLe : α ≤ M_t := by
    have h1 := Nat.div_le_div_right (c := a₀ + a₁)
      (Nat.mul_le_mul_left M_t (Nat.le_add_right a₀ a₁))
    rwa [Nat.mul_div_cancel M_t ha] at h1
  refine ⟨hLe, fun h0 ↦ by simp [α, h0],
    fun h1 ↦ by
      have ha0 : 0 < a₀ := by omega
      simp [α, h1, Nat.mul_div_cancel M_t ha0],
    fun hpos ↦ by
      by_contra h0
      have ha0 : a₀ = 0 := by omega
      simp [α, ha0] at hpos,
    fun hlt ↦ by
      by_contra h0
      have ha1 : a₁ = 0 := by omega
      have ha0 : 0 < a₀ := by omega
      have hEq : α = M_t := by simp [α, ha1, Nat.mul_div_cancel M_t ha0]
      omega⟩

/-! ### Uniform Bit-Splitting Martingale for `bitPair_linear` -/

/-- Left-half numerator `min α H` when splitting `α ∈ [0, 2H]` on a uniform bit `z = 0`. -/
@[expose] def splitAlpha0 (α H : ℕ) : ℕ := min α H

/-- Right-half numerator `α - min α H` when splitting `α ∈ [0, 2H]` on a uniform bit `z = 1`. -/
@[expose] def splitAlpha1 (α H : ℕ) : ℕ := α - min α H

/-- `splitAlpha0 α H` equals `min α H`. -/
theorem splitAlpha0_eq_min (α H : ℕ) : splitAlpha0 α H = min α H := rfl

/-- `splitAlpha1 α H` equals `α - splitAlpha0 α H`. -/
theorem splitAlpha1_eq_sub (α H : ℕ) : splitAlpha1 α H = α - splitAlpha0 α H := rfl

/-- Both halves of `α ∈ [0, 2H]` lie in `[0, H]` and sum back to `α`. -/
theorem splitAlpha_spec {α H : ℕ} (h : α ≤ 2 * H) :
    splitAlpha0 α H ≤ H ∧ splitAlpha1 α H ≤ H ∧
    splitAlpha0 α H + splitAlpha1 α H = α ∧
    (H - splitAlpha0 α H) + (H - splitAlpha1 α H) = 2 * H - α := by
  simp only [splitAlpha0, splitAlpha1]; omega

/-- Splitting preserves `α = 0` and `α = 2H` endpoints (so forced choices stay forced). -/
theorem splitAlpha_endpoints {α H : ℕ} :
    (α = 0 → splitAlpha0 α H = 0 ∧ splitAlpha1 α H = 0) ∧
    (α = 2 * H → splitAlpha0 α H = H ∧ splitAlpha1 α H = H) := by
  simp only [splitAlpha0, splitAlpha1]; constructor <;> intro h <;> omega

/-- Exact bilinear edge potential at denominator `D` (`D > 0`):
`(αu * αv * W₀ + (D - αu) * (D - αv) * W₁) / D^2`. -/
noncomputable def edgeBiPot (D αu αv : ℕ) (W₀ W₁ : ℝ) : ℝ :=
  ((αu : ℝ) * αv * W₀ + ((D - αu : ℕ) : ℝ) * ((D - αv : ℕ) : ℝ) * W₁) / ((D : ℝ) ^ 2)

/-- Expanded ratio form of `edgeBiPot D αu αv W₀ W₁`. -/
theorem edgeBiPot_eq_ratio {D : ℕ} (hD : 0 < D) (αu αv : ℕ) (W₀ W₁ : ℝ) :
    edgeBiPot D αu αv W₀ W₁ =
      ((αu : ℝ) / (D : ℝ)) * ((αv : ℝ) / (D : ℝ)) * W₀ +
      (((D - αu : ℕ) : ℝ) / (D : ℝ)) * (((D - αv : ℕ) : ℝ) / (D : ℝ)) * W₁ := by
  have hDNe : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  simp only [edgeBiPot]
  field_simp [hDNe]

/-- `edgeBiPot` vanishes when both branch weights are zero. -/
theorem edgeBiPot_zero_weights (D αu αv : ℕ) : edgeBiPot D αu αv 0 0 = 0 := by
  simp [edgeBiPot]

/-- `edgeBiPot` is nonnegative whenever both branch weights are nonnegative. -/
theorem edgeBiPot_nonneg {D αu αv : ℕ} {W₀ W₁ : ℝ} (h₀ : 0 ≤ W₀) (h₁ : 0 ≤ W₁) :
    0 ≤ edgeBiPot D αu αv W₀ W₁ := by
  unfold edgeBiPot; positivity

/-- At `D = 1` with `αu = αv = 1`, `edgeBiPot 1 1 1 W₀ W₁ = W₀`. -/
theorem edgeBiPot_one_one (W₀ W₁ : ℝ) : edgeBiPot 1 1 1 W₀ W₁ = W₀ := by
  simp [edgeBiPot]

/-- At `D = 1` with `αu = αv = 0`, `edgeBiPot 1 0 0 W₀ W₁ = W₁`. -/
theorem edgeBiPot_one_zero (W₀ W₁ : ℝ) : edgeBiPot 1 0 0 W₀ W₁ = W₁ := by
  simp [edgeBiPot]

/-- Exact martingale identity for `edgeBiPot` under one uniform bit-split `2*H → H`. -/
theorem edgeBiPot_avg_eq {H αu αv : ℕ} (hH : 0 < H) (hu : αu ≤ 2 * H) (hv : αv ≤ 2 * H)
    (W₀ W₁ : ℝ) :
    (edgeBiPot H (splitAlpha0 αu H) (splitAlpha0 αv H) W₀ W₁ +
     edgeBiPot H (splitAlpha0 αu H) (splitAlpha1 αv H) W₀ W₁ +
     edgeBiPot H (splitAlpha1 αu H) (splitAlpha0 αv H) W₀ W₁ +
     edgeBiPot H (splitAlpha1 αu H) (splitAlpha1 αv H) W₀ W₁) / 4 =
      edgeBiPot (2 * H) αu αv W₀ W₁ := by
  have huS := splitAlpha_spec hu
  have hvS := splitAlpha_spec hv
  have hHNe : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hH)
  have huA : (splitAlpha0 αu H : ℝ) + (splitAlpha1 αu H : ℝ) = (αu : ℝ) := by
    exact_mod_cast huS.2.2.1
  have hvA : (splitAlpha0 αv H : ℝ) + (splitAlpha1 αv H : ℝ) = (αv : ℝ) := by
    exact_mod_cast hvS.2.2.1
  have huC : ((H - splitAlpha0 αu H : ℕ) : ℝ) + ((H - splitAlpha1 αu H : ℕ) : ℝ) =
      ((2 * H - αu : ℕ) : ℝ) := by exact_mod_cast huS.2.2.2
  have hvC : ((H - splitAlpha0 αv H : ℕ) : ℝ) + ((H - splitAlpha1 αv H : ℕ) : ℝ) =
      ((2 * H - αv : ℕ) : ℝ) := by exact_mod_cast hvS.2.2.2
  simp only [edgeBiPot]
  have h2H : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
  rw [h2H]
  field_simp [hHNe]
  rw [← huA, ← hvA, ← huC, ← hvC]
  ring

/-- Ceiling-rounded integer edge cost `⌈(a * b * W₀ + (H - a) * (H - b) * W₁) / H^2⌉`
bridges `edgeBiPot` with additive error `≤ 1` and fits in `W₀ + W₁ + 1`. -/
theorem ceilDiv_edgeBiPot_bounds {H a b W₀ W₁ : ℕ} (hH : 0 < H) (ha : a ≤ H) (hb : b ≤ H) :
    let num := a * b * W₀ + (H - a) * (H - b) * W₁
    let c := (num + H * H - 1) / (H * H)
    c ≤ W₀ + W₁ + 1 ∧
    edgeBiPot H a b (W₀ : ℝ) (W₁ : ℝ) ≤ (c : ℝ) ∧
    (c : ℝ) ≤ edgeBiPot H a b (W₀ : ℝ) (W₁ : ℝ) + 1 := by
  intro num c
  have hH2Pos : 0 < H * H := Nat.mul_pos hH hH
  have hH2R : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
  have hNumLe : num ≤ H * H * (W₀ + W₁) := by
    have h1 : a * b ≤ H * H := Nat.mul_le_mul ha hb
    have h2 : (H - a) * (H - b) ≤ H * H := Nat.mul_le_mul (Nat.sub_le H a) (Nat.sub_le H b)
    have h1' := Nat.mul_le_mul_right W₀ h1
    have h2' := Nat.mul_le_mul_right W₁ h2
    have hDist : H * H * (W₀ + W₁) = H * H * W₀ + H * H * W₁ := Nat.mul_add _ _ _
    omega
  have hcLe : c ≤ W₀ + W₁ + 1 := by
    have h1 : num + H * H - 1 ≤ H * H * (W₀ + W₁ + 1) := by
      have hDist : H * H * (W₀ + W₁ + 1) = H * H * (W₀ + W₁) + H * H := by
        rw [Nat.mul_add, mul_one]
      omega
    have h2 := Nat.div_le_div_right (c := H * H) h1
    rwa [Nat.mul_div_cancel_left (W₀ + W₁ + 1) hH2Pos] at h2
  have hMulGe : num ≤ c * (H * H) := by
    have hdiv : (H * H) * c + (num + H * H - 1) % (H * H) = num + H * H - 1 :=
      Nat.div_add_mod (num + H * H - 1) (H * H)
    have hmod := Nat.mod_lt (num + H * H - 1) hH2Pos
    have hEq : (H * H) * c = c * (H * H) := mul_comm _ _
    omega
  have hMulLe : c * (H * H) ≤ num + H * H := by
    have h1 : (H * H) * c ≤ num + H * H - 1 := Nat.mul_div_le (num + H * H - 1) (H * H)
    have hEq : (H * H) * c = c * (H * H) := mul_comm _ _
    omega
  have hNumR : (num : ℝ) =
      (a : ℝ) * b * W₀ + ((H - a : ℕ) : ℝ) * ((H - b : ℕ) : ℝ) * W₁ := by
    push_cast [num]; rfl
  have hH2Eq : ((H * H : ℕ) : ℝ) = (H : ℝ) ^ 2 := by push_cast; ring
  refine ⟨hcLe, ?_, ?_⟩
  · simp only [edgeBiPot, ← hNumR]
    rw [div_le_iff₀ hH2R, ← hH2Eq]
    exact_mod_cast hMulGe
  · simp only [edgeBiPot, ← hNumR]
    have hR : (c : ℝ) * ((H : ℝ) ^ 2) ≤ (num : ℝ) + (H : ℝ) ^ 2 := by
      rw [← hH2Eq]; exact_mod_cast hMulLe
    have hDiv := div_le_div_of_nonneg_right hR (le_of_lt hH2R)
    have hNe : (H : ℝ) ^ 2 ≠ 0 := ne_of_gt hH2R
    rw [mul_div_cancel_right₀ _ hNe, add_div, div_self hNe] at hDiv
    exact hDiv

/-- Converting a `bitPair_linear` maximization guarantee on complemented costs
`Wmax - cost(z_u, z_v)` into a minimization guarantee `∑ cost(z) ≤ ∑ E[cost]`. -/
theorem bitPair_min_of_goodPoint {n m : ℕ}
    (u v : Fin m → Fin n) (c00 c01 c10 c11 Wmax : Fin m → ℕ)
    (hBnd : ∀ e, c00 e ≤ Wmax e ∧ c01 e ≤ Wmax e ∧ c10 e ≤ Wmax e ∧ c11 e ≤ Wmax e)
    (hNe : ∀ e, u e ≠ v e)
    {z : Fin n → Bool}
    (hGood : IsGoodPoint
      (fun y ↦ (bitPairEval (List.ofFn fun e : Fin m ↦
        ⟨u e, v e, Wmax e - c00 e, Wmax e - c01 e, Wmax e - c10 e, Wmax e - c11 e⟩) y : ℝ)) z) :
    (∑ e : Fin m,
        (match z (u e), z (v e) with
         | false, false => c00 e | false, true => c01 e
         | true, false => c10 e | true, true => c11 e : ℝ)) ≤
      ∑ e : Fin m, ((c00 e : ℝ) + c01 e + c10 e + c11 e) / 4 := by
  let cs : List (BitPairConstraint n) := List.ofFn fun e : Fin m ↦
    ⟨u e, v e, Wmax e - c00 e, Wmax e - c01 e, Wmax e - c10 e, Wmax e - c11 e⟩
  have hListSumOfFn : ∀ {k : ℕ} (f : Fin k → ℕ), (List.ofFn f).sum = ∑ i : Fin k, f i := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]
  have hExp : uniformExpectation (fun y ↦ (bitPairEval cs y : ℝ)) =
      ∑ e : Fin m,
        (((Wmax e - c00 e : ℕ) : ℝ) + ((Wmax e - c01 e : ℕ) : ℝ) +
         ((Wmax e - c10 e : ℕ) : ℝ) + ((Wmax e - c11 e : ℕ) : ℝ)) / 4 := by
    have h1 := uniformExpectation_bitPairEval cs
    have h2 := uniformExpectation_xorEval (cs.map BitPairConstraint.toXor)
    have hTw : xorTwiceExp (cs.map BitPairConstraint.toXor) =
        ∑ e : Fin m, ((Wmax e - c00 e) + (Wmax e - c11 e) +
          ((Wmax e - c01 e) + (Wmax e - c10 e))) := by
      have hFold : ∀ (l : List (XorConstraint n)),
          xorTwiceExp l = (l.map XorConstraint.twiceExp).sum := fun l ↦ by
        induction l with
        | nil => simp [xorTwiceExp_nil]
        | cons c rest ih => rw [xorTwiceExp_cons, List.map_cons, List.sum_cons, ih]
      rw [hFold]
      simp only [cs, List.map_ofFn]
      rw [hListSumOfFn]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Function.comp_apply, XorConstraint.twiceExp_eq,
        BitPairConstraint.toXor_u, BitPairConstraint.toXor_v,
        BitPairConstraint.toXor_wEq, BitPairConstraint.toXor_wNe, hNe e, ite_false]
    have h4 : 4 * uniformExpectation (fun y ↦ (bitPairEval cs y : ℝ)) =
        (xorTwiceExp (cs.map BitPairConstraint.toXor) : ℝ) := by linarith
    have hTwR : (xorTwiceExp (cs.map BitPairConstraint.toXor) : ℝ) =
        ∑ e : Fin m, (((Wmax e - c00 e : ℕ) : ℝ) + ((Wmax e - c01 e : ℕ) : ℝ) +
          ((Wmax e - c10 e : ℕ) : ℝ) + ((Wmax e - c11 e : ℕ) : ℝ)) := by
      rw [hTw, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by push_cast; ring
    rw [hTwR] at h4
    have hSumDiv : ∑ e : Fin m,
        (((Wmax e - c00 e : ℕ) : ℝ) + ((Wmax e - c01 e : ℕ) : ℝ) +
         ((Wmax e - c10 e : ℕ) : ℝ) + ((Wmax e - c11 e : ℕ) : ℝ)) / 4 =
        (∑ e : Fin m, (((Wmax e - c00 e : ℕ) : ℝ) + ((Wmax e - c01 e : ℕ) : ℝ) +
         ((Wmax e - c10 e : ℕ) : ℝ) + ((Wmax e - c11 e : ℕ) : ℝ))) / 4 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hSumDiv]
    linarith
  have hVal : (bitPairEval cs z : ℝ) =
      ∑ e : Fin m,
        (match z (u e), z (v e) with
         | false, false => ((Wmax e - c00 e : ℕ) : ℝ)
         | false, true => ((Wmax e - c01 e : ℕ) : ℝ)
         | true, false => ((Wmax e - c10 e : ℕ) : ℝ)
         | true, true => ((Wmax e - c11 e : ℕ) : ℝ)) := by
    have hNat : bitPairEval cs z =
        ∑ e : Fin m,
          match z (u e), z (v e) with
          | false, false => Wmax e - c00 e | false, true => Wmax e - c01 e
          | true, false => Wmax e - c10 e | true, true => Wmax e - c11 e := by
      have hFold : ∀ (l : List (BitPairConstraint n)),
          bitPairEval l z = (l.map fun c ↦ c.eval z).sum := fun l ↦ by
        induction l with
        | nil => simp [bitPairEval_nil]
        | cons c rest ih => rw [bitPairEval_cons, List.map_cons, List.sum_cons, ih]
      rw [hFold]
      simp only [cs, List.map_ofFn]
      rw [hListSumOfFn]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Function.comp_apply]
      rw [BitPairConstraint.eval_cases]
      cases z (u e) <;> cases z (v e) <;> rfl
    rw [hNat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases z (u e) <;> cases z (v e) <;> rfl
  have hSubL : ∑ e : Fin m,
      (match z (u e), z (v e) with
       | false, false => ((Wmax e - c00 e : ℕ) : ℝ)
       | false, true => ((Wmax e - c01 e : ℕ) : ℝ)
       | true, false => ((Wmax e - c10 e : ℕ) : ℝ)
       | true, true => ((Wmax e - c11 e : ℕ) : ℝ)) =
      (∑ e : Fin m, (Wmax e : ℝ)) -
      ∑ e : Fin m,
        (match z (u e), z (v e) with
         | false, false => (c00 e : ℝ) | false, true => (c01 e : ℝ)
         | true, false => (c10 e : ℝ) | true, true => (c11 e : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases hBnd e with ⟨h00, h01, h10, h11⟩
    cases z (u e) <;> cases z (v e) <;> simp [Nat.cast_sub, h00, h01, h10, h11]
  have hSubR : ∑ e : Fin m,
      (((Wmax e - c00 e : ℕ) : ℝ) + ((Wmax e - c01 e : ℕ) : ℝ) +
       ((Wmax e - c10 e : ℕ) : ℝ) + ((Wmax e - c11 e : ℕ) : ℝ)) / 4 =
      (∑ e : Fin m, (Wmax e : ℝ)) -
      ∑ e : Fin m, ((c00 e : ℝ) + c01 e + c10 e + c11 e) / 4 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases hBnd e with ⟨h00, h01, h10, h11⟩
    rw [Nat.cast_sub h00, Nat.cast_sub h01, Nat.cast_sub h10, Nat.cast_sub h11]
    ring
  have hG : uniformExpectation (fun y ↦ (bitPairEval cs y : ℝ)) ≤ (bitPairEval cs z : ℝ) :=
    hGood.le
  rw [hExp, hVal, hSubL, hSubR] at hG
  linarith

/-! ### Initial Potential, Conflict Resolution, and Round Termination -/

/-- Sum of `1 / max (deg u + 1) (deg v + 1)` over all ordered adjacent pairs `(u, v)` (`u < v`)
is at most `n / 2`. -/
theorem luby_initial_potential {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v),
      (1 : ℝ) / max ((H.degree u + 1 : ℕ) : ℝ) ((H.degree v + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
  let f : Fin n → Fin n → ℝ := fun u v ↦
    if H.Adj u v then (1 : ℝ) / max ((H.degree u + 1 : ℕ) : ℝ) ((H.degree v + 1 : ℕ) : ℝ) else 0
  have hfSym : ∀ u v, f u v = f v u := fun u v ↦ by
    dsimp only [f]
    by_cases h : H.Adj u v
    · simp only [h, h.symm, ↓reduceIte, max_comm]
    · have h' : ¬ H.Adj v u := fun hvu ↦ h hvu.symm
      simp only [h, h', ↓reduceIte]
  have hDouble : 2 * (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v),
      (1 : ℝ) / max ((H.degree u + 1 : ℕ) : ℝ) ((H.degree v + 1 : ℕ) : ℝ)) =
      ∑ u : Fin n, ∑ v ∈ H.neighborFinset u,
        (1 : ℝ) / max ((H.degree u + 1 : ℕ) : ℝ) ((H.degree v + 1 : ℕ) : ℝ) := by
    have h1 : ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v),
        (1 : ℝ) / max ((H.degree u + 1 : ℕ) : ℝ) ((H.degree v + 1 : ℕ) : ℝ) =
        ∑ u : Fin n, ∑ v : Fin n, if u.1 < v.1 then f u v else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [f]
      by_cases hlt : u.1 < v.1 <;> by_cases ha : H.Adj u v <;> simp [hlt, ha]
    have h2 : ∑ u : Fin n, ∑ v : Fin n, (if v.1 < u.1 then f u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, (if u.1 < v.1 then f u v else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hfSym]
    have h3 : ∑ u : Fin n, ∑ v ∈ H.neighborFinset u,
        (1 : ℝ) / max ((H.degree u + 1 : ℕ) : ℝ) ((H.degree v + 1 : ℕ) : ℝ) =
        ∑ u : Fin n, ∑ v : Fin n, f u v := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter]
      have hEq : Finset.univ.filter (H.Adj u) = H.neighborFinset u := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [← hEq, Finset.sum_filter]
    rw [h1, h3, two_mul]
    conv_lhs => arg 2; rw [← h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hlt : u.1 < v.1
    · have hngt : ¬ v.1 < u.1 := by omega
      simp [hlt, hngt]
    · by_cases hgt : v.1 < u.1
      · simp [hlt, hgt]
      · have hEq : u = v := Fin.ext (by omega)
        subst hEq; simp [f]
  have hRow : ∀ u : Fin n,
      ∑ v ∈ H.neighborFinset u,
        (1 : ℝ) / max ((H.degree u + 1 : ℕ) : ℝ) ((H.degree v + 1 : ℕ) : ℝ) ≤ 1 := fun u ↦ by
    have hduPos : (0 : ℝ) < ((H.degree u + 1 : ℕ) : ℝ) := by positivity
    calc ∑ v ∈ H.neighborFinset u,
          (1 : ℝ) / max ((H.degree u + 1 : ℕ) : ℝ) ((H.degree v + 1 : ℕ) : ℝ)
        ≤ ∑ _v ∈ H.neighborFinset u, (1 : ℝ) / ((H.degree u + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun v _ ↦
            one_div_le_one_div_of_le hduPos (le_max_left _ _)
      _ = (H.degree u : ℝ) / ((H.degree u + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := by
          rw [div_le_one hduPos]
          push_cast; linarith
  have hSumLe : ∑ u : Fin n, ∑ v ∈ H.neighborFinset u,
      (1 : ℝ) / max ((H.degree u + 1 : ℕ) : ℝ) ((H.degree v + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    calc _ ≤ ∑ _u : Fin n, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hRow u
      _ = (n : ℝ) := by simp
  linarith

/-- Deterministic conflict resolution: dropping every vertex that has a higher-ID neighbor of
the same tentative color produces a proper partial coloring on the kept vertices, while dropping
at most one vertex per monochromatic ordered edge `{u, v}` (`u < v`). -/
theorem luby_conflict_resolution_progress {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (c : Fin n → ℕ) :
    let drop : Fin n → Bool := fun u ↦
      decide (∃ v : Fin n, u.1 < v.1 ∧ H.Adj u v ∧ c u = c v)
    let badEdges := ∑ u : Fin n,
      (Finset.univ.filter fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v ∧ c u = c v).card
    (∀ u v : Fin n, H.Adj u v → drop u = false → drop v = false → c u ≠ c v) ∧
    (Finset.univ.filter fun u : Fin n ↦ drop u = true).card ≤ badEdges := by
  intro drop badEdges
  refine ⟨fun u v hadj hu hv hEq ↦ ?_, ?_⟩
  · have hne : u ≠ v := H.ne_of_adj hadj
    by_cases hlt : u.1 < v.1
    · have : drop u = true := by
        simp only [drop, decide_eq_true_eq]
        exact ⟨v, hlt, hadj, hEq⟩
      rw [this] at hu; exact Bool.noConfusion hu
    · have hgt : v.1 < u.1 := by
        have : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
        omega
      have : drop v = true := by
        simp only [drop, decide_eq_true_eq]
        exact ⟨u, hgt, hadj.symm, hEq.symm⟩
      rw [this] at hv; exact Bool.noConfusion hv
  · calc (Finset.univ.filter fun u : Fin n ↦ drop u = true).card
        = ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ drop u = true), 1 := by simp
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ drop u = true),
            (Finset.univ.filter fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v ∧ c u = c v).card := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hdu := (Finset.mem_filter.mp hu).2
          simp only [drop, decide_eq_true_eq] at hdu
          rcases hdu with ⟨v, hlt, hadj, hEq⟩
          exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj, hEq⟩⟩
      _ ≤ badEdges :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _

/-- Geometric decay with factor `5 / 8`: `2 * Nat.clog 2 (n + 1) + 2` rounds drive any sequence
`a_{r+1} * 8 ≤ 5 * a_r` starting at `a_0 ≤ n` to `0`. -/
theorem five_eighths_rounds_zero {n : ℕ} {a : ℕ → ℕ}
    (h0 : a 0 ≤ n) (hstep : ∀ r, 8 * a (r + 1) ≤ 5 * a r) :
    a (2 * Nat.clog 2 (n + 1) + 2) = 0 := by
  have hPow : ∀ r, 8 ^ r * a r ≤ 5 ^ r * a 0 := fun r ↦ by
    induction r with
    | zero => simp
    | succ k ih =>
      calc 8 ^ (k + 1) * a (k + 1) = 8 ^ k * (8 * a (k + 1)) := by ring
        _ ≤ 8 ^ k * (5 * a k) := Nat.mul_le_mul_left _ (hstep k)
        _ = 5 * (8 ^ k * a k) := by ring
        _ ≤ 5 * (5 ^ k * a 0) := Nat.mul_le_mul_left 5 ih
        _ = 5 ^ (k + 1) * a 0 := by ring
  set k := Nat.clog 2 (n + 1)
  have h25 : ∀ j, 2 ^ j * 25 ^ j ≤ 64 ^ j := fun j ↦ by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) j
  have hPow64 : 8 ^ (2 * k + 2) = 64 * 64 ^ k := by
    calc 8 ^ (2 * k + 2) = 8 ^ 2 * (8 ^ 2) ^ k := by rw [pow_add, pow_mul, mul_comm]
      _ = 64 * 64 ^ k := by norm_num
  have hPow25 : 5 ^ (2 * k + 2) = 25 * 25 ^ k := by
    calc 5 ^ (2 * k + 2) = 5 ^ 2 * (5 ^ 2) ^ k := by rw [pow_add, pow_mul, mul_comm]
      _ = 25 * 25 ^ k := by norm_num
  have hNLe : n + 1 ≤ 2 ^ k := Nat.le_pow_clog (by omega) (n + 1)
  have hStrict : 5 ^ (2 * k + 2) * a 0 < 8 ^ (2 * k + 2) := by
    rw [hPow25, hPow64]
    have h1 : 25 * 25 ^ k * a 0 ≤ 25 * 25 ^ k * n := Nat.mul_le_mul_left _ h0
    have h1' : 25 * 25 ^ k * n ≤ 25 * 25 ^ k * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 25 * 25 ^ k * (n + 1) ≤ 25 * (2 ^ k * 25 ^ k) := by
      calc 25 * 25 ^ k * (n + 1) ≤ 25 * 25 ^ k * 2 ^ k := Nat.mul_le_mul_left _ hNLe
        _ = 25 * (2 ^ k * 25 ^ k) := by ring
    have h3 : 25 * (2 ^ k * 25 ^ k) ≤ 25 * 64 ^ k := Nat.mul_le_mul_left 25 (h25 k)
    have h4 : 0 < 64 ^ k := Nat.pos_of_ne_zero (by positivity)
    omega
  have hFinal := hPow (2 * k + 2)
  by_contra hne
  have hge : 1 ≤ a (2 * k + 2) := by omega
  have := Nat.mul_le_mul_left (8 ^ (2 * k + 2)) hge
  omega

end Papers.arxiv_2608_08296
