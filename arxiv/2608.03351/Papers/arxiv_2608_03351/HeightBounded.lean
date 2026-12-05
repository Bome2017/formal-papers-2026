module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_03351.Collage
public import Papers.arxiv_2608_03351.IncreasingTrees
public import Papers.arxiv_2608_03351.LZLikeEncoding
public import Papers.arxiv_2608_03351.Sensitivity

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size Bounds for Height-Bounded LZ-Like Encodings

This module completes Section 4.3 of Shibata and Fujie (`arXiv:2608.03351`), combining the
increasing-tree cost bounds from `IncreasingTrees`, the LZ-like encoding framework from
`LZLikeEncoding`, and the block structure of `S = R_1 ⋯ R_{m-1}` from `Sensitivity` to prove
the block LCS bound (Lemma `lem:block_lcs_bound`), the total cost bound `C_E ≤ 4 m f`
(Lemma `lem:cost_4mf`), the height-vs-phrases trade-off (Theorem `thm:lz_height_phrase_bound`),
and the final asymptotic trade-off theorem for `\hat{z}_{h(n)}(S)`. It concludes with concrete
non-degenerate joint non-vacuity witnesses for the main structures (`IncreasingTree`,
`CollageSystem`, `LZLikeEncoding`).

## Main definitions

* `Papers.arxiv_2608_03351.occCount`, `Papers.arxiv_2608_03351.occPos`: occurrence count
  `n_x` and positions `o_{x, j}` of `a_x` in `S = strS α`.
* `Papers.arxiv_2608_03351.charTree`: character-wise increasing tree `T_x` of `a_x` in `S`.

## Main results

* `Papers.arxiv_2608_03351.block_lcs_bound` (Lemma `lem:block_lcs_bound`).
* `Papers.arxiv_2608_03351.cost_4mf` (Lemma `lem:cost_4mf`).
* `Papers.arxiv_2608_03351.lz_height_phrase_bound` (Theorem `thm:lz_height_phrase_bound`).
* `Papers.arxiv_2608_03351.height_bounded_lz_bounds` (final Theorem of Section 4.3).
-/

public section

namespace Papers.arxiv_2608_03351

/-! ## Lemma `lem:block_lcs_bound` -/

section BlockLCSBound

/-- **Lemma `lem:block_lcs_bound`** (`main.tex` lines 1036--1063):
For `1 ≤ s < t < 2 ^ α`, every common substring `W` of `R_s` and `R_t` satisfies
`|W| * (t - s) ≤ 4 * 2 ^ α`. -/
theorem block_lcs_bound {α s t : ℕ} (hs : 1 ≤ s) (hst : s < t) (ht : t < 2 ^ α)
    {W : List (SensAlpha (2 ^ α))} (hWs : W <:+: blockR α s) (hWt : W <:+: blockR α t) :
    W.length * (t - s) ≤ 4 * 2 ^ α := by
  have hm4 : 4 ≤ 2 ^ α := by
    have hα2 : 2 ≤ α := by
      by_contra hlt
      have hα1 : α ≤ 1 := by omega
      have : 2 ^ α ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hα1
      omega
    calc 4 = 2 ^ 2 := by ring
      _ ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα2
  have hW_le : W.length ≤ 2 ^ α + 1 := by
    have := hWs.length_le; rwa [length_blockR] at this
  by_cases hdiff : t - s ≤ 2
  · calc
      W.length * (t - s) ≤ (2 ^ α + 1) * 2 := Nat.mul_le_mul hW_le hdiff
      _ ≤ 4 * 2 ^ α := by omega
  · have hts3 : 3 ≤ t - s := by omega
    have hlog_ge1 : 1 ≤ Nat.log 2 (t - s) := Nat.le_log_of_pow_le (by omega) (by omega)
    set q := Nat.log 2 (t - s) - 1
    have hq_succ : q + 1 = Nat.log 2 (t - s) := by omega
    have h2q1_le : 2 ^ (q + 1) ≤ t - s := by
      rw [hq_succ]; exact Nat.pow_log_le_self 2 (by omega)
    have hts_lt : t - s < 2 ^ (q + 2) := by
      rw [show q + 2 = Nat.log 2 (t - s) + 1 by omega]
      exact Nat.lt_pow_succ_log_self (by omega) (t - s)
    have hq_lt_α : q < α := by
      have : 2 ^ (q + 1) < 2 ^ α := by omega
      have h1 : q + 1 < α := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp this
      omega
    set d := 2 ^ (α - q)
    have hd_pos : 0 < d := Nat.two_pow_pos _
    have h2q_pos : 0 < 2 ^ q := Nat.two_pow_pos q
    have hmd : 2 ^ q * d = 2 ^ α := by
      change 2 ^ q * 2 ^ (α - q) = 2 ^ α
      rw [← Nat.pow_add, Nat.add_sub_cancel' hq_lt_α.le]
    -- Show `W.length < d`; then `W.length * (t - s) ≤ d * 2 ^ (q + 2) = 4 * 2 ^ α`.
    suffices hW_lt_d : W.length < d by
      have h1 : d * (t - s) ≤ d * 2 ^ (q + 2) := Nat.mul_le_mul_left d hts_lt.le
      have h2 : d * 2 ^ (q + 2) = 4 * 2 ^ α := by
        calc d * 2 ^ (q + 2) = d * (2 ^ q * 4) := by rw [Nat.pow_add]
          _ = 4 * (2 ^ q * d) := by ring
          _ = 4 * 2 ^ α := by rw [hmd]
      have h3 : W.length * (t - s) ≤ d * (t - s) := Nat.mul_le_mul_right _ hW_lt_d.le
      omega
    by_contra hge_d
    have hd_le_W : d ≤ W.length := by omega
    -- Extract starting positions `p₁`, `p₂` of `W` in `blockR α s` and `blockR α t`.
    rcases hWs with ⟨u₁, v₁, huv₁⟩
    rcases hWt with ⟨u₂, v₂, huv₂⟩
    set p₁ := u₁.length
    set p₂ := u₂.length
    have hlen₁ : p₁ + W.length ≤ 2 ^ α + 1 := by
      have := congrArg List.length huv₁
      simp only [List.length_append, length_blockR] at this
      omega
    have hlen₂ : p₂ + W.length ≤ 2 ^ α + 1 := by
      have := congrArg List.length huv₂
      simp only [List.length_append, length_blockR] at this
      omega
    have hW_get₁ : ∀ i (hi : i < W.length),
        W[i]'hi = (blockR α s)[p₁ + i]'(by rw [length_blockR]; omega) := by
      intro i hi
      have h1 := List.getElem_of_eq huv₁ (i := p₁ + i)
        (by rw [List.length_append, List.length_append]; omega)
      rw [List.getElem_append_left (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)] at h1
      simpa only [p₁, Nat.add_sub_cancel_left] using h1
    have hW_get₂ : ∀ i (hi : i < W.length),
        W[i]'hi = (blockR α t)[p₂ + i]'(by rw [length_blockR]; omega) := by
      intro i hi
      have h1 := List.getElem_of_eq huv₂ (i := p₂ + i)
        (by rw [List.length_append, List.length_append]; omega)
      rw [List.getElem_append_left (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)] at h1
      simpa only [p₂, Nat.add_sub_cancel_left] using h1
    -- Since `s ≠ t`, `W` cannot reach offset `2 ^ α` (the distinct sentinels `$_s ≠ $_t`).
    have hp2_le_m : p₂ + W.length ≤ 2 ^ α := by
      by_contra hgt_m
      have heq_m : p₂ + (W.length - 1) = 2 ^ α := by omega
      have hposW : 0 < W.length := lt_of_lt_of_le hd_pos hd_le_W
      have hch1 := hW_get₁ (W.length - 1) (by omega)
      have hch2 := hW_get₂ (W.length - 1) (by omega)
      have hdol2 : (blockR α t)[p₂ + (W.length - 1)]'(by rw [length_blockR]; omega) =
          SensAlpha.dollar ⟨t, ht⟩ := by
        simpa only [heq_m] using getElem_blockR_last ht
      have hdol1 : (blockR α s)[p₁ + (W.length - 1)]'(by rw [length_blockR]; omega) =
          SensAlpha.dollar ⟨t, ht⟩ := hch1.symm.trans (hch2.trans hdol2)
      have hs_eq := ((blockR_getElem_eq_dollar_iff (by omega : s < 2 ^ α) _).mp hdol1).2
      dsimp only at hs_eq
      omega
    -- Construct `a = ⌈s / 2 ^ q⌉` so `[a * 2 ^ q, (a + 1) * 2 ^ q) ⊆ [s, t)`.
    set a := (s + 2 ^ q - 1) / 2 ^ q
    have ha_lo : s ≤ a * 2 ^ q := by
      have hdm := Nat.div_add_mod (s + 2 ^ q - 1) (2 ^ q)
      have hmod := Nat.mod_lt (s + 2 ^ q - 1) h2q_pos
      rw [Nat.mul_comm] at hdm
      change a * 2 ^ q + (s + 2 ^ q - 1) % 2 ^ q = s + 2 ^ q - 1 at hdm
      omega
    have ha_hi : a * 2 ^ q + 2 ^ q ≤ t := by
      have hle : a * 2 ^ q ≤ s + 2 ^ q - 1 := Nat.div_mul_le_self _ _
      have hpow : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by rw [Nat.pow_succ]; ring
      omega
    -- Every length-`d` interval `[p₂, p₂ + d) ⊆ [0, 2^α)` contains `bitRev α (a * 2 ^ q + j)`.
    set r := bitRev (α - q) a
    have hr_lt : r < d := bitRev_lt (α - q) a
    set quo := p₂ / d
    set rem := p₂ % d
    have hrem_lt : rem < d := Nat.mod_lt p₂ hd_pos
    have hp2_dm : p₂ = quo * d + rem := by
      have := Nat.div_add_mod p₂ d
      rw [Nat.mul_comm] at this
      exact this.symm
    set v := if rem ≤ r then quo else quo + 1
    have hv_lo : p₂ ≤ v * d + r := by
      dsimp only [v]
      split_ifs with hrr
      · omega
      · rw [Nat.add_mul, Nat.one_mul]; omega
    have hv_hi : v * d + r < p₂ + d := by
      dsimp only [v]
      split_ifs with hrr
      · omega
      · rw [Nat.add_mul, Nat.one_mul]; omega
    have hv_lt : v < 2 ^ q := by
      have hmul_lt : v * d < 2 ^ q * d := by
        dsimp only [v]
        split_ifs with hrr
        · have : quo * d ≤ p₂ := by omega
          omega
        · have : (quo + 1) * d = quo * d + d := by ring
          omega
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    set j := bitRev q v
    have hj_lt : j < 2 ^ q := bitRev_lt q v
    set x := a * 2 ^ q + j
    have hx_lo : s ≤ x := by omega
    have hx_hi : x < t := by omega
    set pos := bitRev α x
    have hpos_eq : pos = v * d + r := by
      change bitRev α (a * 2 ^ q + j) = v * 2 ^ (α - q) + bitRev (α - q) a
      have hα_split : α = q + (α - q) := by omega
      conv_lhs => rw [hα_split]
      rw [bitRev_mul_pow_add hj_lt, bitRev_involutive hv_lt]
    have hpos_lt_m : pos < 2 ^ α := by omega
    have hrev_pos : bitRev α pos = x := bitRev_involutive (by omega : x < 2 ^ α)
    set off := pos - p₂
    have hoff_lt : off < W.length := by omega
    have hch1 := hW_get₁ off hoff_lt
    have hch2 := hW_get₂ off hoff_lt
    have hRt_a : (blockR α t)[p₂ + off]'(by rw [length_blockR]; omega) =
        SensAlpha.a ⟨pos, hpos_lt_m⟩ := by
      have heq_pos : p₂ + off = pos := by omega
      simp only [heq_pos]
      rw [getElem_blockR_lt hpos_lt_m]
      simp only [show bitRev α pos < t by omega, ↓reduceIte]
    have hRs_a : (blockR α s)[p₁ + off]'(by rw [length_blockR]; omega) =
        SensAlpha.a ⟨pos, hpos_lt_m⟩ := hch1.symm.trans (hch2.trans hRt_a)
    have hlt_s := ((blockR_getElem_eq_a_iff _).mp hRs_a).2
    dsimp only at hlt_s
    omega

/-- Real-valued form of Lemma `lem:block_lcs_bound`: `|W| ≤ 4 * 2 ^ α / (t - s)`. -/
theorem block_lcs_bound_real {α s t : ℕ} (hs : 1 ≤ s) (hst : s < t) (ht : t < 2 ^ α)
    {W : List (SensAlpha (2 ^ α))} (hWs : W <:+: blockR α s) (hWt : W <:+: blockR α t) :
    (W.length : ℝ) ≤ 4 * (2 ^ α : ℝ) / ((t - s : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((t - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - s)
  rw [le_div_iff₀ hpos]
  exact_mod_cast block_lcs_bound hs hst ht hWs hWt

end BlockLCSBound

/-! ## Character-Wise Increasing Trees and Lemma `lem:cost_4mf` -/

section CharacterWiseTrees

/-- Number of occurrences `n_x = 2 ^ α - 1 - π_α(x)` of character `a_x` in `S = strS α`. -/
def occCount (α x : ℕ) : ℕ := 2 ^ α - 1 - bitRev α x

/-- Position `o_{x, j} = (π_α(x) + j) * (2 ^ α + 1) + x` of the `j`-th occurrence of `a_x`
in `S = strS α` (`main.tex` line 1067). -/
def occPos (α x j : ℕ) : ℕ := (bitRev α x + j) * (2 ^ α + 1) + x

/-- For `x < 2 ^ α - 1`, `bitRev α x < 2 ^ α - 1`, so `occCount α x ≥ 1`. -/
theorem bitRev_lt_two_pow_sub_one {α x : ℕ} (hx : x < 2 ^ α - 1) :
    bitRev α x < 2 ^ α - 1 := by
  have hlt : bitRev α x < 2 ^ α := bitRev_lt α x
  by_contra hge
  have heq : bitRev α x = 2 ^ α - 1 := by omega
  have hmax := bitRev_max α
  have hx_eq := bitRev_injective (by omega : x < 2 ^ α) (by omega : 2 ^ α - 1 < 2 ^ α)
    (heq.trans hmax.symm)
  omega

/-- For `x < 2 ^ α - 1`, `a_x` has at least one occurrence in `strS α`. -/
theorem one_le_occCount {α x : ℕ} (hx : x < 2 ^ α - 1) : 1 ≤ occCount α x := by
  unfold occCount
  have := bitRev_lt_two_pow_sub_one hx
  omega

/-- Every occurrence position `occPos α x j` (`x < 2 ^ α - 1`, `j < occCount α x`)
lies inside `strS α`. -/
theorem occPos_lt_length_strS {α x j : ℕ} (hx : x < 2 ^ α - 1) (hj : j < occCount α x) :
    occPos α x j < (strS α).length := by
  rw [length_strS]
  unfold occPos occCount at *
  have hblk : bitRev α x + j + 1 ≤ 2 ^ α - 1 := by omega
  have hmul : (bitRev α x + j + 1) * (2 ^ α + 1) ≤ (2 ^ α - 1) * (2 ^ α + 1) :=
    Nat.mul_le_mul_right _ hblk
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Helper: character of `strS α` at any valid position `p` expressed via `blockR`. -/
private theorem getElem_strS_eq_blockR {α p : ℕ} (hp : p < (strS α).length) :
    (strS α)[p]'hp =
      (blockR α (p / (2 ^ α + 1) + 1))[p % (2 ^ α + 1)]'(by
        rw [length_blockR]; exact Nat.mod_lt p (Nat.succ_pos _)) := by
  set L := 2 ^ α + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have hblocks_L : ∀ b ∈ (sOrder α).map (blockR α), b.length = L := by
    intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨x, _, rfl⟩; exact length_blockR α x
  have h1 := getElem_flatten_uniform hL_pos hblocks_L (p := p) (by rw [← strS_eq]; exact hp)
  have h2 := List.getElem_of_eq (strS_eq α) (i := p) hp
  rw [h2, h1]
  have hdiv_lt : p / L < ((sOrder α).map (blockR α)).length := by
    rw [List.length_map, length_sOrder]
    rw [length_strS, Nat.mul_comm] at hp
    exact Nat.div_lt_of_lt_mul hp
  have hblk : ((sOrder α).map (blockR α))[p / L]'hdiv_lt = blockR α (p / L + 1) := by
    rw [List.getElem_map, getElem_sOrder (by rwa [List.length_map] at hdiv_lt)]
  exact List.getElem_of_eq hblk (i := p % L) (by
    rw [hblocks_L _ (List.getElem_mem hdiv_lt)]; exact Nat.mod_lt p hL_pos)

/-- At `occPos α x j`, `strS α` contains `a_x`. -/
theorem getElem_strS_occPos {α x j : ℕ} (hx : x < 2 ^ α - 1) (hj : j < occCount α x) :
    (strS α)[occPos α x j]'(occPos_lt_length_strS hx hj) = SensAlpha.a ⟨x, by omega⟩ := by
  rw [getElem_strS_eq_blockR]
  have hL_pos : 0 < 2 ^ α + 1 := Nat.succ_pos _
  have hdiv : occPos α x j / (2 ^ α + 1) = bitRev α x + j := by
    unfold occPos
    rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : occPos α x j % (2 ^ α + 1) = x := by
    unfold occPos
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hget : (blockR α (occPos α x j / (2 ^ α + 1) + 1))[occPos α x j % (2 ^ α + 1)]'(by
      rw [length_blockR]; exact Nat.mod_lt _ hL_pos) =
      (blockR α (bitRev α x + j + 1))[x]'(by rw [length_blockR]; omega) := by
    simp only [hdiv, hmod]
  rw [hget, getElem_blockR_lt (by omega)]
  simp only [show bitRev α x < bitRev α x + j + 1 by omega, ↓reduceIte]

/-- Complete characterization of occurrences of `a_x` (`x < 2 ^ α - 1`) in `strS α`. -/
theorem getElem_strS_eq_a_iff {α x p : ℕ} (hx : x < 2 ^ α - 1) (hp : p < (strS α).length) :
    (strS α)[p]'hp = SensAlpha.a ⟨x, by omega⟩ ↔ ∃ j < occCount α x, p = occPos α x j := by
  constructor
  · intro heq
    rw [getElem_strS_eq_blockR hp, blockR_getElem_eq_a_iff] at heq
    rcases heq with ⟨hmod, hlt⟩
    dsimp only at hmod hlt
    have hdiv_lt : p / (2 ^ α + 1) < 2 ^ α - 1 := by
      rw [length_strS, Nat.mul_comm] at hp
      exact Nat.div_lt_of_lt_mul hp
    refine ⟨p / (2 ^ α + 1) - bitRev α x, ?_, ?_⟩
    · unfold occCount; omega
    · unfold occPos
      have hdm := Nat.div_add_mod p (2 ^ α + 1)
      rw [Nat.mul_comm] at hdm
      rw [hmod] at hdm
      have : bitRev α x + (p / (2 ^ α + 1) - bitRev α x) = p / (2 ^ α + 1) := by omega
      rw [this]
      exact hdm.symm
  · rintro ⟨j, hj, rfl⟩
    exact getElem_strS_occPos hx hj

/-- Leftmost occurrence `occPos α x 0` has `E.tau (occPos α x 0) = none`. -/
theorem tau_occPos_zero {α x : ℕ} (E : LZLikeEncoding (strS α)) (hx : x < 2 ^ α - 1) :
    E.tau (occPos α x 0) = none := by
  have hj0 : 0 < occCount α x := one_le_occCount hx
  rw [E.tau_eq_none_iff (occPos_lt_length_strS hx hj0)]
  intro p hp heq
  rw [getElem_strS_occPos hx hj0] at heq
  obtain ⟨k, _, rfl⟩ :=
    (getElem_strS_eq_a_iff hx (lt_trans hp (occPos_lt_length_strS hx hj0))).mp heq
  unfold occPos at hp
  have : (bitRev α x + 0) * (2 ^ α + 1) ≤ (bitRev α x + k) * (2 ^ α + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Every non-leftmost occurrence `occPos α x j` (`0 < j < occCount α x`) transitions via `E.tau`
to a strictly earlier occurrence `occPos α x k` with `k < j`. -/
theorem exists_parent_occPos {α x j : ℕ} (E : LZLikeEncoding (strS α))
    (hx : x < 2 ^ α - 1) (hj0 : 0 < j) (hj : j < occCount α x) :
    ∃ k < j, E.tau (occPos α x j) = some (occPos α x k) := by
  have hpos_j := occPos_lt_length_strS hx hj
  have hlt0 : occPos α x 0 < occPos α x j := by
    unfold occPos
    have : (bitRev α x + 0) * (2 ^ α + 1) < (bitRev α x + j) * (2 ^ α + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos _)
    omega
  have hne_none : E.tau (occPos α x j) ≠ none := by
    intro h0
    rw [E.tau_eq_none_iff hpos_j] at h0
    exact h0 (occPos α x 0) hlt0
      ((getElem_strS_occPos hx (one_le_occCount hx)).trans (getElem_strS_occPos hx hj).symm)
  cases htau : E.tau (occPos α x j) with
  | none => exact absurd htau hne_none
  | some p =>
    have hp_lt := E.tau_lt htau
    obtain ⟨_, hp_ch⟩ := E.tau_char htau
    rw [getElem_strS_occPos hx hj] at hp_ch
    obtain ⟨k, _, rfl⟩ := (getElem_strS_eq_a_iff hx (lt_trans hp_lt hpos_j)).mp hp_ch
    refine ⟨k, ?_, rfl⟩
    unfold occPos at hp_lt
    by_contra hge
    have : (bitRev α x + j) * (2 ^ α + 1) ≤ (bitRev α x + k) * (2 ^ α + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- The character-wise increasing tree `T_x` of character `a_x` (`x < 2 ^ α - 1`) induced by an
LZ-like encoding `E` of `S = strS α` (`main.tex` lines 1065--1070). -/
noncomputable def charTree {α x : ℕ} (E : LZLikeEncoding (strS α)) (hx : x < 2 ^ α - 1) :
    IncreasingTree (occCount α x) := by
  classical
  exact {
    hn := one_le_occCount hx
    parent := fun j =>
      if hj0 : 0 < j.val then
        let hex := exists_parent_occPos E hx hj0 j.isLt
        ⟨Classical.choose hex, lt_trans (Classical.choose_spec hex).1 j.isLt⟩
      else ⟨0, one_le_occCount hx⟩
    parent_zero := by simp
    parent_lt := fun j hj0 => by
      simp only [hj0, ↓reduceDIte]
      exact (Classical.choose_spec (exists_parent_occPos E hx hj0 j.isLt)).1
  }

/-- For every nonzero vertex `j` of `charTree E hx`, `E.tau (occPos α x j)` equals
`occPos α x (parent j)`. -/
theorem tau_occPos_eq_charTree_parent {α x : ℕ} (E : LZLikeEncoding (strS α))
    (hx : x < 2 ^ α - 1) {j : Fin (occCount α x)} (hj0 : 0 < j.val) :
    E.tau (occPos α x j.val) = some (occPos α x ((charTree E hx).parent j).val) := by
  classical
  have hpar : ((charTree E hx).parent j).val =
      Classical.choose (exists_parent_occPos E hx hj0 j.isLt) := by
    simp [charTree, hj0]
  rw [hpar]
  exact (Classical.choose_spec (exists_parent_occPos E hx hj0 j.isLt)).2

/-- Vertex depth in `charTree E hx` matches position depth in `E` (`main.tex` line 1073). -/
theorem depth_charTree {α x : ℕ} (E : LZLikeEncoding (strS α)) (hx : x < 2 ^ α - 1)
    (j : Fin (occCount α x)) :
    (charTree E hx).depth j = E.depth (occPos α x j.val) := by
  rcases j with ⟨j, hj⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      rw [(charTree E hx).depth_zero, E.depth_of_tau_none (tau_occPos_zero E hx)]
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      rw [(charTree E hx).depth_of_pos hjpos]
      have htau := tau_occPos_eq_charTree_parent E hx (j := ⟨j, hj⟩) hjpos
      rw [E.depth_of_tau_some htau]
      have hlt := (charTree E hx).parent_lt ⟨j, hj⟩ hjpos
      have hih := ih ((charTree E hx).parent ⟨j, hj⟩).val hlt ((charTree E hx).parent ⟨j, hj⟩).isLt
      rw [← hih]

/-- Height of every character-wise increasing tree is at most `E.height` (`main.tex` line 1074). -/
theorem height_charTree_le {α x : ℕ} (E : LZLikeEncoding (strS α)) (hx : x < 2 ^ α - 1) :
    (charTree E hx).height ≤ E.height := by
  rw [IncreasingTree.height_le_iff]
  intro j
  rw [depth_charTree]
  exact E.depth_le_height (occPos_lt_length_strS hx j.isLt)

/-- Position-level edge weight contributing to `C_E = ∑_x cost(T_x)`. -/
private noncomputable def posWeight {α : ℕ} (E : LZLikeEncoding (strS α)) (p : ℕ) : ℕ :=
  match E.tau p with
  | none => 0
  | some q =>
    if hx : p % (2 ^ α + 1) < 2 ^ α - 1 then
      if (strS α)[p]? = some (SensAlpha.a ⟨p % (2 ^ α + 1), by omega⟩) then
        p / (2 ^ α + 1) - q / (2 ^ α + 1)
      else 0
    else 0

/-- Partitioning a range sum over `ws.flatten.length` into sums over each phrase `ws[i]`. -/
private theorem sum_range_flatten_eq {β : Type*} (ws : List (List β)) (f : ℕ → ℕ) :
    ∑ p ∈ Finset.range ws.flatten.length, f p =
      ∑ i : Fin ws.length, ∑ r ∈ Finset.range ws[i].length, f (phraseStart ws i + r) := by
  induction ws generalizing f with
  | nil => simp
  | cons u ws ih =>
    simp only [List.flatten_cons, List.length_append, Finset.sum_range_add, List.length_cons,
      Fin.sum_univ_succ, Fin.val_zero, phraseStart_zero, zero_add]
    congr 1
    rw [ih (fun p => f (u.length + p))]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Fin.val_succ, phraseStart_cons_succ, Nat.add_assoc]

/-- **Lemma `lem:cost_4mf`** (`main.tex` lines 1080--1102):
The total cost `C_E = ∑_{x < 2^α - 1} cost(T_x)` of all character-wise increasing trees is at
most `4 * 2 ^ α * E.size`. -/
theorem cost_4mf {α : ℕ} (E : LZLikeEncoding (strS α)) :
    ∑ x : Fin (2 ^ α - 1), (charTree E x.isLt).cost ≤ 4 * 2 ^ α * E.size := by
  classical
  have hL_pos : 0 < 2 ^ α + 1 := Nat.succ_pos _
  -- Step 1: Identify `∑_x cost(T_x)` with `∑_{p < |S|} posWeight E p`.
  have hsum_eq :
      ∑ x : Fin (2 ^ α - 1), (charTree E x.isLt).cost =
        ∑ p ∈ Finset.range (strS α).length, posWeight E p := by
    let pred : ℕ → Prop := fun p =>
      ∃ hx : p % (2 ^ α + 1) < 2 ^ α - 1,
        (strS α)[p]? = some (SensAlpha.a ⟨p % (2 ^ α + 1), by omega⟩)
    let P := (Finset.range (strS α).length).filter pred
    have hfilter :
        ∑ p ∈ Finset.range (strS α).length, posWeight E p = ∑ p ∈ P, posWeight E p := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (strS α).length) pred
        (posWeight E)
      have hzero : ∑ p ∈ (Finset.range (strS α).length).filter (fun p => ¬ pred p),
          posWeight E p = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_filter] at hp
        unfold posWeight
        cases htau : E.tau p with
        | none => rfl
        | some q =>
          dsimp only
          split_ifs with hx hch
          · exact (hp.2 ⟨hx, hch⟩).elim
          · rfl
          · rfl
      rw [hzero, Nat.add_zero] at hsplit
      exact hsplit.symm
    rw [hfilter]
    have hsigma :
        ∑ x : Fin (2 ^ α - 1), (charTree E x.isLt).cost =
          ∑ xj : (x : Fin (2 ^ α - 1)) × Fin (occCount α x.val),
            (xj.2.val - ((charTree E xj.1.isLt).parent xj.2).val) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun x _ => (charTree E x.isLt).cost_eq
    rw [hsigma]
    refine Finset.sum_bij (fun xj _ => occPos α xj.1.val xj.2.val) ?_ ?_ ?_ ?_
    · intro ⟨x, j⟩ _
      rw [Finset.mem_filter, Finset.mem_range]
      have hlt := occPos_lt_length_strS x.isLt j.isLt
      have hmod : occPos α x.val j.val % (2 ^ α + 1) = x.val := by
        unfold occPos; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      refine ⟨hlt, by rw [hmod]; exact x.isLt, ?_⟩
      rw [List.getElem?_eq_getElem hlt, getElem_strS_occPos x.isLt j.isLt]
      congr 2; exact Fin.ext hmod.symm
    · intro ⟨x₁, j₁⟩ _ ⟨x₂, j₂⟩ _ heq
      have hmod1 : occPos α x₁.val j₁.val % (2 ^ α + 1) = x₁.val := by
        unfold occPos; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : occPos α x₂.val j₂.val % (2 ^ α + 1) = x₂.val := by
        unfold occPos; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hx : x₁ = x₂ := Fin.ext (by rw [← hmod1, heq, hmod2])
      subst hx
      have hdiv1 : occPos α x₁.val j₁.val / (2 ^ α + 1) = bitRev α x₁.val + j₁.val := by
        unfold occPos
        rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hdiv2 : occPos α x₁.val j₂.val / (2 ^ α + 1) = bitRev α x₁.val + j₂.val := by
        unfold occPos
        rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hj : j₁ = j₂ := Fin.ext (by
        have := congrArg (· / (2 ^ α + 1)) heq
        rw [hdiv1, hdiv2] at this
        omega)
      subst hj; rfl
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨hp_lt, hx, hch⟩ := hp
      rw [List.getElem?_eq_getElem hp_lt, Option.some.injEq] at hch
      obtain ⟨j, hj, hp_eq⟩ := (getElem_strS_eq_a_iff hx hp_lt).mp hch
      exact ⟨⟨⟨p % (2 ^ α + 1), hx⟩, ⟨j, hj⟩⟩, Finset.mem_univ _, hp_eq.symm⟩
    · intro ⟨x, j⟩ _
      have hmod : occPos α x.val j.val % (2 ^ α + 1) = x.val := by
        unfold occPos; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : ∀ k, occPos α x.val k / (2 ^ α + 1) = bitRev α x.val + k := fun k => by
        unfold occPos
        rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, one_le_occCount x.isLt⟩ := Fin.ext hj0
        subst hj_eq
        rw [show ((charTree E x.isLt).parent ⟨0, one_le_occCount x.isLt⟩) =
            ⟨0, one_le_occCount x.isLt⟩ from (charTree E x.isLt).parent_zero]
        simp only [Nat.sub_self, posWeight, tau_occPos_zero E x.isLt]
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have htau := tau_occPos_eq_charTree_parent E x.isLt hjpos
        unfold posWeight
        rw [htau]
        dsimp only
        have hx' : occPos α x.val j.val % (2 ^ α + 1) < 2 ^ α - 1 := by rw [hmod]; exact x.isLt
        have hch' : (strS α)[occPos α x.val j.val]? =
            some (SensAlpha.a ⟨occPos α x.val j.val % (2 ^ α + 1), by omega⟩) := by
          rw [List.getElem?_eq_getElem (occPos_lt_length_strS x.isLt j.isLt),
            getElem_strS_occPos x.isLt j.isLt]
          congr 2; exact Fin.ext hmod.symm
        simp only [hx', hch', ↓reduceDIte, ↓reduceIte]
        rw [hdiv j.val, hdiv ((charTree E x.isLt).parent j).val]
        omega
  -- Step 2: Partition by phrases and bound each phrase's contribution by `4 * 2 ^ α`.
  have hlen_eq : (strS α).length = E.phrases.flatten.length :=
    (congrArg List.length E.flatten_eq).symm
  rw [hsum_eq, hlen_eq, sum_range_flatten_eq E.phrases (posWeight E)]
  have hphrase_bound : ∀ i : Fin E.phrases.length,
      ∑ r ∈ Finset.range E.phrases[i.val].length, posWeight E (phraseStart E.phrases i.val + r) ≤
        4 * 2 ^ α := by
    intro i
    set b := phraseStart E.phrases i.val
    set F := E.phrases[i.val]
    have hF_ne : F ≠ [] := E.ne_nil _ (List.getElem_mem i.isLt)
    have hF_pos : 0 < F.length := List.length_pos_of_ne_nil hF_ne
    have hF_le : b + F.length ≤ (strS α).length := by
      have := phraseStart_add_length_le E.phrases i.isLt
      rwa [E.flatten_eq] at this
    have hspec := E.source_spec i.val i.isLt
    cases hsrc : E.sources[i.val]'(by rw [E.sources_length]; exact i.isLt) with
    | none =>
      have hzero : ∀ r ∈ Finset.range F.length, posWeight E (b + r) = 0 := by
        intro r hr
        rw [Finset.mem_range] at hr
        have htau := E.tau_eq_of_phrase i.isLt (i := b + r) (by omega)
          (by change b + r < b + F.length; omega)
        rw [hsrc] at htau
        simp [posWeight, htau]
      rw [Finset.sum_eq_zero hzero]
      exact Nat.zero_le _
    | some s =>
      rw [hsrc] at hspec
      by_cases hall0 : ∀ r ∈ Finset.range F.length, posWeight E (b + r) = 0
      · rw [Finset.sum_eq_zero hall0]; exact Nat.zero_le _
      · push Not at hall0
        obtain ⟨r₀, hr₀, hpos_w⟩ := hall0
        rw [Finset.mem_range] at hr₀
        have hr₀_a : ∃ x₀ : Fin (2 ^ α), (strS α)[b + r₀]'(by omega) = SensAlpha.a x₀ := by
          unfold posWeight at hpos_w
          cases htau : E.tau (b + r₀) with
          | none => rw [htau] at hpos_w; exact absurd rfl hpos_w
          | some q =>
            rw [htau] at hpos_w
            dsimp only at hpos_w
            split_ifs at hpos_w with hx hch
            · rw [List.getElem?_eq_getElem (by omega : b + r₀ < (strS α).length),
                Option.some.injEq] at hch
              exact ⟨⟨(b + r₀) % (2 ^ α + 1), by omega⟩, hch⟩
            · exact absurd rfl hpos_w
            · exact absurd rfl hpos_w
        obtain ⟨x₀, hx₀⟩ := hr₀_a
        have hF_slice : ((strS α).drop b).take F.length = F := by
          have := getElem_eq_take_drop_flatten E.phrases i.isLt
          rw [E.flatten_eq] at this
          exact this.symm
        have heq_sub : ((strS α).drop b).take F.length = ((strS α).drop s).take F.length :=
          hF_slice.trans hspec.2.symm
        have ha_mem : SensAlpha.a x₀ ∈ ((strS α).drop b).take F.length := by
          rw [List.mem_iff_getElem]
          refine ⟨r₀, by rw [List.length_take, List.length_drop]; omega, ?_⟩
          simp only [List.getElem_take, List.getElem_drop, hx₀]
        obtain ⟨hb_blk, hs_blk, hoff_eq⟩ :=
          equal_substring_offsets (Or.inl rfl) (p₁ := b) (p₂ := s) (len := F.length)
            (by omega) hF_pos hF_le (by omega) heq_sub
        have hmod_eq : b % (2 ^ α + 1) = s % (2 ^ α + 1) := hoff_eq x₀ ha_mem
        set blk_t := b / (2 ^ α + 1)
        set blk_s := s / (2 ^ α + 1)
        have hbt_lt : blk_t < 2 ^ α - 1 := by
          have hblt : b < (strS α).length := by omega
          rw [length_strS, Nat.mul_comm] at hblt
          exact Nat.div_lt_of_lt_mul hblt
        have hbs_lt : blk_s < blk_t := by
          have hdm_b : (2 ^ α + 1) * blk_t + b % (2 ^ α + 1) = b := Nat.div_add_mod b (2 ^ α + 1)
          have hdm_s : (2 ^ α + 1) * blk_s + s % (2 ^ α + 1) = s := Nat.div_add_mod s (2 ^ α + 1)
          have hlt_mul : (2 ^ α + 1) * blk_s < (2 ^ α + 1) * blk_t := by omega
          exact Nat.lt_of_mul_lt_mul_left hlt_mul
        have hgap : 2 ^ α + 1 ≤ b - s := by
          have hdm_b : (2 ^ α + 1) * blk_t + b % (2 ^ α + 1) = b := Nat.div_add_mod b (2 ^ α + 1)
          have hdm_s : (2 ^ α + 1) * blk_s + s % (2 ^ α + 1) = s := Nat.div_add_mod s (2 ^ α + 1)
          have hmul : (2 ^ α + 1) * (blk_s + 1) ≤ (2 ^ α + 1) * blk_t :=
            Nat.mul_le_mul_left (2 ^ α + 1) (by omega)
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        -- Each `r < F.length` has `posWeight E (b + r) ≤ blk_t - blk_s`.
        have hterm_le : ∀ r ∈ Finset.range F.length, posWeight E (b + r) ≤ blk_t - blk_s := by
          intro r hr
          rw [Finset.mem_range] at hr
          have htau := E.tau_eq_of_phrase i.isLt (i := b + r) (by omega)
            (by change b + r < b + F.length; omega)
          simp only [hsrc, show phraseStart E.phrases i.val = b from rfl, Nat.add_sub_cancel_left,
            Nat.mod_eq_of_lt (by omega : r < b - s)] at htau
          unfold posWeight
          rw [htau]
          dsimp only
          split_ifs with hx hch
          · have hdiv_b : (b + r) / (2 ^ α + 1) = blk_t := by
              have hdm : (2 ^ α + 1) * blk_t + b % (2 ^ α + 1) = b :=
                Nat.div_add_mod b (2 ^ α + 1)
              have heq : b + r = (2 ^ α + 1) * blk_t + (b % (2 ^ α + 1) + r) := by omega
              rw [heq, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hdiv_s : (s + r) / (2 ^ α + 1) = blk_s := by
              have hdm : (2 ^ α + 1) * blk_s + s % (2 ^ α + 1) = s :=
                Nat.div_add_mod s (2 ^ α + 1)
              have heq : s + r = (2 ^ α + 1) * blk_s + (s % (2 ^ α + 1) + r) := by omega
              rw [heq, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            rw [hdiv_b, hdiv_s]
          · exact Nat.zero_le _
          · exact Nat.zero_le _
        -- `F` is a common infix of `blockR α (blk_s + 1)` and `blockR α (blk_t + 1)`.
        have hblocks_L : ∀ u ∈ (sOrder α).map (blockR α), u.length = 2 ^ α + 1 := by
          intro u hu; rw [List.mem_map] at hu; rcases hu with ⟨x, _, rfl⟩; exact length_blockR α x
        have hF_in_t : F <:+: blockR α (blk_t + 1) := by
          have hidx_t : blk_t < ((sOrder α).map (blockR α)).length := by
            rw [List.length_map, length_sOrder]; exact hbt_lt
          have h1 := drop_take_flatten_uniform hL_pos hblocks_L hidx_t
          rw [← strS_eq, List.getElem_map,
            getElem_sOrder (by rw [length_sOrder]; exact hbt_lt)] at h1
          have hsub : F = ((blockR α (blk_t + 1)).drop (b % (2 ^ α + 1))).take F.length := by
            rw [← h1, List.drop_take, List.drop_drop, List.take_take,
              Nat.min_eq_left (by omega : F.length ≤ 2 ^ α + 1 - b % (2 ^ α + 1))]
            have hdm : blk_t * (2 ^ α + 1) + b % (2 ^ α + 1) = b := by
              have := Nat.div_add_mod b (2 ^ α + 1); rw [Nat.mul_comm] at this; exact this
            rw [hdm, hF_slice]
          rw [hsub]
          exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
        have hF_in_s : F <:+: blockR α (blk_s + 1) := by
          have hidx_s : blk_s < ((sOrder α).map (blockR α)).length := by
            rw [List.length_map, length_sOrder]; omega
          have h1 := drop_take_flatten_uniform hL_pos hblocks_L hidx_s
          rw [← strS_eq, List.getElem_map, getElem_sOrder (by rw [length_sOrder]; omega)] at h1
          have hsub : F = ((blockR α (blk_s + 1)).drop (s % (2 ^ α + 1))).take F.length := by
            rw [← h1, List.drop_take, List.drop_drop, List.take_take,
              Nat.min_eq_left (by omega : F.length ≤ 2 ^ α + 1 - s % (2 ^ α + 1))]
            have hdm : blk_s * (2 ^ α + 1) + s % (2 ^ α + 1) = s := by
              have := Nat.div_add_mod s (2 ^ α + 1); rw [Nat.mul_comm] at this; exact this
            rw [hdm, hspec.2]
          rw [hsub]
          exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
        have hlcs := block_lcs_bound (s := blk_s + 1) (t := blk_t + 1)
          (Nat.succ_pos _) (Nat.succ_lt_succ hbs_lt) (by omega) hF_in_s hF_in_t
        have hsum_le : ∑ r ∈ Finset.range F.length, posWeight E (b + r) ≤
            F.length * (blk_t - blk_s) := by
          calc
            ∑ r ∈ Finset.range F.length, posWeight E (b + r)
              ≤ ∑ _r ∈ Finset.range F.length, (blk_t - blk_s) := Finset.sum_le_sum hterm_le
            _ = F.length * (blk_t - blk_s) := by simp
        have hsub_eq : blk_t + 1 - (blk_s + 1) = blk_t - blk_s := by omega
        rw [hsub_eq] at hlcs
        exact hsum_le.trans hlcs
  calc
    ∑ i : Fin E.phrases.length, ∑ r ∈ Finset.range E.phrases[i].length,
        posWeight E (phraseStart E.phrases i + r)
      ≤ ∑ _i : Fin E.phrases.length, (4 * 2 ^ α) := Finset.sum_le_sum fun i _ => hphrase_bound i
    _ = E.phrases.length * (4 * 2 ^ α) := by simp
    _ = 4 * 2 ^ α * E.size := by rw [E.size_eq]; ring

end CharacterWiseTrees

/-! ## Theorem `thm:lz_height_phrase_bound` and Final Asymptotic Theorem -/

section HeightBoundedMain

/-- For `α ≥ 3`, every LZ-like encoding `E` of `strS α` has `height(E) ≥ 1`, because `b` occurs
at least twice in `strS α` (`main.tex` lines 1112--1113). -/
theorem one_le_height_strS {α : ℕ} (hα : 3 ≤ α) (E : LZLikeEncoding (strS α)) :
    1 ≤ E.height := by
  have hm8 : 8 ≤ 2 ^ α := by
    calc 8 = 2 ^ 3 := by ring
      _ ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα
  have h1_lt : 1 < (strS α).length := by
    rw [length_strS_eq_four_pow_sub_one]
    have : 4 ^ 3 ≤ 4 ^ α := Nat.pow_le_pow_right (by omega) hα
    omega
  have h2_lt : 2 < (strS α).length := by
    rw [length_strS_eq_four_pow_sub_one]
    have : 4 ^ 3 ≤ 4 ^ α := Nat.pow_le_pow_right (by omega) hα
    omega
  have hS1 : (strS α)[1]'h1_lt = SensAlpha.b := by
    rw [getElem_strS_eq_blockR h1_lt]
    have hdiv : 1 / (2 ^ α + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : 1 % (2 ^ α + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    have hget : (blockR α (1 / (2 ^ α + 1) + 1))[1 % (2 ^ α + 1)]'(by
        rw [length_blockR]; exact Nat.mod_lt _ (Nat.succ_pos _)) =
        (blockR α 1)[1]'(by rw [length_blockR]; omega) := by simp only [hdiv, hmod]
    rw [hget, getElem_blockR_lt (by omega)]
    have hrev1 : bitRev α 1 = 2 ^ (α - 1) := bitRev_one (by omega)
    have hge1 : 1 ≤ 2 ^ (α - 1) := Nat.one_le_two_pow
    simp only [hrev1, show ¬ 2 ^ (α - 1) < 1 by omega, ↓reduceIte]
  have hS2 : (strS α)[2]'h2_lt = SensAlpha.b := by
    rw [getElem_strS_eq_blockR h2_lt]
    have hdiv : 2 / (2 ^ α + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : 2 % (2 ^ α + 1) = 2 := Nat.mod_eq_of_lt (by omega)
    have hget : (blockR α (2 / (2 ^ α + 1) + 1))[2 % (2 ^ α + 1)]'(by
        rw [length_blockR]; exact Nat.mod_lt _ (Nat.succ_pos _)) =
        (blockR α 1)[2]'(by rw [length_blockR]; omega) := by simp only [hdiv, hmod]
    rw [hget, getElem_blockR_lt (by omega)]
    have hrev2_ne0 : bitRev α 2 ≠ 0 := fun h0 => by
      have := (bitRev_zero_iff (by omega : 2 < 2 ^ α)).mp h0
      omega
    simp only [show ¬ bitRev α 2 < 1 by omega, ↓reduceIte]
  have hne_none : E.tau 2 ≠ none := by
    intro h0
    rw [E.tau_eq_none_iff h2_lt] at h0
    exact h0 1 (by omega) (hS1.trans hS2.symm)
  cases htau : E.tau 2 with
  | none => exact absurd htau hne_none
  | some p =>
    have hdep : 1 ≤ E.depth 2 := by rw [E.depth_of_tau_some htau]; omega
    exact hdep.trans (E.depth_le_height h2_lt)

/-- **Theorem `thm:lz_height_phrase_bound`** (`main.tex` lines 1105--1134):
For every `α ≥ 3` and every LZ-like encoding `E` of `S = strS α`,
`|E| ≥ (2 ^ α / 32) * ⌊log_{height(E) + 1}(2 ^ α / 4)⌋`. -/
theorem lz_height_phrase_bound {α : ℕ} (hα : 3 ≤ α) (E : LZLikeEncoding (strS α)) :
    ((2 ^ α : ℝ) / 32) *
      (⌊Real.log ((2 ^ α : ℝ) / 4) / Real.log ((E.height : ℝ) + 1)⌋ : ℝ) ≤ (E.size : ℝ) := by
  set half := 2 ^ (α - 1)
  have hm_eq : 2 ^ α = 2 * half := by
    change 2 ^ α = 2 * 2 ^ (α - 1)
    conv_lhs => rw [show α = (α - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hhalf4 : 4 ≤ half := by
    calc 4 = 2 ^ 2 := by ring
      _ ≤ 2 ^ (α - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hh1 : 1 ≤ E.height := one_le_height_strS hα E
  let X : Finset (Fin (2 ^ α - 1)) := Finset.univ.filter (fun x => bitRev α x.val < half)
  have hX_card : X.card = half := by
    rw [← Finset.card_range half]
    refine Finset.card_bij (fun x _ => bitRev α x.val) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_range.mpr hx.2
    · intro x₁ _ x₂ _ heq
      exact Fin.ext (bitRev_injective (by omega : x₁.val < 2 ^ α) (by omega : x₂.val < 2 ^ α) heq)
    · intro y hy
      rw [Finset.mem_range] at hy
      have hy_lt : bitRev α y < 2 ^ α - 1 := bitRev_lt_two_pow_sub_one (by omega)
      refine ⟨⟨bitRev α y, hy_lt⟩, ?_, bitRev_involutive (by omega)⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rwa [bitRev_involutive (by omega : y < 2 ^ α)]⟩
  -- For every `x ∈ X`, `cost(T_x) ≥ (2^α / 4) * ⌊log_{h + 1}(2^α / 4)⌋`.
  have hcost_x : ∀ x ∈ X,
      ((2 ^ α : ℝ) / 4) * (⌊Real.log ((2 ^ α : ℝ) / 4) / Real.log ((E.height : ℝ) + 1)⌋ : ℝ) ≤
        ((charTree E x.isLt).cost : ℝ) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hnx : half ≤ occCount α x.val := by unfold occCount; omega
    have hmono := minTreeCost_mono_left_le (h := E.height) (by omega : 1 ≤ half) hnx
    have hle_cost := hmono.trans (minTreeCost_le (charTree E x.isLt) (height_charTree_le E x.isLt))
    have hne_top := minTreeCost_ne_top_of_pos (n := half) (by omega) hh1
    have hto_le : (minTreeCost half E.height).toNat ≤ (charTree E x.isLt).cost := by
      have hcast : ((minTreeCost half E.height).toNat : ENat) = minTreeCost half E.height :=
        ENat.natCast_toNat hne_top
      rw [← hcast] at hle_cost
      exact Nat.cast_le.mp hle_cost
    have hbd := minTreeCost_cost_bound (r := half) (h := E.height) (by omega) hh1
    have hhalf_r : (half : ℝ) / 2 = (2 ^ α : ℝ) / 4 := by
      have : (2 ^ α : ℝ) = 2 * (half : ℝ) := by exact_mod_cast hm_eq
      linarith
    rw [hhalf_r] at hbd
    exact hbd.trans (by exact_mod_cast hto_le)
  have hsum_X :
      (half : ℝ) * (((2 ^ α : ℝ) / 4) *
        (⌊Real.log ((2 ^ α : ℝ) / 4) / Real.log ((E.height : ℝ) + 1)⌋ : ℝ)) ≤
      ∑ x ∈ X, ((charTree E x.isLt).cost : ℝ) := by
    calc
      (half : ℝ) * (((2 ^ α : ℝ) / 4) *
          (⌊Real.log ((2 ^ α : ℝ) / 4) / Real.log ((E.height : ℝ) + 1)⌋ : ℝ))
        = ∑ _x ∈ X, (((2 ^ α : ℝ) / 4) *
            (⌊Real.log ((2 ^ α : ℝ) / 4) / Real.log ((E.height : ℝ) + 1)⌋ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hX_card]
      _ ≤ ∑ x ∈ X, ((charTree E x.isLt).cost : ℝ) := Finset.sum_le_sum hcost_x
  have hsum_all :
      ∑ x ∈ X, ((charTree E x.isLt).cost : ℝ) ≤
        ∑ x : Fin (2 ^ α - 1), ((charTree E x.isLt).cost : ℝ) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
  have h4mf :
      ∑ x : Fin (2 ^ α - 1), ((charTree E x.isLt).cost : ℝ) ≤ 4 * (2 ^ α : ℝ) * (E.size : ℝ) := by
    exact_mod_cast cost_4mf E
  have hcomb : (half : ℝ) * (((2 ^ α : ℝ) / 4) *
      (⌊Real.log ((2 ^ α : ℝ) / 4) / Real.log ((E.height : ℝ) + 1)⌋ : ℝ)) ≤
      4 * (2 ^ α : ℝ) * (E.size : ℝ) := (hsum_X.trans hsum_all).trans h4mf
  have hm_pos : (0 : ℝ) < (2 ^ α : ℝ) := by positivity
  have hm_half : (2 ^ α : ℝ) = 2 * (half : ℝ) := by exact_mod_cast hm_eq
  nlinarith

/-- `zHat` form of Theorem `thm:lz_height_phrase_bound`: for every `α ≥ 3` and `h ≥ 1`,
`\hat{z}_h(strS α) ≥ (2 ^ α / 32) * ⌊log_{h + 1}(2 ^ α / 4)⌋` (`main.tex` lines 1146--1153). -/
theorem zHat_strS_lower_bound {α h : ℕ} (hα : 3 ≤ α) (hh : 1 ≤ h) :
    ((2 ^ α : ℝ) / 32) *
      (⌊Real.log ((2 ^ α : ℝ) / 4) / Real.log ((h : ℝ) + 1)⌋ : ℝ) ≤ (zHat h (strS α) : ℝ) := by
  obtain ⟨E, hE_ht, hE_sz⟩ := exists_lzLikeEncoding_eq_zHat hh (strS α)
  rw [← hE_sz]
  have h1 := lz_height_phrase_bound hα E
  have hh' : 1 ≤ E.height := one_le_height_strS hα E
  have hnum_nn : 0 ≤ Real.log ((2 ^ α : ℝ) / 4) := by
    apply Real.log_nonneg
    have hm8 : (8 : ℝ) ≤ (2 ^ α : ℝ) := by
      have : 2 ^ 3 ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα
      exact_mod_cast this
    linarith
  have hden_pos : 0 < Real.log ((E.height : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < E.height + 1))
  have hden_le : Real.log ((E.height : ℝ) + 1) ≤ Real.log ((h : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E.height + 1 ≤ h + 1))
  have hquot_le :
      Real.log ((2 ^ α : ℝ) / 4) / Real.log ((h : ℝ) + 1) ≤
        Real.log ((2 ^ α : ℝ) / 4) / Real.log ((E.height : ℝ) + 1) :=
    div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
  have hfloor_le :
      (⌊Real.log ((2 ^ α : ℝ) / 4) / Real.log ((h : ℝ) + 1)⌋ : ℝ) ≤
        (⌊Real.log ((2 ^ α : ℝ) / 4) / Real.log ((E.height : ℝ) + 1)⌋ : ℝ) := by
    exact_mod_cast Int.floor_mono hquot_le
  exact (mul_le_mul_of_nonneg_left hfloor_le (by positivity)).trans h1

/-- Upper bound `z(strS α) ≤ 5 * 2 ^ α - 5` for `α ≥ 1` (`main.tex` line 1031). -/
theorem lzSize_strS_le {α : ℕ} (hα : 1 ≤ α) : lzSize (strS α) ≤ 5 * 2 ^ α - 5 :=
  (lzSize_le_append_right (strS α) (strT α)).trans (z_ST hα)

/-- **Final Theorem of Section 4.3** (`main.tex` lines 1137--1171):
For the family `S = strS α` with `n = |S| = 4 ^ α - 1` and any `h : ℕ → ℕ` with `h(n) ≥ 1`
for all `n ≥ 1`:
1. If `h(n) ∈ O(polylog n)`, then `\hat{z}_{h(n)}(S) / z(S) ∈ Ω(log n / log log n)`.
2. If `\hat{z}_{h(n)}(S) ∈ O(z(S))`, then `h(n) ∈ n^{Ω(1)}`. -/
theorem height_bounded_lz_bounds (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ n → 1 ≤ h n) :
    ((∃ (d : ℕ) (C : ℝ), ∃ N : ℕ,
        ∀ n ≥ N, (h n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ d) →
      ∃ c > (0 : ℝ), ∃ α₀ : ℕ, ∀ α ≥ α₀,
        c * (Real.log ((strS α).length : ℝ) / Real.log (Real.log ((strS α).length : ℝ))) ≤
          (zHat (h (strS α).length) (strS α) : ℝ) / (lzSize (strS α) : ℝ)) ∧
    ((∃ (β : ℝ), ∃ α₀ : ℕ,
        ∀ α ≥ α₀, (zHat (h (strS α).length) (strS α) : ℝ) ≤ β * (lzSize (strS α) : ℝ)) →
      ∃ δ > (0 : ℝ), ∃ α₀ : ℕ, ∀ α ≥ α₀,
        ((strS α).length : ℝ) ^ δ ≤ (h (strS α).length : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n_lt : ∀ α ≥ 3, Real.log ((strS α).length : ℝ) < 2 * (α : ℝ) * Real.log 2 := by
    intro α hα
    have hlen : (strS α).length = 4 ^ α - 1 := length_strS_eq_four_pow_sub_one α
    have hpos : (0 : ℝ) < ((strS α).length : ℝ) := by
      have : 4 ^ 3 ≤ 4 ^ α := Nat.pow_le_pow_right (by omega) hα
      rw [hlen]; exact_mod_cast (by omega : 0 < 4 ^ α - 1)
    have hlt_nat : (strS α).length < 2 ^ (2 * α) := by
      rw [hlen, Nat.pow_mul, show 2 ^ 2 = 4 from rfl]
      have : 1 ≤ 4 ^ α := Nat.one_le_pow α 4 (by omega)
      omega
    have hlt_r : ((strS α).length : ℝ) < (2 : ℝ) ^ (2 * α) := by exact_mod_cast hlt_nat
    have hlog := Real.log_lt_log hpos hlt_r
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlog_n_ge : ∀ α ≥ 3, ((α - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((strS α).length : ℝ) := by
    intro α hα
    have hlen : (strS α).length = 4 ^ α - 1 := length_strS_eq_four_pow_sub_one α
    have hge_nat : 2 ^ (α - 1) ≤ (strS α).length := by
      rw [hlen]
      have h1 : 2 ^ (α - 1) + 1 ≤ 4 ^ α := by
        have h2 : 2 ^ α ≤ 4 ^ α := Nat.pow_le_pow_left (by omega) α
        have h3 : 2 ^ (α - 1) * 2 = 2 ^ α := by
          conv_rhs => rw [show α = (α - 1) + 1 by omega, Nat.pow_succ]
        have h4 : 4 ≤ 2 ^ (α - 1) := by
          calc 4 = 2 ^ 2 := by ring
            _ ≤ 2 ^ (α - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    have hge_r : (2 : ℝ) ^ (α - 1) ≤ ((strS α).length : ℝ) := by exact_mod_cast hge_nat
    have hlog := Real.log_le_log (by positivity) hge_r
    rwa [Real.log_pow] at hlog
  have hlog_m4 : ∀ α ≥ 3,
      Real.log ((2 ^ α : ℝ) / 4) = ((α - 2 : ℕ) : ℝ) * Real.log 2 := by
    intro α hα
    have heq : ((2 ^ α : ℝ) / 4) = (2 : ℝ) ^ (α - 2) := by
      have hnat : 2 ^ α = 2 ^ (α - 2) * 4 := by
        conv_lhs => rw [show α = (α - 2) + 2 by omega, Nat.pow_add]
      have hcast : (2 ^ α : ℝ) = (2 : ℝ) ^ (α - 2) * 4 := by exact_mod_cast hnat
      linarith
    rw [heq, Real.log_pow]
  constructor
  · -- Part 1: `h(n) ∈ O(polylog n) → zHat(h(n), S) / z(S) ∈ Ω(log n / log log n)`.
    rintro ⟨d, C, N, hC⟩
    set C' := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    set M := max (2 * C') (max (Real.exp 2) ((24 * ((d : ℝ) + 1)) ^ 2))
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * C') (le_max_left _ _)
    set α₀ := max 4 (max (N + 1) (⌈M / Real.log 2⌉₊ + 2))
    refine ⟨1 / (1920 * ((d : ℝ) + 1)), by positivity, α₀, fun α hα => ?_⟩
    have hα3 : 3 ≤ α := by omega
    set n := (strS α).length
    have hn_len : n = 4 ^ α - 1 := length_strS_eq_four_pow_sub_one α
    have hn_ge_N : N ≤ n := by
      have h1 : α ≤ 2 ^ α := Nat.lt_two_pow_self.le
      have h2 : 2 ^ α ≤ 4 ^ α := Nat.pow_le_pow_left (by omega) α
      omega
    have hn_pos : 1 ≤ n := by
      have : 4 ^ 3 ≤ 4 ^ α := Nat.pow_le_pow_right (by omega) hα3
      omega
    have hhn_ge1 : 1 ≤ h n := hh n hn_pos
    set u := Real.log (n : ℝ)
    have hu_ge_M : M ≤ u := by
      have hge := hlog_n_ge α hα3
      have hceil : M / Real.log 2 ≤ ((α - 1 : ℕ) : ℝ) := by
        have h1 : M / Real.log 2 ≤ (⌈M / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈M / Real.log 2⌉₊ : ℝ) ≤ ((α - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : ⌈M / Real.log 2⌉₊ ≤ α - 1)
        exact h1.trans h2
      have hmul : M ≤ ((α - 1 : ℕ) : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hceil
      exact hmul.trans hge
    have hu_ge_2C : 2 * C' ≤ u := le_trans (le_max_left _ _) hu_ge_M
    have hu_ge_exp2 : Real.exp 2 ≤ u :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu_ge_M
    have hu_ge_sq : (24 * ((d : ℝ) + 1)) ^ 2 ≤ u :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu_ge_M
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 2) hu_ge_exp2
    have hlogu_ge2 : 2 ≤ Real.log u := by
      have := Real.log_le_log (Real.exp_pos 2) hu_ge_exp2
      rwa [Real.log_exp] at this
    have hlogu_pos : 0 < Real.log u := by linarith
    -- Upper bound `Real.log (h n + 1) ≤ (d + 1) * Real.log u`.
    have hhn_ub : (h n : ℝ) + 1 ≤ u ^ (d + 1) := by
      have h1 : (h n : ℝ) ≤ C * u ^ d := hC n hn_ge_N
      have h2 : (h n : ℝ) ≤ C' * u ^ d :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
      have h3 : (1 : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hhn_ge1
      calc
        (h n : ℝ) + 1 ≤ 2 * (h n : ℝ) := by linarith
        _ ≤ 2 * (C' * u ^ d) := by linarith
        _ = (2 * C') * u ^ d := by ring
        _ ≤ u * u ^ d := mul_le_mul_of_nonneg_right hu_ge_2C (by positivity)
        _ = u ^ (d + 1) := by rw [pow_succ']
    have hlog_hn_ub : Real.log ((h n : ℝ) + 1) ≤ ((d : ℝ) + 1) * Real.log u := by
      have h := Real.log_le_log (by positivity) hhn_ub
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hlog_hn_pos : 0 < Real.log ((h n : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < h n + 1))
    -- Lower bound `Real.log (2 ^ α / 4) ≥ u / 6`.
    have hlog_m4_lb : u / 6 ≤ Real.log ((2 ^ α : ℝ) / 4) := by
      rw [hlog_m4 α hα3]
      have hlt := hlog_n_lt α hα3
      have hα_ineq : (α : ℝ) ≤ 3 * ((α - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : α ≤ 3 * (α - 2))
      have h1 : (α : ℝ) * Real.log 2 ≤ 3 * (((α - 2 : ℕ) : ℝ) * Real.log 2) := by
        have := mul_le_mul_of_nonneg_right hα_ineq hlog2_pos.le
        linarith
      linarith
    set y := Real.log ((2 ^ α : ℝ) / 4) / Real.log ((h n : ℝ) + 1)
    have hy_lb : (1 / (6 * ((d : ℝ) + 1))) * (u / Real.log u) ≤ y := by
      have h1 : (u / 6) / (((d : ℝ) + 1) * Real.log u) ≤ y := by
        calc
          (u / 6) / (((d : ℝ) + 1) * Real.log u)
            ≤ (u / 6) / Real.log ((h n : ℝ) + 1) :=
              div_le_div_of_nonneg_left (by positivity) hlog_hn_pos hlog_hn_ub
          _ ≤ Real.log ((2 ^ α : ℝ) / 4) / Real.log ((h n : ℝ) + 1) :=
              div_le_div_of_nonneg_right hlog_m4_lb hlog_hn_pos.le
      have heq : (u / 6) / (((d : ℝ) + 1) * Real.log u) =
          (1 / (6 * ((d : ℝ) + 1))) * (u / Real.log u) := by
        field_simp
      linarith
    -- Elementary bound `Real.log u ≤ 2 * Real.sqrt u` gives `y ≥ 2`, so `⌊y⌋ ≥ y / 2`.
    have hlogu_le_sqrt : Real.log u ≤ 2 * Real.sqrt u := by
      have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
      have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
        conv_lhs => rw [← hsq, Real.log_pow]
        ring
      linarith
    have hsqrt_ge : 24 * ((d : ℝ) + 1) ≤ Real.sqrt u := by
      have h := Real.sqrt_le_sqrt hu_ge_sq
      rwa [Real.sqrt_sq (by positivity)] at h
    have hy_ge2 : 2 ≤ y := by
      have hfrac : 12 * ((d : ℝ) + 1) ≤ u / Real.log u := by
        rw [le_div_iff₀ hlogu_pos]
        have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
        have h1 : 12 * ((d : ℝ) + 1) * Real.log u ≤ 12 * ((d : ℝ) + 1) * (2 * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left hlogu_le_sqrt (by positivity)
        have h2 : 24 * ((d : ℝ) + 1) * Real.sqrt u ≤ Real.sqrt u * Real.sqrt u :=
          mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg u)
        linarith
      have h3 : (1 / (6 * ((d : ℝ) + 1))) * (12 * ((d : ℝ) + 1)) ≤
          (1 / (6 * ((d : ℝ) + 1))) * (u / Real.log u) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      have h4 : (1 / (6 * ((d : ℝ) + 1))) * (12 * ((d : ℝ) + 1)) = 2 := by
        field_simp; ring
      linarith
    have hfloor_ge : y / 2 ≤ (⌊y⌋ : ℝ) := by
      have := Int.sub_one_lt_floor y
      linarith
    have hzHat_lb := zHat_strS_lower_bound (h := h n) hα3 hhn_ge1
    have hz_ub : (lzSize (strS α) : ℝ) ≤ 5 * (2 ^ α : ℝ) := by
      have h := lzSize_strS_le (α := α) (by omega)
      have hnat : lzSize (strS α) ≤ 5 * 2 ^ α := by omega
      exact_mod_cast hnat
    have hz_pos : (0 : ℝ) < (lzSize (strS α) : ℝ) := by
      exact_mod_cast lzSize_pos (List.ne_nil_of_length_pos (by omega : 0 < (strS α).length))
    rw [le_div_iff₀ hz_pos]
    have hm_pos : (0 : ℝ) < (2 ^ α : ℝ) := by positivity
    calc
      1 / (1920 * ((d : ℝ) + 1)) * (u / Real.log u) * (lzSize (strS α) : ℝ)
        ≤ 1 / (1920 * ((d : ℝ) + 1)) * (u / Real.log u) * (5 * (2 ^ α : ℝ)) :=
          mul_le_mul_of_nonneg_left hz_ub (by positivity)
      _ = ((2 ^ α : ℝ) / 32) * (((1 / (6 * ((d : ℝ) + 1))) * (u / Real.log u)) / 2) := by
          field_simp; ring
      _ ≤ ((2 ^ α : ℝ) / 32) * (y / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ((2 ^ α : ℝ) / 32) * (⌊y⌋ : ℝ) :=
          mul_le_mul_of_nonneg_left hfloor_ge (by positivity)
      _ ≤ (zHat (h n) (strS α) : ℝ) := hzHat_lb
  · -- Part 2: `zHat(h(n), S) ∈ O(z(S)) → h(n) ∈ n^{Ω(1)}`.
    rintro ⟨β, α₁, hβ⟩
    set β' := max β 1
    have hβ'_pos : 0 < β' := lt_of_lt_of_le zero_lt_one (le_max_right β 1)
    set K := 160 * β' + 1
    have hK_pos : 0 < K := by positivity
    set α₀ := max (max α₁ 3) (⌈2 * K⌉₊ + 5)
    refine ⟨1 / (4 * K), by positivity, α₀, fun α hα => ?_⟩
    have hα3 : 3 ≤ α := by omega
    have hα1 : α₁ ≤ α := by omega
    set n := (strS α).length
    have hn_len : n = 4 ^ α - 1 := length_strS_eq_four_pow_sub_one α
    have hn_pos : 1 ≤ n := by
      have : 4 ^ 3 ≤ 4 ^ α := Nat.pow_le_pow_right (by omega) hα3
      omega
    have hhn_ge1 : 1 ≤ h n := hh n hn_pos
    have hz_ub : (lzSize (strS α) : ℝ) ≤ 5 * (2 ^ α : ℝ) := by
      have h := lzSize_strS_le (α := α) (by omega)
      have hnat : lzSize (strS α) ≤ 5 * 2 ^ α := by omega
      exact_mod_cast hnat
    have hzHat_ub : (zHat (h n) (strS α) : ℝ) ≤ 5 * β' * (2 ^ α : ℝ) := by
      calc
        (zHat (h n) (strS α) : ℝ) ≤ β * (lzSize (strS α) : ℝ) := hβ α hα1
        _ ≤ β' * (lzSize (strS α) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left β 1) (Nat.cast_nonneg _)
        _ ≤ β' * (5 * (2 ^ α : ℝ)) := mul_le_mul_of_nonneg_left hz_ub hβ'_pos.le
        _ = 5 * β' * (2 ^ α : ℝ) := by ring
    have hzHat_lb := zHat_strS_lower_bound (h := h n) hα3 hhn_ge1
    set y := Real.log ((2 ^ α : ℝ) / 4) / Real.log ((h n : ℝ) + 1)
    have hfloor_ub : (⌊y⌋ : ℝ) ≤ 160 * β' := by
      have hcomb : ((2 ^ α : ℝ) / 32) * (⌊y⌋ : ℝ) ≤ 5 * β' * (2 ^ α : ℝ) :=
        hzHat_lb.trans hzHat_ub
      have hm_pos : (0 : ℝ) < (2 ^ α : ℝ) := by positivity
      nlinarith
    have hy_lt : y < K := by
      have := Int.sub_one_lt_floor y
      linarith
    have hlog_hn1_pos : 0 < Real.log ((h n : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < h n + 1))
    have hlog_m4_lt : Real.log ((2 ^ α : ℝ) / 4) < K * Real.log ((h n : ℝ) + 1) :=
      (div_lt_iff₀ hlog_hn1_pos).mp hy_lt
    have hlog_hn1_le : Real.log ((h n : ℝ) + 1) ≤ Real.log (h n : ℝ) + Real.log 2 := by
      have h1 : (h n : ℝ) + 1 ≤ 2 * (h n : ℝ) := by
        have : (1 : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hhn_ge1
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      linarith
    have hα_ge : 2 * K + 4 ≤ (α : ℝ) := by
      have h1 : 2 * K ≤ (⌈2 * K⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈2 * K⌉₊ : ℝ) + 4 ≤ (α : ℝ) := by
        exact_mod_cast (by omega : ⌈2 * K⌉₊ + 4 ≤ α)
      linarith
    have hlog_rpow : (1 / (4 * K)) * Real.log (n : ℝ) ≤ Real.log (h n : ℝ) := by
      have h1 : Real.log ((2 ^ α : ℝ) / 4) = ((α - 2 : ℕ) : ℝ) * Real.log 2 := hlog_m4 α hα3
      have hα2 : ((α - 2 : ℕ) : ℝ) = (α : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ α)]; simp
      have h2 : ((α : ℝ) - 2) * Real.log 2 < K * (Real.log (h n : ℝ) + Real.log 2) := by
        have h3 := mul_le_mul_of_nonneg_left hlog_hn1_le hK_pos.le
        rw [h1, hα2] at hlog_m4_lt
        linarith
      have h3 : (α : ℝ) / 2 * Real.log 2 ≤ ((α : ℝ) - 2 - K) * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ hlog2_pos.le
        linarith
      have h4 : (α : ℝ) / 2 * Real.log 2 < K * Real.log (h n : ℝ) := by linarith
      have h5 : Real.log (n : ℝ) < 2 * (α : ℝ) * Real.log 2 := hlog_n_lt α hα3
      have h6 : Real.log (n : ℝ) ≤ 4 * K * Real.log (h n : ℝ) := by linarith
      have h7 : (1 / (4 * K)) * Real.log (n : ℝ) ≤
          (1 / (4 * K)) * (4 * K * Real.log (h n : ℝ)) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      have h8 : (1 / (4 * K)) * (4 * K * Real.log (h n : ℝ)) = Real.log (h n : ℝ) := by
        field_simp
      linarith
    have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hhn_r_pos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast hhn_ge1
    rw [Real.rpow_def_of_pos hn_r_pos]
    calc
      Real.exp (Real.log (n : ℝ) * (1 / (4 * K)))
        = Real.exp ((1 / (4 * K)) * Real.log (n : ℝ)) := by rw [mul_comm]
      _ ≤ Real.exp (Real.log (h n : ℝ)) := Real.exp_le_exp.mpr hlog_rpow
      _ = (h n : ℝ) := Real.exp_log hhn_r_pos

end HeightBoundedMain

/-! ## Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate `IncreasingTree` witness on `4` vertices (`height = 2`, `cost = 4`). -/
theorem witness_increasingTree_nondegenerate :
    ∃ T : IncreasingTree 4, T.height = 2 ∧ T.cost = 4 := by
  let T : IncreasingTree 4 := {
    hn := by omega
    parent := fun i =>
      match i.val with
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨0, by omega⟩
      | 2 => ⟨1, by omega⟩
      | _ => ⟨1, by omega⟩
    parent_zero := rfl
    parent_lt := fun i hi => by
      fin_cases i <;> simp_all
  }
  refine ⟨T, ?_, ?_⟩
  · have hd0 : T.depth (0 : Fin 4) = 0 := T.depth_zero
    have hd1 : T.depth (1 : Fin 4) = 1 := by
      rw [T.depth_of_pos (by decide)]; exact congrArg (· + 1) hd0
    have hd2 : T.depth (2 : Fin 4) = 2 := by
      rw [T.depth_of_pos (by decide)]; exact congrArg (· + 1) hd1
    have hd3 : T.depth (3 : Fin 4) = 2 := by
      rw [T.depth_of_pos (by decide)]; exact congrArg (· + 1) hd1
    apply le_antisymm
    · rw [IncreasingTree.height_le_iff]
      intro i
      fin_cases i
      · exact hd0.le.trans (by decide)
      · exact hd1.le.trans (by decide)
      · exact hd2.le
      · exact hd3.le
    · exact hd2 ▸ T.depth_le_height (2 : Fin 4)
  · rw [T.cost_eq, Fin.sum_univ_four]
    rfl

/-- Concrete non-degenerate `CollageSystem` witness for `strS 3` (length `63`) with positive size
bounded by `5 * lzSize (strS 3)`. -/
theorem witness_collageSystem_strS3 :
    ∃ C : CollageSystem (SensAlpha (2 ^ 3)),
      C.output = strS 3 ∧ 2 ≤ C.size ∧ C.size ≤ 5 * lzSize (strS 3) := by
  have hS_ne : strS 3 ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [length_strS_eq_four_pow_sub_one]
    decide
  obtain ⟨C, hsz, hout⟩ := exists_collageSystem_of_ne_nil hS_ne
  refine ⟨C, hout, ?_, ?_⟩
  · have hδ : 2 ≤ substringComplexity (strS 3) := by
      have h1 := div_le_substringComplexity (strS 3) (k := 1) le_rfl
      have h2 : (2 : ℝ) ≤ (distinctSubstringsCount (strS 3) 1 : ℝ) := by
        rw [distinctSubstringsCount_eq_card]
        have hlen : (strS 3).length = 63 := by rw [length_strS_eq_four_pow_sub_one]; decide
        have ha_mem : [SensAlpha.a ⟨0, by decide⟩] ∈ substringsOfLength (strS 3) 1 := by
          rw [mem_substringsOfLength_iff le_rfl]
          refine ⟨rfl, ?_⟩
          have h0 : (strS 3)[0]'(by omega) = SensAlpha.a ⟨0, by decide⟩ := by
            rw [getElem_strS_eq_blockR]
            simp only [Nat.zero_div, Nat.zero_add, Nat.zero_mod]
            rw [getElem_blockR_lt (by decide)]
            simp
          have hdrop : (strS 3).drop 0 = SensAlpha.a ⟨0, by decide⟩ :: (strS 3).drop 1 := by
            rw [List.drop_eq_getElem_cons (by omega), h0]
          exact ⟨[], (strS 3).drop 1, by simpa using hdrop.symm⟩
        have hb_mem : [SensAlpha.b] ∈ substringsOfLength (strS 3) 1 := by
          rw [mem_substringsOfLength_iff le_rfl]
          refine ⟨rfl, ?_⟩
          have h1' : (strS 3)[1]'(by omega) = SensAlpha.b := by
            rw [getElem_strS_eq_blockR]
            have hdiv : 1 / (2 ^ 3 + 1) = 0 := by decide
            have hmod : 1 % (2 ^ 3 + 1) = 1 := by decide
            have hget : (blockR 3 (1 / (2 ^ 3 + 1) + 1))[1 % (2 ^ 3 + 1)]'(by
                rw [length_blockR]; decide) =
                (blockR 3 1)[1]'(by rw [length_blockR]; decide) := by simp only [hdiv, hmod]
            rw [hget, getElem_blockR_lt (by decide)]
            have hrev1 : bitRev 3 1 = 4 := by
              simpa using bitRev_one (k := 3) (by omega)
            simp [hrev1]
          have hsplit : (strS 3).take 1 ++ (SensAlpha.b :: (strS 3).drop 2) = strS 3 := by
            rw [← h1', ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
          exact ⟨(strS 3).take 1, (strS 3).drop 2, by simpa [List.append_assoc] using hsplit⟩
        have hpair : ({[SensAlpha.a ⟨0, by decide⟩], [SensAlpha.b]} :
            Finset (List (SensAlpha (2 ^ 3)))) ⊆ substringsOfLength (strS 3) 1 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard : 2 ≤ (substringsOfLength (strS 3) 1).card := by
          calc 2 = ({[SensAlpha.a ⟨0, by decide⟩], [SensAlpha.b]} :
                Finset (List (SensAlpha (2 ^ 3)))).card := by
                rw [Finset.card_pair]; simp
            _ ≤ (substringsOfLength (strS 3) 1).card := Finset.card_le_card hpair
        exact_mod_cast hcard
      simpa using h2.trans (by simpa using h1)
    have hδc := substringComplexity_le_collageSize (strS 3)
    have hnat : (2 : ℝ) ≤ (collageSize (strS 3) : ℝ) := hδ.trans hδc
    rw [hsz]
    exact_mod_cast hnat
  · rw [hsz]
    exact collageSize_le_five_mul_lzSize (strS 3)

/-- Concrete non-degenerate `LZLikeEncoding` witness on `strS 3` (length `63`) with
`1 ≤ E.height` and `E.size ≤ 35`. -/
theorem witness_lzLikeEncoding_strS3 :
    ∃ E : LZLikeEncoding (strS 3), 1 ≤ E.height ∧ E.size ≤ 35 := by
  obtain ⟨E, hE⟩ := exists_lzLikeEncoding_of_isLZLike (isLZLike_lzParse (strS 3))
  refine ⟨E, one_le_height_strS (by omega) E, ?_⟩
  rw [E.size_eq, hE, ← lzSize_eq_length_lzParse]
  have h := lzSize_strS_le (α := 3) (by omega)
  omega

end NonVacuityWitnesses

end Papers.arxiv_2608_03351
