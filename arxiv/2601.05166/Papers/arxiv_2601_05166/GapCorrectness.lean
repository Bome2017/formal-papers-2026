module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05166.GapReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness of the Gap Amplification Reduction (`eq:gap-yes`, Claims A & B, `eq:gap-no`)

Proves the yes- and no-instance correctness of `gapReduction` from Section 4 (`thm:gap-hard`) of
Michal Opler, "Inapproximability of Counting Permutation Patterns" (`arXiv:2601.05166`,
`main.tex` lines 523–558).

## Main results

* `gapReduction_yes`: `p ∈ LPPM → gapReduction ε hε0 hε1 p ∈ (GapSPPM ε hε1).yes` (`eq:gap-yes`).
* `gapReduction_no`: `p ∉ LPPM → gapReduction ε hε0 hε1 p ∈ (GapSPPM ε hε1).no` (Claims A & B and
  `eq:gap-no`).
-/

public section

namespace Papers.arxiv_2601_05166

/-! ### Correctness on yes- and no-instances (`eq:gap-yes`, Claims A & B, `eq:gap-no`) -/

/-- Order-preservation helper for `inflateLeftmost` comparing inside vs outside the block. -/
private theorem inflateLeftmost_lt_mixed {σ β : FinPerm} (hσ : 0 < σ.len) (hβ : 0 < β.len)
    {r s : ℕ} (hr : r < β.len) (hs1 : β.len ≤ s) (hs2 : s < β.len + (σ.len - 1)) :
    ((inflateLeftmost σ β hσ hβ).perm ⟨r, by rw [inflateLeftmost_len]; omega⟩ <
      (inflateLeftmost σ β hσ hβ).perm ⟨s, by rw [inflateLeftmost_len]; exact hs2⟩ ↔
      σ.perm ⟨0, hσ⟩ < σ.perm ⟨s - β.len + 1, by omega⟩) ∧
    ((inflateLeftmost σ β hσ hβ).perm ⟨s, by rw [inflateLeftmost_len]; exact hs2⟩ <
      (inflateLeftmost σ β hσ hβ).perm ⟨r, by rw [inflateLeftmost_len]; omega⟩ ↔
      σ.perm ⟨s - β.len + 1, by omega⟩ < σ.perm ⟨0, hσ⟩) := by
  have hne : (σ.perm ⟨s - β.len + 1, by omega⟩).val ≠ (σ.perm ⟨0, hσ⟩).val := fun h => by
    have h1 := congrArg Fin.val (σ.perm.injective (Fin.ext h)); dsimp at h1; omega
  have hb := (β.perm ⟨r, hr⟩).isLt
  simp only [Fin.lt_def]
  rw [inflateLeftmost_apply_lt σ β hσ hβ hr, inflateLeftmost_apply_ge σ β hσ hβ hs1 hs2]
  dsimp only
  constructor <;> (split_ifs <;> omega)

/-- Order-preservation helper for `inflateLeftmost` comparing two indices outside the block. -/
private theorem inflateLeftmost_lt_outside {σ β : FinPerm} (hσ : 0 < σ.len) (hβ : 0 < β.len)
    {s₁ s₂ : ℕ} (hs₁1 : β.len ≤ s₁) (hs₁2 : s₁ < β.len + (σ.len - 1))
    (hs₂1 : β.len ≤ s₂) (hs₂2 : s₂ < β.len + (σ.len - 1)) :
    (inflateLeftmost σ β hσ hβ).perm ⟨s₁, by rw [inflateLeftmost_len]; exact hs₁2⟩ <
      (inflateLeftmost σ β hσ hβ).perm ⟨s₂, by rw [inflateLeftmost_len]; exact hs₂2⟩ ↔
      σ.perm ⟨s₁ - β.len + 1, by omega⟩ < σ.perm ⟨s₂ - β.len + 1, by omega⟩ := by
  have hne₁ : (σ.perm ⟨s₁ - β.len + 1, by omega⟩).val ≠ (σ.perm ⟨0, hσ⟩).val := fun h => by
    have h1 := congrArg Fin.val (σ.perm.injective (Fin.ext h)); dsimp at h1; omega
  have hne₂ : (σ.perm ⟨s₂ - β.len + 1, by omega⟩).val ≠ (σ.perm ⟨0, hσ⟩).val := fun h => by
    have h1 := congrArg Fin.val (σ.perm.injective (Fin.ext h)); dsimp at h1; omega
  simp only [Fin.lt_def]
  rw [inflateLeftmost_apply_ge σ β hσ hβ hs₁1 hs₁2, inflateLeftmost_apply_ge σ β hσ hβ hs₂1 hs₂2]
  dsimp only
  split_ifs <;> omega

/-- **Yes-instance correctness (`eq:gap-yes`, `main.tex` lines 523–536)**: if `p ∈ LPPM`, then
`gapReduction ε hε0 hε1 p ∈ (GapSPPM ε hε1).yes`. -/
theorem gapReduction_yes {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {p : PermPair}
    (hp : p ∈ LPPM) : gapReduction ε hε0 hε1 p ∈ (GapSPPM ε hε1).yes := by
  by_cases hsmall : p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len
  · rw [gapReduction_of_small hε0 hε1 hsmall]
    have hchk : checkLPPMOfMask p (2 ^ p.text.len) = true :=
      (checkLPPMOfMask_two_pow_iff p).mpr hp
    simp only [hchk, ↓reduceIte]
    exact gapTrivialYes_mem_yes hε0 hε1
  · obtain ⟨e, hk, hn, h0⟩ := hp
    set α := gapAlpha ε
    set k := p.pattern.len
    set n := p.text.len
    have hα : 5 ≤ α := gapAlpha_ge_five hε0 hε1
    have hαk : 0 < α * k := by nlinarith
    have hna : 0 < n ^ α := Nat.pow_pos hn
    have hM2 : 2 ≤ gapThreshold ε k := gapThreshold_ge_two hε0 hε1 hk
    have hn2 : 2 ≤ n := by omega
    set π' := inflateLeftmost p.pattern (increasingPerm (α * k)) hk
      (by rw [increasingPerm_len]; exact hαk)
    set τ' := inflateLeftmost p.text (layeredPerm (α * k) (n ^ α)) hn
      (by rw [layeredPerm_len]; exact Nat.mul_pos hαk hna)
    have hred_eq : gapReduction ε hε0 hε1 p = ⟨π', τ'⟩ :=
      gapReduction_of_large hε0 hε1 hsmall hk hn _ _
    have hπ'_len : π'.len = α * k + (k - 1) := by
      dsimp only [π']; rw [inflateLeftmost_len, increasingPerm_len]
    have hτ'_len : τ'.len = α * k * n ^ α + (n - 1) := by
      dsimp only [τ']; rw [inflateLeftmost_len, layeredPerm_len]
    -- Every choice `c : Fin (α * k) → Fin (n ^ α)` yields a distinct embedding of `π'` into `τ'`.
    have he_pos : ∀ r (hr : r < k - 1), 1 ≤ (e.toFun ⟨r + 1, by omega⟩).val := fun r hr => by
      have hlt : (⟨0, hk⟩ : Fin k) < ⟨r + 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
      have hm := e.strictMono hlt
      rw [h0] at hm
      exact hm
    let mkEmb (c : Fin (α * k) → Fin (n ^ α)) : PatternEmbedding π'.perm τ'.perm :=
      { toFun := fun i =>
          if hi : i.val < α * k then
            ⟨i.val * n ^ α + (c ⟨i.val, hi⟩).val, by
              rw [hτ'_len]
              have hc := (c ⟨i.val, hi⟩).isLt
              have h1 : (i.val + 1) * n ^ α ≤ α * k * n ^ α := Nat.mul_le_mul_right _ hi
              have h2 : i.val * n ^ α + n ^ α = (i.val + 1) * n ^ α := by ring
              omega⟩
          else
            ⟨α * k * n ^ α + ((e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩).val - 1),
              by
                rw [hτ'_len]
                have hlt := (e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩).isLt
                have hge := he_pos (i.val - α * k) (by rw [hπ'_len] at i; omega)
                omega⟩
        strictMono := fun i j hij => by
          have hlt : i.val < j.val := hij
          change (if hi : i.val < α * k then _ else _ : Fin τ'.len) <
            (if hj : j.val < α * k then _ else _ : Fin τ'.len)
          rw [Fin.lt_def]
          split_ifs with hi hj
          · dsimp only
            have hc := (c ⟨i.val, hi⟩).isLt
            have h1 : (i.val + 1) * n ^ α ≤ j.val * n ^ α := Nat.mul_le_mul_right _ hlt
            have h2 : i.val * n ^ α + n ^ α = (i.val + 1) * n ^ α := by ring
            omega
          · dsimp only
            have hc := (c ⟨i.val, hi⟩).isLt
            have h1 : (i.val + 1) * n ^ α ≤ α * k * n ^ α := Nat.mul_le_mul_right _ hi
            have h2 : i.val * n ^ α + n ^ α = (i.val + 1) * n ^ α := by ring
            omega
          · omega
          · dsimp only
            have hri : i.val - α * k + 1 < j.val - α * k + 1 := by omega
            have hem := e.strictMono (show (⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩ :
                Fin k) < ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩ from hri)
            have hge := he_pos (i.val - α * k) (by rw [hπ'_len] at i; omega)
            have : (e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩).val <
                (e.toFun ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩).val := hem
            omega
        preservesOrder := fun i j => by
          by_cases hi : i.val < α * k <;> by_cases hj : j.val < α * k
          · have hpi := inflateLeftmost_apply_lt p.pattern (increasingPerm (α * k)) hk
              (by rw [increasingPerm_len]; exact hαk) (r := i.val) (by simpa using hi)
            have hpj := inflateLeftmost_apply_lt p.pattern (increasingPerm (α * k)) hk
              (by rw [increasingPerm_len]; exact hαk) (r := j.val) (by simpa using hj)
            have hi_blk : i.val * n ^ α + (c ⟨i.val, hi⟩).val < α * k * n ^ α := by
              have hc := (c ⟨i.val, hi⟩).isLt
              have h1 : (i.val + 1) * n ^ α ≤ α * k * n ^ α := Nat.mul_le_mul_right _ hi
              have h2 : i.val * n ^ α + n ^ α = (i.val + 1) * n ^ α := by ring
              omega
            have hj_blk : j.val * n ^ α + (c ⟨j.val, hj⟩).val < α * k * n ^ α := by
              have hc := (c ⟨j.val, hj⟩).isLt
              have h1 : (j.val + 1) * n ^ α ≤ α * k * n ^ α := Nat.mul_le_mul_right _ hj
              have h2 : j.val * n ^ α + n ^ α = (j.val + 1) * n ^ α := by ring
              omega
            have hti := inflateLeftmost_apply_lt p.text (layeredPerm (α * k) (n ^ α)) hn
              (by rw [layeredPerm_len]; exact Nat.mul_pos hαk hna)
              (r := i.val * n ^ α + (c ⟨i.val, hi⟩).val) (by simpa using hi_blk)
            have htj := inflateLeftmost_apply_lt p.text (layeredPerm (α * k) (n ^ α)) hn
              (by rw [layeredPerm_len]; exact Nat.mul_pos hαk hna)
              (r := j.val * n ^ α + (c ⟨j.val, hj⟩).val) (by simpa using hj_blk)
            have hli : ((layeredPerm (α * k) (n ^ α)).perm
                ⟨i.val * n ^ α + (c ⟨i.val, hi⟩).val, by simpa using hi_blk⟩).val =
                i.val * n ^ α + (n ^ α - 1 - (c ⟨i.val, hi⟩).val) := by
              rw [layeredPerm_apply hna]
              have hc := (c ⟨i.val, hi⟩).isLt
              have hd : (i.val * n ^ α + (c ⟨i.val, hi⟩).val) / n ^ α = i.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hna, Nat.div_eq_of_lt hc, Nat.zero_add]
              have hm : (i.val * n ^ α + (c ⟨i.val, hi⟩).val) % n ^ α = (c ⟨i.val, hi⟩).val := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
              rw [hd, hm]
            have hlj : ((layeredPerm (α * k) (n ^ α)).perm
                ⟨j.val * n ^ α + (c ⟨j.val, hj⟩).val, by simpa using hj_blk⟩).val =
                j.val * n ^ α + (n ^ α - 1 - (c ⟨j.val, hj⟩).val) := by
              rw [layeredPerm_apply hna]
              have hc := (c ⟨j.val, hj⟩).isLt
              have hd : (j.val * n ^ α + (c ⟨j.val, hj⟩).val) / n ^ α = j.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hna, Nat.div_eq_of_lt hc, Nat.zero_add]
              have hm : (j.val * n ^ α + (c ⟨j.val, hj⟩).val) % n ^ α = (c ⟨j.val, hj⟩).val := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
              rw [hd, hm]
            simp only [Fin.lt_def, hi, hj, ↓reduceDIte]
            change (π'.perm ⟨i.val, i.isLt⟩).val < (π'.perm ⟨j.val, j.isLt⟩).val ↔
              (τ'.perm ⟨i.val * n ^ α + (c ⟨i.val, hi⟩).val, _⟩).val <
              (τ'.perm ⟨j.val * n ^ α + (c ⟨j.val, hj⟩).val, _⟩).val
            rw [hpi, hpj, increasingPerm_apply, increasingPerm_apply, hti, htj, hli, hlj]
            dsimp only
            have hci := (c ⟨i.val, hi⟩).isLt; have hcj := (c ⟨j.val, hj⟩).isLt
            constructor <;> intro h
            · have h1 : (i.val + 1) * n ^ α ≤ j.val * n ^ α := Nat.mul_le_mul_right _ (by omega)
              have h2 : i.val * n ^ α + n ^ α = (i.val + 1) * n ^ α := by ring
              omega
            · by_contra hge
              have hle : j.val ≤ i.val := by omega
              rcases lt_or_eq_of_le hle with hlt' | heq'
              · have h1 : (j.val + 1) * n ^ α ≤ i.val * n ^ α := Nat.mul_le_mul_right _ hlt'
                have h2 : j.val * n ^ α + n ^ α = (j.val + 1) * n ^ α := by ring
                omega
              · have hceq : (c ⟨i.val, hi⟩).val = (c ⟨j.val, hj⟩).val :=
                  congrArg Fin.val (congrArg c (Fin.ext heq'.symm))
                have hmul : j.val * n ^ α = i.val * n ^ α := congrArg (· * n ^ α) heq'
                omega
          · simp only [hi, hj, ↓reduceDIte]
            have hmixP := (inflateLeftmost_lt_mixed hk (by rw [increasingPerm_len]; exact hαk)
              (r := i.val) (s := j.val) (by simpa using hi) (by simpa using Nat.le_of_not_lt hj)
              (by simpa [hπ'_len] using j.isLt)).1
            have hi_blk : i.val * n ^ α + (c ⟨i.val, hi⟩).val < α * k * n ^ α := by
              have hc := (c ⟨i.val, hi⟩).isLt
              have h1 : (i.val + 1) * n ^ α ≤ α * k * n ^ α := Nat.mul_le_mul_right _ hi
              have h2 : i.val * n ^ α + n ^ α = (i.val + 1) * n ^ α := by ring
              omega
            have hj_ge := he_pos (j.val - α * k) (by rw [hπ'_len] at j; omega)
            have hj_lt := (e.toFun ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩).isLt
            have hmixT := (inflateLeftmost_lt_mixed hn
              (by rw [layeredPerm_len]; exact Nat.mul_pos hαk hna)
              (r := i.val * n ^ α + (c ⟨i.val, hi⟩).val)
              (s := α * k * n ^ α +
                ((e.toFun ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩).val - 1))
              (by simpa using hi_blk) (by simp) (by simp; omega)).1
            have heq_idx : (⟨α * k * n ^ α +
                ((e.toFun ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩).val - 1) -
                (layeredPerm (α * k) (n ^ α)).len + 1, by simp; omega⟩ : Fin n) =
                e.toFun ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩ := by
              ext; simp only [layeredPerm_len]; omega
            rw [heq_idx] at hmixT
            have heq_p : (⟨j.val - (increasingPerm (α * k)).len + 1,
                by simp; rw [hπ'_len] at j; omega⟩ :
                Fin k) = ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩ := by ext; simp
            rw [heq_p] at hmixP
            have hpres := e.preservesOrder ⟨0, hk⟩ ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩
            rw [h0] at hpres
            exact (hmixP.trans hpres).trans hmixT.symm
          · simp only [hi, hj, ↓reduceDIte]
            have hmixP := (inflateLeftmost_lt_mixed hk (by rw [increasingPerm_len]; exact hαk)
              (r := j.val) (s := i.val) (by simpa using hj) (by simpa using Nat.le_of_not_lt hi)
              (by simpa [hπ'_len] using i.isLt)).2
            have hj_blk : j.val * n ^ α + (c ⟨j.val, hj⟩).val < α * k * n ^ α := by
              have hc := (c ⟨j.val, hj⟩).isLt
              have h1 : (j.val + 1) * n ^ α ≤ α * k * n ^ α := Nat.mul_le_mul_right _ hj
              have h2 : j.val * n ^ α + n ^ α = (j.val + 1) * n ^ α := by ring
              omega
            have hi_ge := he_pos (i.val - α * k) (by rw [hπ'_len] at i; omega)
            have hi_lt := (e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩).isLt
            have hmixT := (inflateLeftmost_lt_mixed hn
              (by rw [layeredPerm_len]; exact Nat.mul_pos hαk hna)
              (r := j.val * n ^ α + (c ⟨j.val, hj⟩).val)
              (s := α * k * n ^ α +
                ((e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩).val - 1))
              (by simpa using hj_blk) (by simp) (by simp; omega)).2
            have heq_idx : (⟨α * k * n ^ α +
                ((e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩).val - 1) -
                (layeredPerm (α * k) (n ^ α)).len + 1, by simp; omega⟩ : Fin n) =
                e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩ := by
              ext; simp only [layeredPerm_len]; omega
            rw [heq_idx] at hmixT
            have heq_p : (⟨i.val - (increasingPerm (α * k)).len + 1,
                by simp; rw [hπ'_len] at i; omega⟩ :
                Fin k) = ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩ := by ext; simp
            rw [heq_p] at hmixP
            have hpres := e.preservesOrder ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩ ⟨0, hk⟩
            rw [h0] at hpres
            exact (hmixP.trans hpres).trans hmixT.symm
          · simp only [hi, hj, ↓reduceDIte]
            have houtP := inflateLeftmost_lt_outside hk (by rw [increasingPerm_len]; exact hαk)
              (s₁ := i.val) (s₂ := j.val)
              (by simpa using Nat.le_of_not_lt hi) (by simpa [hπ'_len] using i.isLt)
              (by simpa using Nat.le_of_not_lt hj) (by simpa [hπ'_len] using j.isLt)
            have hi_ge := he_pos (i.val - α * k) (by rw [hπ'_len] at i; omega)
            have hi_lt := (e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩).isLt
            have hj_ge := he_pos (j.val - α * k) (by rw [hπ'_len] at j; omega)
            have hj_lt := (e.toFun ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩).isLt
            have houtT := inflateLeftmost_lt_outside hn
              (by rw [layeredPerm_len]; exact Nat.mul_pos hαk hna)
              (s₁ := α * k * n ^ α +
                ((e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩).val - 1))
              (s₂ := α * k * n ^ α +
                ((e.toFun ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩).val - 1))
              (by simp) (by simp; omega) (by simp) (by simp; omega)
            have heqi : (⟨α * k * n ^ α +
                ((e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩).val - 1) -
                (layeredPerm (α * k) (n ^ α)).len + 1, by simp; omega⟩ : Fin n) =
                e.toFun ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩ := by
              ext; simp only [layeredPerm_len]; omega
            have heqj : (⟨α * k * n ^ α +
                ((e.toFun ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩).val - 1) -
                (layeredPerm (α * k) (n ^ α)).len + 1, by simp; omega⟩ : Fin n) =
                e.toFun ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩ := by
              ext; simp only [layeredPerm_len]; omega
            rw [heqi, heqj] at houtT
            have hpi' : (⟨i.val - (increasingPerm (α * k)).len + 1,
                by simp; rw [hπ'_len] at i; omega⟩ : Fin k) =
                ⟨i.val - α * k + 1, by rw [hπ'_len] at i; omega⟩ := by ext; simp
            have hpj' : (⟨j.val - (increasingPerm (α * k)).len + 1,
                by simp; rw [hπ'_len] at j; omega⟩ : Fin k) =
                ⟨j.val - α * k + 1, by rw [hπ'_len] at j; omega⟩ := by ext; simp
            rw [hpi', hpj'] at houtP
            exact (houtP.trans (e.preservesOrder _ _)).trans houtT.symm }
    have hmk_inj : Function.Injective mkEmb := by
      intro c₁ c₂ h
      funext r
      have hv := congrArg (fun f : PatternEmbedding π'.perm τ'.perm =>
        (f.toFun ⟨r.val, by rw [hπ'_len]; have := r.isLt; omega⟩).val) h
      dsimp only [mkEmb] at hv
      simp only [r.isLt, ↓reduceDIte] at hv
      have hreq : (⟨r.val, r.isLt⟩ : Fin (α * k)) = r := Fin.ext rfl
      rw [hreq] at hv
      exact Fin.ext (by omega)
    have hcnt_ge : (n ^ α) ^ (α * k) ≤ patternCount π'.perm τ'.perm := by
      have hc := Fintype.card_le_of_injective mkEmb hmk_inj
      rw [patternCount_eq_card]
      simpa [Fintype.card_fun, Fintype.card_fin] using hc
    -- Apply `eq:gap-yes` (`main.tex` lines 529–534).
    have hineq := gap_ineq_k_and_n hε0 hε1 hsmall
    rw [mem_GapSPPM_yes]
    refine ⟨?_, ?_, ?_⟩
    · have : 2 ≤ n ^ α := by
        calc 2 ≤ n := hn2
          _ = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ α := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : n ^ α ≤ (gapReduction ε hε0 hε1 p).text.len := hineq.1
      omega
    · rw [hred_eq]; dsimp only; rw [hπ'_len]; omega
    · rw [hred_eq, patternCountPair_eq]
      dsimp only
      set k' := π'.len
      set n' := τ'.len
      have hn'_eq : (gapReduction ε hε0 hε1 p).textLen = n' := by
        rw [hred_eq]; rfl
      have hlow_n' : n ^ α ≤ n' := hn'_eq ▸ hineq.1
      have hup_n' : (n' : ℝ) ≤ (n : ℝ) ^ (ε / (2 * (α : ℝ))) * (n : ℝ) ^ α := hn'_eq ▸ hineq.2.2.2
      have hn'_ge2 : 2 ≤ n' := by
        have : n ≤ n ^ α := by
          calc n = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ α := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hn'_ge1 : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (show 1 ≤ n' by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (show 0 < α by omega)
      have h1 : (n' : ℝ) / (n : ℝ) ^ (ε / (2 * (α : ℝ))) ≤ (n : ℝ) ^ α := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h2 : ((n' : ℝ) / (n : ℝ) ^ (ε / (2 * (α : ℝ)))) ^ (α * k) ≤
          ((n : ℝ) ^ α) ^ (α * k) :=
        pow_le_pow_left₀ (by positivity) h1 (α * k)
      have h2_lhs : ((n' : ℝ) / (n : ℝ) ^ (ε / (2 * (α : ℝ)))) ^ (α * k) =
          (n' : ℝ) ^ ((α * k : ℕ) : ℝ) / (n : ℝ) ^ ((ε / 2) * (k : ℝ)) := by
        rw [div_pow, ← Real.rpow_natCast (n' : ℝ), ← Real.rpow_natCast ((n : ℝ) ^ _),
          ← Real.rpow_mul hn_pos.le]
        congr 2
        push_cast
        field_simp
      have h3 : (n : ℝ) ^ ((ε / 2) * (k : ℝ)) ≤ (n' : ℝ) ^ ((ε / 2) * (k' : ℝ)) := by
        have hn_le_n' : (n : ℝ) ≤ (n' : ℝ) := by
          have : n ≤ n ^ α := by
            calc n = n ^ 1 := (pow_one n).symm
              _ ≤ n ^ α := Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast (this.trans hlow_n')
        have hk_le_k' : (k : ℝ) ≤ (k' : ℝ) := by
          exact_mod_cast (show k ≤ k' by rw [hπ'_len]; nlinarith)
        calc (n : ℝ) ^ ((ε / 2) * (k : ℝ))
            ≤ (n' : ℝ) ^ ((ε / 2) * (k : ℝ)) := Real.rpow_le_rpow hn_pos.le hn_le_n' (by positivity)
          _ ≤ (n' : ℝ) ^ ((ε / 2) * (k' : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hn'_ge1
                (mul_le_mul_of_nonneg_left hk_le_k' (by positivity))
      have h4 : (1 - ε / 2) * (k' : ℝ) ≤ ((α * k : ℕ) : ℝ) := by
        have hk'_le : (k' : ℝ) ≤ ((α : ℝ) + 1) * (k : ℝ) := by
          have h1 : k' ≤ (α + 1) * k := by
            have h2 : (α + 1) * k = α * k + k := by ring
            have h3 : k' = α * k + (k - 1) := hπ'_len
            omega
          exact_mod_cast h1
        have hα_ge : 2 / ε ≤ (α : ℝ) := gapAlpha_le_inv_mul ε
        have hα1_inv : 1 / ((α : ℝ) + 1) ≤ ε / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 2 ≤ (α : ℝ) * ε := (div_le_iff₀ hε0).mp hα_ge
          nlinarith
        have hfrac : (1 - ε / 2) * ((α : ℝ) + 1) ≤ (α : ℝ) := by
          have h1' : 1 ≤ (ε / 2) * ((α : ℝ) + 1) := by
            have := mul_le_mul_of_nonneg_right hα1_inv (by positivity : (0 : ℝ) ≤ (α : ℝ) + 1)
            have hcancel : 1 / ((α : ℝ) + 1) * ((α : ℝ) + 1) = 1 := by field_simp
            linarith
          nlinarith
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1e_nn : (0 : ℝ) ≤ 1 - ε / 2 := by linarith
        calc (1 - ε / 2) * (k' : ℝ)
            ≤ (1 - ε / 2) * (((α : ℝ) + 1) * (k : ℝ)) := mul_le_mul_of_nonneg_left hk'_le h1e_nn
          _ = ((1 - ε / 2) * ((α : ℝ) + 1)) * (k : ℝ) := by ring
          _ ≤ (α : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hfrac hk_nn
          _ = ((α * k : ℕ) : ℝ) := by push_cast; rfl
      have h5 : (n' : ℝ) ^ ((1 - ε) * (k' : ℝ)) ≤
          (n' : ℝ) ^ ((α * k : ℕ) : ℝ) / (n : ℝ) ^ ((ε / 2) * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc (n' : ℝ) ^ ((1 - ε) * (k' : ℝ)) * (n : ℝ) ^ ((ε / 2) * (k : ℝ))
            ≤ (n' : ℝ) ^ ((1 - ε) * (k' : ℝ)) * (n' : ℝ) ^ ((ε / 2) * (k' : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (n' : ℝ) ^ ((1 - ε) * (k' : ℝ) + (ε / 2) * (k' : ℝ)) :=
              (Real.rpow_add (by linarith) _ _).symm
          _ = (n' : ℝ) ^ ((1 - ε / 2) * (k' : ℝ)) := by congr 1; ring
          _ ≤ (n' : ℝ) ^ ((α * k : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn'_ge1 h4
      have h6 : ((n : ℝ) ^ α) ^ (α * k) ≤ (patternCount π'.perm τ'.perm : ℝ) := by
        exact_mod_cast hcnt_ge
      rw [h2_lhs] at h2
      linarith

/-- Strict increasing `f : Fin m → ℕ` bounded by `m` must be the identity. -/
private theorem strictMono_fin_eq_val {m : ℕ} {f : Fin m → ℕ}
    (hmono : StrictMono f) (hlt : ∀ i, f i < m) (i : Fin m) : f i = i.val := by
  have hge : ∀ r (hr : r < m), r ≤ f ⟨r, hr⟩ := by
    intro r hr
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := hmono (show (⟨r, by omega⟩ : Fin m) < ⟨r + 1, hr⟩ from
        Fin.lt_def.mpr (by dsimp; omega))
      omega
  have hle : ∀ d (hd : d < m), f ⟨m - 1 - d, by omega⟩ ≤ m - 1 - d := by
    intro d hd
    induction d with
    | zero =>
      have := hlt ⟨m - 1 - 0, by omega⟩; omega
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hmono (show (⟨m - 1 - (d + 1), by omega⟩ : Fin m) <
          ⟨m - 1 - d, by omega⟩ from Fin.lt_def.mpr (by dsimp; omega))
      omega
  have h1 : i.val ≤ f i := by simpa using hge i.val i.isLt
  have h2 := hle (m - 1 - i.val) (by omega)
  have heq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
  rw [heq] at h2
  omega

/-- **No-instance correctness (Claims A & B + `eq:gap-no`, `main.tex` lines 537–557)**:
if `p ∉ LPPM`, then `gapReduction ε hε0 hε1 p ∈ (GapSPPM ε hε1).no`. -/
theorem gapReduction_no {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {p : PermPair}
    (hp : p ∉ LPPM) : gapReduction ε hε0 hε1 p ∈ (GapSPPM ε hε1).no := by
  by_cases hsmall : p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len
  · rw [gapReduction_of_small hε0 hε1 hsmall]
    have hchk : checkLPPMOfMask p (2 ^ p.text.len) = false := by
      cases h : checkLPPMOfMask p (2 ^ p.text.len)
      · rfl
      · exact (hp ((checkLPPMOfMask_two_pow_iff p).mp h)).elim
    simp only [hchk, Bool.false_eq_true, ↓reduceIte]
    exact gapTrivialNo_mem_no hε1
  · set α := gapAlpha ε
    set k := p.pattern.len
    set n := p.text.len
    have hk : 1 ≤ k := by omega
    have hα : 5 ≤ α := gapAlpha_ge_five hε0 hε1
    have hαk : 2 ≤ α * k := by nlinarith
    have hM2 : 2 ≤ gapThreshold ε k := gapThreshold_ge_two hε0 hε1 hk
    have hn2 : 2 ≤ n := by omega
    have hn : 0 < n := by omega
    have hna : 0 < n ^ α := Nat.pow_pos hn
    set π' := inflateLeftmost p.pattern (increasingPerm (α * k)) hk
      (by rw [increasingPerm_len]; omega)
    set τ' := inflateLeftmost p.text (layeredPerm (α * k) (n ^ α)) hn
      (by rw [layeredPerm_len]; exact Nat.mul_pos (by omega) hna)
    have hred_eq : gapReduction ε hε0 hε1 p = ⟨π', τ'⟩ :=
      gapReduction_of_large hε0 hε1 hsmall hk hn _ _
    have hπ'_len : π'.len = α * k + (k - 1) := by
      dsimp only [π']; rw [inflateLeftmost_len, increasingPerm_len]
    have hτ'_len : τ'.len = α * k * n ^ α + (n - 1) := by
      dsimp only [τ']; rw [inflateLeftmost_len, layeredPerm_len]
    -- **Claim A** (`main.tex` lines 542–549): every `π'`-copy uses at most `α * k` elements
    -- from the initial block of `τ'`.
    have hClaimA : ∀ (e : PatternEmbedding π'.perm τ'.perm) (hlt : α * k < π'.len),
        α * k * n ^ α ≤ (e.toFun ⟨α * k, hlt⟩).val := by
      intro e hlt
      by_contra hbad
      have hbad' : (e.toFun ⟨α * k, hlt⟩).val < α * k * n ^ α := by omega
      have hall_blk : ∀ i : Fin (α * k + 1),
          (e.toFun ⟨i.val, by omega⟩).val < α * k * n ^ α := fun i => by
        by_cases heq : i.val = α * k
        · simpa [heq] using hbad'
        · have hm := e.strictMono (show (⟨i.val, by omega⟩ : Fin π'.len) < ⟨α * k, hlt⟩ from
            Fin.lt_def.mpr (by dsimp; omega))
          have : (e.toFun ⟨i.val, by omega⟩).val < (e.toFun ⟨α * k, hlt⟩).val := hm
          omega
      let layer : Fin (α * k) → ℕ := fun i => (e.toFun ⟨i.val, by omega⟩).val / n ^ α
      have hlayer_lt : ∀ i : Fin (α * k), layer i < α * k := fun i => by
        dsimp only [layer]
        exact Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm (n ^ α) (α * k)]
          exact hall_blk ⟨i.val, by omega⟩)
      have hlayer_mono : StrictMono layer := by
        intro i j hij
        have hi_blk := hall_blk ⟨i.val, by omega⟩
        have hj_blk := hall_blk ⟨j.val, by omega⟩
        have hpi_lt : π'.perm ⟨i.val, by omega⟩ < π'.perm ⟨j.val, by omega⟩ := by
          rw [Fin.lt_def,
            inflateLeftmost_apply_lt p.pattern (increasingPerm (α * k)) hk
              (by rw [increasingPerm_len]; omega) (r := i.val) (by simp),
            inflateLeftmost_apply_lt p.pattern (increasingPerm (α * k)) hk
              (by rw [increasingPerm_len]; omega) (r := j.val) (by simp),
            increasingPerm_apply, increasingPerm_apply]
          exact Nat.add_lt_add_left hij _
        have hti_lt := (e.preservesOrder ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).mp hpi_lt
        rw [Fin.lt_def] at hti_lt
        have hti_val : (τ'.perm (e.toFun ⟨i.val, by omega⟩)).val =
            (p.text.perm ⟨0, hn⟩).val +
            (layer i * n ^ α + (n ^ α - 1 - (e.toFun ⟨i.val, by omega⟩).val % n ^ α)) := by
          have h1 := inflateLeftmost_apply_lt p.text (layeredPerm (α * k) (n ^ α)) hn
            (by rw [layeredPerm_len]; exact Nat.mul_pos (by omega) hna)
            (r := (e.toFun ⟨i.val, by omega⟩).val) (by simpa using hi_blk)
          have h2 := layeredPerm_apply (a := α * k) hna
            ⟨(e.toFun ⟨i.val, by omega⟩).val, by simpa using hi_blk⟩
          simpa [τ', layer] using h1.trans (congrArg _ h2)
        have htj_val : (τ'.perm (e.toFun ⟨j.val, by omega⟩)).val =
            (p.text.perm ⟨0, hn⟩).val +
            (layer j * n ^ α + (n ^ α - 1 - (e.toFun ⟨j.val, by omega⟩).val % n ^ α)) := by
          have h1 := inflateLeftmost_apply_lt p.text (layeredPerm (α * k) (n ^ α)) hn
            (by rw [layeredPerm_len]; exact Nat.mul_pos (by omega) hna)
            (r := (e.toFun ⟨j.val, by omega⟩).val) (by simpa using hj_blk)
          have h2 := layeredPerm_apply (a := α * k) hna
            ⟨(e.toFun ⟨j.val, by omega⟩).val, by simpa using hj_blk⟩
          simpa [τ', layer] using h1.trans (congrArg _ h2)
        rw [hti_val, htj_val] at hti_lt
        have hm_ij : (e.toFun ⟨i.val, by omega⟩).val < (e.toFun ⟨j.val, by omega⟩).val :=
          e.strictMono (show (⟨i.val, by omega⟩ : Fin π'.len) < ⟨j.val, by omega⟩ from hij)
        have hdiv_le : layer i ≤ layer j := Nat.div_le_div_right hm_ij.le
        rcases lt_or_eq_of_le hdiv_le with hlt' | heq'
        · exact hlt'
        · exfalso
          have hdi : n ^ α * layer i + (e.toFun ⟨i.val, by omega⟩).val % n ^ α =
              (e.toFun ⟨i.val, by omega⟩).val := Nat.div_add_mod _ _
          have hdj : n ^ α * layer j + (e.toFun ⟨j.val, by omega⟩).val % n ^ α =
              (e.toFun ⟨j.val, by omega⟩).val := Nat.div_add_mod _ _
          have hrm_lt : (e.toFun ⟨i.val, by omega⟩).val % n ^ α <
              (e.toFun ⟨j.val, by omega⟩).val % n ^ α := by rw [heq'] at hdi; omega
          have hrm_j : (e.toFun ⟨j.val, by omega⟩).val % n ^ α < n ^ α := Nat.mod_lt _ hna
          rw [heq'] at hti_lt
          omega
      have hlayer_id : ∀ i : Fin (α * k), layer i = i.val :=
        strictMono_fin_eq_val hlayer_mono hlayer_lt
      -- Both `α * k - 1` and `α * k` lie in the last layer `α * k - 1`, while `α * k - 2` lies in
      -- layer `α * k - 2`, forcing `π'(αk - 2) < π'(αk) < π'(αk - 1)` — impossible!
      let i_prev : Fin π'.len := ⟨α * k - 2, by omega⟩
      let i_last : Fin π'.len := ⟨α * k - 1, by omega⟩
      let i_next : Fin π'.len := ⟨α * k, hlt⟩
      have hl_prev : (e.toFun i_prev).val / n ^ α = α * k - 2 :=
        hlayer_id ⟨α * k - 2, by omega⟩
      have hl_last : (e.toFun i_last).val / n ^ α = α * k - 1 :=
        hlayer_id ⟨α * k - 1, by omega⟩
      have hm_ln : (e.toFun i_last).val < (e.toFun i_next).val :=
        e.strictMono (show i_last < i_next from Fin.lt_def.mpr (by dsimp [i_last, i_next]; omega))
      have hl_next_ge : α * k - 1 ≤ (e.toFun i_next).val / n ^ α :=
        hl_last ▸ Nat.div_le_div_right hm_ln.le
      have hl_next_lt : (e.toFun i_next).val / n ^ α < α * k :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (n ^ α) (α * k)]; exact hbad')
      have hl_next : (e.toFun i_next).val / n ^ α = α * k - 1 := by omega
      have hval_blk : ∀ (idx : Fin π'.len) (hb : (e.toFun idx).val < α * k * n ^ α),
          (τ'.perm (e.toFun idx)).val = (p.text.perm ⟨0, hn⟩).val +
            ((e.toFun idx).val / n ^ α * n ^ α + (n ^ α - 1 - (e.toFun idx).val % n ^ α)) := by
        intro idx hb
        have h1 := inflateLeftmost_apply_lt p.text (layeredPerm (α * k) (n ^ α)) hn
          (by rw [layeredPerm_len]; exact Nat.mul_pos (by omega) hna)
          (r := (e.toFun idx).val) (by simpa using hb)
        have h2 := layeredPerm_apply (a := α * k) hna ⟨(e.toFun idx).val, by simpa using hb⟩
        simpa [τ'] using h1.trans (congrArg _ h2)
      have hτ_prev_lt_next : τ'.perm (e.toFun i_prev) < τ'.perm (e.toFun i_next) := by
        rw [Fin.lt_def, hval_blk i_prev (hall_blk ⟨α * k - 2, by omega⟩),
          hval_blk i_next hbad', hl_prev, hl_next]
        have hr1 : (e.toFun i_prev).val % n ^ α < n ^ α := Nat.mod_lt _ hna
        have hr2 : (e.toFun i_next).val % n ^ α < n ^ α := Nat.mod_lt _ hna
        have hmul : (α * k - 2) * n ^ α + n ^ α = (α * k - 1) * n ^ α := by
          have : α * k - 1 = (α * k - 2) + 1 := by omega
          rw [this, Nat.add_mul, one_mul]
        have hq : n ^ α - 1 - (e.toFun i_prev).val % n ^ α < n ^ α :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hna Nat.zero_lt_one)
        rw [← hmul]
        exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _)
          (Nat.le_add_right _ _)) _
      have hτ_next_lt_last : τ'.perm (e.toFun i_next) < τ'.perm (e.toFun i_last) := by
        rw [Fin.lt_def, hval_blk i_next hbad', hval_blk i_last (hall_blk ⟨α * k - 1, by omega⟩),
          hl_next, hl_last]
        have hd1 : (α * k - 1) * n ^ α + (e.toFun i_last).val % n ^ α = (e.toFun i_last).val := by
          rw [Nat.mul_comm]; exact hl_last ▸ Nat.div_add_mod _ _
        have hd2 : (α * k - 1) * n ^ α + (e.toFun i_next).val % n ^ α = (e.toFun i_next).val := by
          rw [Nat.mul_comm]; exact hl_next ▸ Nat.div_add_mod _ _
        have hr_next : (e.toFun i_next).val % n ^ α < n ^ α := Nat.mod_lt _ hna
        omega
      have hπ_1 : (π'.perm i_prev).val < (π'.perm i_next).val :=
        (e.preservesOrder i_prev i_next).mpr hτ_prev_lt_next
      have hπ_2 : (π'.perm i_next).val < (π'.perm i_last).val :=
        (e.preservesOrder i_next i_last).mpr hτ_next_lt_last
      have hπ_prev_val : (π'.perm i_prev).val = (p.pattern.perm ⟨0, hk⟩).val + (α * k - 2) := by
        have h1 := inflateLeftmost_apply_lt p.pattern (increasingPerm (α * k)) hk
          (by rw [increasingPerm_len]; omega) (r := α * k - 2) (by simp; omega)
        simpa [π', i_prev] using h1
      have hπ_last_val : (π'.perm i_last).val = (p.pattern.perm ⟨0, hk⟩).val + (α * k - 1) := by
        have h1 := inflateLeftmost_apply_lt p.pattern (increasingPerm (α * k)) hk
          (by rw [increasingPerm_len]; omega) (r := α * k - 1) (by simp; omega)
        simpa [π', i_last] using h1
      rw [hπ_prev_val] at hπ_1
      rw [hπ_last_val] at hπ_2
      omega
    -- **Claim B** (`main.tex` lines 551–553): no `π'`-copy intersects the initial block of `τ'`.
    have hClaimB : ∀ (e : PatternEmbedding π'.perm τ'.perm) (i : Fin π'.len),
        α * k * n ^ α ≤ (e.toFun i).val := by
      intro e i
      by_contra hbad
      have h0_blk : (e.toFun ⟨0, by rw [hπ'_len]; omega⟩).val < α * k * n ^ α := by
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, by rw [hπ'_len]; omega⟩ := Fin.ext hi0
          rw [← this]; omega
        · have hm := e.strictMono (show (⟨0, by rw [hπ'_len]; omega⟩ : Fin π'.len) < i from
            Fin.lt_def.mpr (by dsimp; omega))
          have : (e.toFun ⟨0, by rw [hπ'_len]; omega⟩).val < (e.toFun i).val := hm
          omega
      have hge_out : ∀ r (hr : 1 ≤ r) (hrk : r < k),
          α * k * n ^ α ≤ (e.toFun ⟨α * k + (r - 1), by rw [hπ'_len]; omega⟩).val := by
        intro r hr hrk
        have hA := hClaimA e (by rw [hπ'_len]; omega)
        by_cases hr1 : r = 1
        · subst hr1; simpa using hA
        · have hm := e.strictMono (show (⟨α * k, by rw [hπ'_len]; omega⟩ : Fin π'.len) <
            ⟨α * k + (r - 1), by rw [hπ'_len]; omega⟩ from Fin.lt_def.mpr (by dsimp; omega))
          have : (e.toFun ⟨α * k, by rw [hπ'_len]; omega⟩).val <
              (e.toFun ⟨α * k + (r - 1), by rw [hπ'_len]; omega⟩).val := hm
          omega
      -- Construct a left-aligned copy of `π` in `τ`, contradicting `p ∉ LPPM`.
      let e₀ : PatternEmbedding p.pattern.perm p.text.perm :=
        { toFun := fun r =>
            if hr : r.val = 0 then ⟨0, hn⟩
            else
              ⟨(e.toFun ⟨α * k + (r.val - 1), by rw [hπ'_len]; have := r.isLt; omega⟩).val -
                α * k * n ^ α + 1, by
                have hlt : (e.toFun ⟨α * k + (r.val - 1),
                    by rw [hπ'_len]; have := r.isLt; omega⟩).val < α * k * n ^ α + (n - 1) :=
                  hτ'_len ▸ (e.toFun ⟨α * k + (r.val - 1),
                    by rw [hπ'_len]; have := r.isLt; omega⟩).isLt
                have hge := hge_out r.val (by omega) r.isLt
                omega⟩
          strictMono := fun r₁ r₂ hlt => by
            change (if h1 : r₁.val = 0 then _ else _ : Fin n) <
              (if h2 : r₂.val = 0 then _ else _ : Fin n)
            rw [Fin.lt_def]
            split_ifs with h1 h2
            · have : r₁.val < r₂.val := hlt; omega
            · dsimp only; omega
            · have : r₁.val < r₂.val := hlt; omega
            · dsimp only
              have hge1 := hge_out r₁.val (by omega) r₁.isLt
              have hge2 := hge_out r₂.val (by omega) r₂.isLt
              have hm := e.strictMono (show (⟨α * k + (r₁.val - 1),
                  by rw [hπ'_len]; have := r₁.isLt; omega⟩ : Fin π'.len) <
                ⟨α * k + (r₂.val - 1), by rw [hπ'_len]; have := r₂.isLt; omega⟩ from
                Fin.lt_def.mpr (by dsimp; have : r₁.val < r₂.val := hlt; omega))
              have : (e.toFun ⟨α * k + (r₁.val - 1),
                  by rw [hπ'_len]; have := r₁.isLt; omega⟩).val <
                (e.toFun ⟨α * k + (r₂.val - 1),
                  by rw [hπ'_len]; have := r₂.isLt; omega⟩).val := hm
              omega
          preservesOrder := fun r₁ r₂ => by
            by_cases h1 : r₁.val = 0 <;> by_cases h2 : r₂.val = 0
            · have heq : r₁ = r₂ := Fin.ext (by omega)
              subst heq; simp
            · simp only [h1, h2, ↓reduceDIte]
              have hr1 : r₁ = ⟨0, hk⟩ := Fin.ext h1
              subst hr1
              have hge2 := hge_out r₂.val (by omega) r₂.isLt
              have hlt2 := (e.toFun ⟨α * k + (r₂.val - 1),
                by rw [hπ'_len]; have := r₂.isLt; omega⟩).isLt
              have hmixP := (inflateLeftmost_lt_mixed (σ := p.pattern)
                (β := increasingPerm (α * k)) hk (by rw [increasingPerm_len]; omega)
                (r := 0) (s := α * k + (r₂.val - 1))
                (by simp; omega) (by simp) (by simp; have := r₂.isLt; omega)).1
              have hmixT := (inflateLeftmost_lt_mixed (σ := p.text)
                (β := layeredPerm (α * k) (n ^ α)) hn
                (by rw [layeredPerm_len]; exact Nat.mul_pos (by omega) hna)
                (r := (e.toFun ⟨0, by rw [hπ'_len]; omega⟩).val)
                (s := (e.toFun ⟨α * k + (r₂.val - 1),
                  by rw [hπ'_len]; have := r₂.isLt; omega⟩).val)
                (by simpa using h0_blk) (by simpa using hge2) (by simpa [hτ'_len] using hlt2)).1
              have hr2_eq : (⟨α * k + (r₂.val - 1) - (increasingPerm (α * k)).len + 1,
                  by simp; have := r₂.isLt; omega⟩ : Fin k) = r₂ := by
                ext; simp only [increasingPerm_len]; omega
              rw [hr2_eq] at hmixP
              have hpres := e.preservesOrder ⟨0, by rw [hπ'_len]; omega⟩
                ⟨α * k + (r₂.val - 1), by rw [hπ'_len]; have := r₂.isLt; omega⟩
              simpa only [layeredPerm_len] using (hmixP.symm.trans hpres).trans hmixT
            · simp only [h1, h2, ↓reduceDIte]
              have hr2 : r₂ = ⟨0, hk⟩ := Fin.ext h2
              subst hr2
              have hge1 := hge_out r₁.val (by omega) r₁.isLt
              have hlt1 := (e.toFun ⟨α * k + (r₁.val - 1),
                by rw [hπ'_len]; have := r₁.isLt; omega⟩).isLt
              have hmixP := (inflateLeftmost_lt_mixed (σ := p.pattern)
                (β := increasingPerm (α * k)) hk (by rw [increasingPerm_len]; omega)
                (r := 0) (s := α * k + (r₁.val - 1))
                (by simp; omega) (by simp) (by simp; have := r₁.isLt; omega)).2
              have hmixT := (inflateLeftmost_lt_mixed (σ := p.text)
                (β := layeredPerm (α * k) (n ^ α)) hn
                (by rw [layeredPerm_len]; exact Nat.mul_pos (by omega) hna)
                (r := (e.toFun ⟨0, by rw [hπ'_len]; omega⟩).val)
                (s := (e.toFun ⟨α * k + (r₁.val - 1),
                  by rw [hπ'_len]; have := r₁.isLt; omega⟩).val)
                (by simpa using h0_blk) (by simpa using hge1) (by simpa [hτ'_len] using hlt1)).2
              have hr1_eq : (⟨α * k + (r₁.val - 1) - (increasingPerm (α * k)).len + 1,
                  by simp; have := r₁.isLt; omega⟩ : Fin k) = r₁ := by
                ext; simp only [increasingPerm_len]; omega
              rw [hr1_eq] at hmixP
              have hpres := e.preservesOrder
                ⟨α * k + (r₁.val - 1), by rw [hπ'_len]; have := r₁.isLt; omega⟩
                ⟨0, by rw [hπ'_len]; omega⟩
              simpa only [layeredPerm_len] using (hmixP.symm.trans hpres).trans hmixT
            · simp only [h1, h2, ↓reduceDIte]
              have hge1 := hge_out r₁.val (by omega) r₁.isLt
              have hlt1 := (e.toFun ⟨α * k + (r₁.val - 1),
                by rw [hπ'_len]; have := r₁.isLt; omega⟩).isLt
              have hge2 := hge_out r₂.val (by omega) r₂.isLt
              have hlt2 := (e.toFun ⟨α * k + (r₂.val - 1),
                by rw [hπ'_len]; have := r₂.isLt; omega⟩).isLt
              have houtP := inflateLeftmost_lt_outside (σ := p.pattern)
                (β := increasingPerm (α * k)) hk (by rw [increasingPerm_len]; omega)
                (s₁ := α * k + (r₁.val - 1)) (s₂ := α * k + (r₂.val - 1))
                (by simp) (by simp; have := r₁.isLt; omega)
                (by simp) (by simp; have := r₂.isLt; omega)
              have houtT := inflateLeftmost_lt_outside (σ := p.text)
                (β := layeredPerm (α * k) (n ^ α)) hn
                (by rw [layeredPerm_len]; exact Nat.mul_pos (by omega) hna)
                (s₁ := (e.toFun ⟨α * k + (r₁.val - 1),
                  by rw [hπ'_len]; have := r₁.isLt; omega⟩).val)
                (s₂ := (e.toFun ⟨α * k + (r₂.val - 1),
                  by rw [hπ'_len]; have := r₂.isLt; omega⟩).val)
                (by simpa using hge1) (by simpa [hτ'_len] using hlt1)
                (by simpa using hge2) (by simpa [hτ'_len] using hlt2)
              have hr1_eq : (⟨α * k + (r₁.val - 1) - (increasingPerm (α * k)).len + 1,
                  by simp; have := r₁.isLt; omega⟩ : Fin k) = r₁ := by
                ext; simp only [increasingPerm_len]; omega
              have hr2_eq : (⟨α * k + (r₂.val - 1) - (increasingPerm (α * k)).len + 1,
                  by simp; have := r₂.isLt; omega⟩ : Fin k) = r₂ := by
                ext; simp only [increasingPerm_len]; omega
              rw [hr1_eq, hr2_eq] at houtP
              simpa only [layeredPerm_len] using
                (houtP.symm.trans (e.preservesOrder _ _)).trans houtT }
      exact hp ⟨e₀, hk, hn, by simp [e₀]⟩
    -- Inject `PatternEmbedding π'.perm τ'.perm` into `deleteLeftmost p.text` embeddings.
    let toDel (e : PatternEmbedding π'.perm τ'.perm) :
        PatternEmbedding π'.perm (deleteLeftmost p.text).perm :=
      { toFun := fun i =>
          ⟨(e.toFun i).val - α * k * n ^ α, by
            rw [deleteLeftmost_len]
            have hge := hClaimB e i
            have hlt : (e.toFun i).val < α * k * n ^ α + (n - 1) := hτ'_len ▸ (e.toFun i).isLt
            omega⟩
        strictMono := fun i j hij => by
          have hgei := hClaimB e i
          have hgej := hClaimB e j
          have hm : (e.toFun i).val < (e.toFun j).val := e.strictMono hij
          change (e.toFun i).val - α * k * n ^ α < (e.toFun j).val - α * k * n ^ α
          omega
        preservesOrder := fun i j => by
          rw [deleteLeftmost_lt_iff]
          have hgei := hClaimB e i; have hlti := (e.toFun i).isLt
          have hgej := hClaimB e j; have hltj := (e.toFun j).isLt
          have hout := inflateLeftmost_lt_outside (σ := p.text)
            (β := layeredPerm (α * k) (n ^ α)) hn
            (by rw [layeredPerm_len]; exact Nat.mul_pos (by omega) hna)
            (s₁ := (e.toFun i).val) (s₂ := (e.toFun j).val)
            (by simpa using hgei) (by simpa [hτ'_len] using hlti)
            (by simpa using hgej) (by simpa [hτ'_len] using hltj)
          simpa [layeredPerm_len] using (e.preservesOrder i j).trans hout }
    have htoDel_inj : Function.Injective toDel := by
      intro e₁ e₂ h
      ext i
      have hge1 := hClaimB e₁ i
      have hge2 := hClaimB e₂ i
      have hv := congrArg (fun f : PatternEmbedding π'.perm (deleteLeftmost p.text).perm =>
        (f.toFun i).val) h
      dsimp only [toDel] at hv
      omega
    have hcnt_le : patternCount π'.perm τ'.perm ≤ n ^ π'.len := by
      have h1 : patternCount π'.perm τ'.perm ≤
          patternCount π'.perm (deleteLeftmost p.text).perm := by
        rw [patternCount_eq_card, patternCount_eq_card]
        exact Fintype.card_le_of_injective toDel htoDel_inj
      have h2 : patternCount π'.perm (deleteLeftmost p.text).perm ≤ (n - 1).choose π'.len := by
        simpa [deleteLeftmost_len] using patternCount_le_choose π'.perm (deleteLeftmost p.text).perm
      have h3 : (n - 1).choose π'.len ≤ n ^ π'.len :=
        (Nat.choose_le_pow (n - 1) π'.len).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) _)
      exact (h1.trans h2).trans h3
    -- Apply `eq:gap-no` (`main.tex` lines 554–557).
    have hineq := gap_ineq_k_and_n hε0 hε1 hsmall
    rw [mem_GapSPPM_no]
    refine ⟨?_, ?_, ?_⟩
    · have : 2 ≤ n ^ α := by
        calc 2 ≤ n := hn2
          _ = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ α := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : n ^ α ≤ (gapReduction ε hε0 hε1 p).text.len := hineq.1
      omega
    · rw [hred_eq]; dsimp only; rw [hπ'_len]; omega
    · rw [hred_eq, patternCountPair_eq]
      dsimp only
      set k' := π'.len
      set n' := τ'.len
      have hn'_eq : (gapReduction ε hε0 hε1 p).textLen = n' := by rw [hred_eq]; rfl
      have hlow_n' : n ^ α ≤ n' := hn'_eq ▸ hineq.1
      have hn'_ge1 : (1 : ℝ) ≤ (n' : ℝ) := by
        have : 1 ≤ n ^ α := Nat.one_le_pow α n hn
        exact_mod_cast (this.trans hlow_n')
      have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (show 0 < α by omega)
      have h1_div_α : (1 : ℝ) / (α : ℝ) ≤ ε := by
        have hα_ge : 2 / ε ≤ (α : ℝ) := gapAlpha_le_inv_mul ε
        have h2 : 1 / (α : ℝ) ≤ ε / 2 := by
          rw [div_le_div_iff₀ hα_pos (by norm_num)]
          have : 2 ≤ (α : ℝ) * ε := (div_le_iff₀ hε0).mp hα_ge
          linarith
        linarith
      calc (patternCount π'.perm τ'.perm : ℝ)
          ≤ ((n ^ k' : ℕ) : ℝ) := by exact_mod_cast hcnt_le
        _ = (n : ℝ) ^ (k' : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
        _ = ((n : ℝ) ^ (α : ℝ)) ^ ((k' : ℝ) / (α : ℝ)) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ hα_pos.ne']
        _ = ((n ^ α : ℕ) : ℝ) ^ ((k' : ℝ) / (α : ℝ)) := by rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (n' : ℝ) ^ ((k' : ℝ) / (α : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlow_n') (by positivity)
        _ ≤ (n' : ℝ) ^ (ε * (k' : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hn'_ge1 ?_
            rw [div_eq_mul_inv, mul_comm (k' : ℝ), ← one_div]
            exact mul_le_mul_of_nonneg_right h1_div_α (Nat.cast_nonneg k')


end Papers.arxiv_2601_05166
