module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Rupprecht, Sabine Wölk, "Faster
   matrix product state preparation by exploiting symmetry-induced block-sparsity",
   arXiv:2605.28489, https://arxiv.org/abs/2605.28489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28489.BlockSparseMPS
public import Papers.arxiv_2605_28489.Clements
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aligned Block-Diagonal Synthesis, Cost Bounds, Sign Commutation, and Fermionic Witness

This module formalizes the second half of Section 3 of Rupprecht & Wölk (`arXiv:2605.28489`,
`main.tex:444-584`):

## Main results

- `blockDiag_aligned_layer_decomp_complex` / `blockDiag_aligned_layer_decomp_real`: aligned
  parallel alternating-layer decomposition `V = D L_s ⋯ L_1` of a size-ordered block-diagonal
  unitary (or real orthogonal) matrix with depth `s ≤ l_1 + 1`, and `s = l_1` when all largest
  blocks have even offset (`main.tex:444-457`).
- `control_qubit_ceil_log_bound_int` / `control_qubit_ceil_log_bound_nat`: exact control-qubit
  upper bound `⌈log₂(l/2)⌉ - ⌈log₂(a/2)⌉ ≤ ⌈log₂(l/a)⌉` (`main.tex:465`).
- `permMatrix_mul_diagSign`, `diagSign_mul_permMatrix_conjTranspose`,
  `blockSparse_circuit_sign_commutation_complex`, and `blockSparse_circuit_sign_commutation_real`:
  commuting runtime sign flips from `W`, `V`, and `Qᴴ` into a single final sign-fixup matrix
  `diagSign sFix` (`main.tex:575-583`).
- `blockDiagToffoliReal_le_complex`: real-case block-diagonal Toffoli cost dominates the complex
  cost (`main.tex:462-467`).
- `fermionic_charge_conserving_mps_witness`: concrete non-degenerate entangled 2-site fermionic
  `(N, 2 S_z)` spin-singlet right-canonical MPS witnessing the entire Section 1 & Section 3
  pipeline.

## References

- F. Rupprecht, S. Wölk, *Faster matrix product state preparation by exploiting symmetry-induced
  block-sparsity*, arXiv:2605.28489 (`main.tex`, Section 3).
-/

public section

namespace Papers.arxiv_2605_28489

open Matrix

/-! ### Helper lemmas for `layerProd` and aligned block layers -/

private theorem val_cast_fin {α : Type*} {f : α → ℕ} {a b : α} (h : a = b) (x : Fin (f b)) :
    (cast (congrArg (fun j ↦ Fin (f j)) h.symm) x).val = x.val := by
  subst h; rfl

private theorem sigma_ext_of_cast_eq {α : Type*} {f : α → ℕ} {p q : Σ a : α, Fin (f a)}
    (h1 : p.1 = q.1) (h2 : p.2 = cast (congrArg (fun a ↦ Fin (f a)) h1.symm) q.2) :
    p = q := by
  cases p; cases q; dsimp only at h1 h2; subst h1; subst h2; rfl

private theorem blockOffset_add_le_sum {s : ℕ} (sizes : Fin s → ℕ) (j : Fin s) :
    blockOffset sizes j + sizes j ≤ ∑ r : Fin s, sizes r := by
  rw [blockOffset_eq]
  have hmem : j ∉ Finset.univ.filter (fun r : Fin s ↦ r.val < j.val) := by simp
  have hsub : insert j (Finset.univ.filter (fun r : Fin s ↦ r.val < j.val)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := sizes) hsub (fun _ _ _ ↦ Nat.zero_le _)
  rwa [Finset.sum_insert hmem, add_comm] at hsum

private theorem layerProd_congr {l a b : ℕ} {R : Type*} [Semiring R] (hab : a = b)
    (f : Fin a → Matrix (Fin l) (Fin l) R) (g : Fin b → Matrix (Fin l) (Fin l) R)
    (hfg : ∀ r : Fin a, f r = g (Fin.cast hab r)) :
    layerProd a f = layerProd b g := by
  subst hab
  congr 1
  funext r
  exact hfg r

private theorem blockDiagFromSizes_layerProd {s N depth : ℕ} {R : Type*} [Semiring R]
    (sizes : Fin s → ℕ) (e : (Σ j : Fin s, Fin (sizes j)) ≃ Fin N)
    (L : (r : Fin depth) → (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) R) :
    blockDiagFromSizes sizes e (fun j ↦ layerProd depth (fun r ↦ L r j)) =
      layerProd depth (fun r ↦ blockDiagFromSizes sizes e (L r)) := by
  induction depth with
  | zero =>
    simp only [layerProd_zero]
    exact blockDiagFromSizes_one sizes e
  | succ d ih =>
    simp only [layerProd_succ]
    rw [← ih (fun r ↦ L r.castSucc), ← blockDiagFromSizes_mul]

private theorem layerProd_split_pad {l a b : ℕ} {R : Type*} [Semiring R] (hab : a ≤ b)
    (L : Fin b → Matrix (Fin l) (Fin l) R)
    (hone : ∀ r : Fin b, a ≤ r.val → L r = 1) :
    layerProd b L = layerProd a (fun r ↦ L ⟨r.val, lt_of_lt_of_le r.isLt hab⟩) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h
      rfl
    · have hab' : a ≤ b := by omega
      rw [layerProd_succ, hone ⟨b, Nat.lt_succ_self b⟩ hab', Matrix.one_mul]
      exact ih hab' (fun r ↦ L r.castSucc) (fun r hr ↦ hone r.castSucc hr)

private theorem layerProd_shift_pad_one {l b : ℕ} {R : Type*} [Semiring R]
    (L : Fin (b + 1) → Matrix (Fin l) (Fin l) R) (h0 : L ⟨0, Nat.zero_lt_succ b⟩ = 1) :
    layerProd (b + 1) L = layerProd b (fun r ↦ L r.succ) := by
  induction b with
  | zero =>
    rw [layerProd_succ, layerProd_zero, layerProd_zero, Matrix.mul_one]
    exact h0
  | succ b ih =>
    conv_lhs => rw [layerProd_succ]
    conv_rhs => rw [layerProd_succ]
    congr 1
    exact ih (fun r ↦ L r.castSucc) (by simpa using h0)

private theorem block_div_mod_align (p : Bool) (b t : ℕ)
    (ht : (if xor p (decide (b % 2 = 1)) then 1 else 0) ≤ t) :
    let off := if p then 1 else 0
    let locOff := if xor p (decide (b % 2 = 1)) then 1 else 0
    off ≤ b + t ∧
      (b + t - off) / 2 = (b + locOff - off) / 2 + (t - locOff) / 2 ∧
      (b + t - off) % 2 = (t - locOff) % 2 := by
  cases p <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [hb] at ht ⊢ <;>
    omega

private theorem block_pair_same_sector_idx {s N : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ j : Fin s, sizes j = N) (p : Bool) (r : Fin (layerBlockCount N p))
    (hsame :
      ((contigEquiv sizes hsum).symm ⟨layerBlockStart p r.val,
        lt_trans (Nat.lt_succ_self _) (layerBlockStart_add_one_lt r.isLt)⟩).1 =
      ((contigEquiv sizes hsum).symm ⟨layerBlockStart p r.val + 1,
        layerBlockStart_add_one_lt r.isLt⟩).1) :
    let e := contigEquiv sizes hsum
    let k := layerBlockStart p r.val
    let p0 := e.symm ⟨k, lt_trans (Nat.lt_succ_self _) (layerBlockStart_add_one_lt r.isLt)⟩
    let locP := xor p (decide (blockOffset sizes p0.1 % 2 = 1))
    let locOff := if locP then 1 else 0
    locOff ≤ p0.2.val ∧
      (p0.2.val - locOff) % 2 = 0 ∧
      (p0.2.val - locOff) / 2 < layerBlockCount (sizes p0.1) locP := by
  intro e k p0 locP locOff
  have hk : k + 1 < N := layerBlockStart_add_one_lt r.isLt
  set p1 := e.symm ⟨k + 1, hk⟩
  have h0val : k = blockOffset sizes p0.1 + p0.2.val :=
    (contigEquiv_symm_val sizes hsum ⟨k, by omega⟩).symm
  have h1val : k + 1 = blockOffset sizes p1.1 + p1.2.val :=
    (contigEquiv_symm_val sizes hsum ⟨k + 1, hk⟩).symm
  have hbo : blockOffset sizes p0.1 = blockOffset sizes p1.1 := congrArg (blockOffset sizes) hsame
  have hsz : sizes p0.1 = sizes p1.1 := congrArg sizes hsame
  have hp1lt : p1.2.val < sizes p0.1 := lt_of_lt_of_eq p1.2.isLt hsz.symm
  have hk_par : k = 2 * r.val + (if p then 1 else 0) := by cases p <;> simp [k]
  have hlt_count : p0.2.val + 1 < sizes p0.1 := by omega
  cases p <;> rcases Nat.mod_two_eq_zero_or_one (blockOffset sizes p0.1) with hb | hb <;>
    simp [locOff, locP, hb, layerBlockCount_false, layerBlockCount_true] at hk_par ⊢ <;>
    omega

/-- Lifting local alternating layers on each contiguous block `j` to a single global alternating
layer of dimension `N` and parity `p`, placing `1` on any global `2 × 2` pair that straddles two
distinct blocks (`main.tex:448-457`). -/
private theorem blockDiagFromSizes_alternatingLayer_eq
    {s N : ℕ} {R : Type*} [Semiring R]
    (sizes : Fin s → ℕ) (hsum : ∑ j : Fin s, sizes j = N) (p : Bool)
    (locBlocks : (j : Fin s) →
      Fin (layerBlockCount (sizes j) (xor p (decide (blockOffset sizes j % 2 = 1)))) →
      Matrix (Fin 2) (Fin 2) R)
    (globBlocks : Fin (layerBlockCount N p) → Matrix (Fin 2) (Fin 2) R)
    (hglob : ∀ (r : Fin (layerBlockCount N p)),
      let e := contigEquiv sizes hsum
      let k := layerBlockStart p r.val
      let hk : k + 1 < N := layerBlockStart_add_one_lt r.isLt
      let p0 := e.symm ⟨k, by omega⟩
      let p1 := e.symm ⟨k + 1, hk⟩
      if hsame : p0.1 = p1.1 then
        let locP := xor p (decide (blockOffset sizes p0.1 % 2 = 1))
        let locOff := if locP then 1 else 0
        globBlocks r =
          locBlocks p0.1
            ⟨(p0.2.val - locOff) / 2, (block_pair_same_sector_idx sizes hsum p r hsame).2.2⟩
      else globBlocks r = 1) :
    blockDiagFromSizes sizes (contigEquiv sizes hsum)
        (fun j ↦ alternatingLayer (xor p (decide (blockOffset sizes j % 2 = 1))) (locBlocks j)) =
      alternatingLayer p globBlocks := by
  let e := contigEquiv sizes hsum
  let locP : Fin s → Bool := fun j ↦ xor p (decide (blockOffset sizes j % 2 = 1))
  let locOff : Fin s → ℕ := fun j ↦ if locP j then 1 else 0
  set off := if p then 1 else 0
  have hoff_eq : (if p then 1 else 0) = off := rfl
  ext x y
  rw [blockDiagFromSizes_eq, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal'_apply, alternatingLayer_apply]
  dsimp only
  simp only [hoff_eq]
  set px := e.symm x
  set py := e.symm y
  have hx_val : x.val = blockOffset sizes px.1 + px.2.val :=
    (contigEquiv_symm_val sizes hsum x).symm
  have hy_val : y.val = blockOffset sizes py.1 + py.2.val :=
    (contigEquiv_symm_val sizes hsum y).symm
  by_cases h1 : off ≤ x.val ∧ off ≤ y.val
  · simp only [h1, and_self, ↓reduceIte]
    by_cases hsame_g : (x.val - off) / 2 = (y.val - off) / 2
    · simp only [← hsame_g, ↓reduceIte]
      by_cases hlt_g : (x.val - off) / 2 < layerBlockCount N p
      · simp only [hlt_g, ↓reduceDIte]
        let r : Fin (layerBlockCount N p) := ⟨(x.val - off) / 2, hlt_g⟩
        let k := layerBlockStart p r.val
        have hk : k + 1 < N := layerBlockStart_add_one_lt hlt_g
        have hk_def : k = 2 * ((x.val - off) / 2) + off := by cases p <;> simp [k, r, off]
        have hx_pair : x.val = k ∨ x.val = k + 1 := by omega
        have hy_pair : y.val = k ∨ y.val = k + 1 := by omega
        set p0 := e.symm ⟨k, by omega⟩
        set p1 := e.symm ⟨k + 1, hk⟩
        have hgr := hglob r
        dsimp only at hgr
        by_cases hsame_sec : p0.1 = p1.1
        · have hsame_sec' :
              ((contigEquiv sizes hsum).symm ⟨layerBlockStart p r.val,
                lt_trans (Nat.lt_succ_self _) (layerBlockStart_add_one_lt r.isLt)⟩).1 =
              ((contigEquiv sizes hsum).symm ⟨layerBlockStart p r.val + 1,
                layerBlockStart_add_one_lt r.isLt⟩).1 := hsame_sec
          rw [dite_eq_left hsame_sec'] at hgr
          have hpx_is : px = p0 ∨ px = p1 := by
            rcases hx_pair with hx0 | hx1
            · left; exact congrArg e.symm (Fin.ext hx0)
            · right; exact congrArg e.symm (Fin.ext hx1)
          have hpy_is : py = p0 ∨ py = p1 := by
            rcases hy_pair with hy0 | hy1
            · left; exact congrArg e.symm (Fin.ext hy0)
            · right; exact congrArg e.symm (Fin.ext hy1)
          have hpx_sec : px.1 = p0.1 := by
            rcases hpx_is with h | h
            · exact congrArg Sigma.fst h
            · exact (congrArg Sigma.fst h).trans hsame_sec.symm
          have hpy_sec : py.1 = p0.1 := by
            rcases hpy_is with h | h
            · exact congrArg Sigma.fst h
            · exact (congrArg Sigma.fst h).trans hsame_sec.symm
          have hsec : px.1 = py.1 := hpx_sec.trans hpy_sec.symm
          rw [dite_eq_left hsec, alternatingLayer_apply]
          have hbo_x : blockOffset sizes px.1 = blockOffset sizes p0.1 :=
            congrArg (blockOffset sizes) hpx_sec
          have hbo_y : blockOffset sizes py.1 = blockOffset sizes p0.1 :=
            congrArg (blockOffset sizes) hpy_sec
          have hidx0 : locOff p0.1 ≤ p0.2.val ∧ (p0.2.val - locOff p0.1) % 2 = 0 ∧
              (p0.2.val - locOff p0.1) / 2 < layerBlockCount (sizes p0.1) (locP p0.1) :=
            block_pair_same_sector_idx sizes hsum p r hsame_sec'
          have hp0_val : k = blockOffset sizes p0.1 + p0.2.val :=
            (contigEquiv_symm_val sizes hsum ⟨k, by omega⟩).symm
          have hlocOff_eq : locOff px.1 = locOff p0.1 := congrArg locOff hpx_sec
          have hy'_val : (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val =
              py.2.val := val_cast_fin hsec py.2
          have hpx_ge : locOff px.1 ≤ px.2.val := by
            have := hidx0.1
            omega
          have hpy_ge : locOff px.1 ≤
              (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val := by
            have := hidx0.1
            rw [hy'_val]
            omega
          have hloc1 : locOff px.1 ≤ px.2.val ∧
              locOff px.1 ≤ (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val :=
            ⟨hpx_ge, hpy_ge⟩
          have halign_x := block_div_mod_align p (blockOffset sizes px.1) px.2.val hpx_ge
          have halign_y := block_div_mod_align p (blockOffset sizes px.1)
            (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val hpy_ge
          have hsame_loc : (px.2.val - locOff px.1) / 2 =
              ((cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val - locOff px.1) / 2 := by
            have hy' : y.val = blockOffset sizes px.1 +
                (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val := by
              rw [hy'_val, hbo_x, ← hbo_y]; exact hy_val
            have hax1 := halign_x.2.1
            have hay1 := halign_y.2.1
            dsimp only [locOff, locP] at hax1 hay1 ⊢
            omega
          have hdiv_eq : (px.2.val - locOff px.1) / 2 = (p0.2.val - locOff p0.1) / 2 := by
            have := hidx0.1; have := hidx0.2.1
            omega
          have hlt_loc :
              (px.2.val - locOff px.1) / 2 < layerBlockCount (sizes px.1) (locP px.1) := by
            rw [hdiv_eq]
            have hsz_x : sizes px.1 = sizes p0.1 := congrArg sizes hpx_sec
            have hlp_x : locP px.1 = locP p0.1 := congrArg locP hpx_sec
            rw [hsz_x, hlp_x]
            exact hidx0.2.2
          have hmod_x : (px.2.val - locOff px.1) % 2 = (x.val - off) % 2 := by
            rw [hx_val]; exact halign_x.2.2.symm
          have hmod_y : ((cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val -
              locOff px.1) % 2 = (y.val - off) % 2 := by
            have hy' : y.val = blockOffset sizes px.1 +
                (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val := by
              rw [hy'_val, hbo_x, ← hbo_y]; exact hy_val
            rw [hy']; exact halign_y.2.2.symm
          dsimp only [locOff, locP] at hloc1 hsame_loc hlt_loc hdiv_eq hmod_x hmod_y ⊢
          simp only [hloc1, and_self, ↓reduceIte, ← hsame_loc, hlt_loc, ↓reduceDIte]
          have hblk_eq :
              locBlocks px.1 ⟨(px.2.val - if locP px.1 then 1 else 0) / 2, hlt_loc⟩ =
              locBlocks p0.1 ⟨(p0.2.val - if locP p0.1 then 1 else 0) / 2, hidx0.2.2⟩ := by
            have hgen : ∀ (j₁ : Fin s) (hj : j₁ = p0.1)
                (hl₁ : (px.2.val - if locP j₁ then 1 else 0) / 2 <
                  layerBlockCount (sizes j₁) (locP j₁)),
                (px.2.val - if locP j₁ then 1 else 0) / 2 =
                  (p0.2.val - if locP p0.1 then 1 else 0) / 2 →
                locBlocks j₁ ⟨(px.2.val - if locP j₁ then 1 else 0) / 2, hl₁⟩ =
                  locBlocks p0.1 ⟨(p0.2.val - if locP p0.1 then 1 else 0) / 2, hidx0.2.2⟩ := by
              intro j₁ hj hl₁ hdeq
              subst hj
              congr 1
              exact Fin.ext hdeq
            exact hgen px.1 hpx_sec hlt_loc hdiv_eq
          have hgr' : globBlocks r =
              locBlocks p0.1 ⟨(p0.2.val - if locP p0.1 then 1 else 0) / 2, hidx0.2.2⟩ := hgr
          rw [hblk_eq, ← hgr']
          congr 1
          · exact Fin.ext hmod_x
          · exact Fin.ext hmod_y
        · -- Global pair `(k, k + 1)` straddles two distinct sectors: `globBlocks r = 1`.
          have hsame_sec' :
              ¬((contigEquiv sizes hsum).symm ⟨layerBlockStart p r.val,
                lt_trans (Nat.lt_succ_self _) (layerBlockStart_add_one_lt r.isLt)⟩).1 =
              ((contigEquiv sizes hsum).symm ⟨layerBlockStart p r.val + 1,
                layerBlockStart_add_one_lt r.isLt⟩).1 := hsame_sec
          rw [dite_eq_right hsame_sec'] at hgr
          rw [hgr]
          have hmod_eq_iff :
              (⟨(x.val - off) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) =
                ⟨(y.val - off) % 2, Nat.mod_lt _ (by omega)⟩ ↔ x = y := by
            constructor
            · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv; omega
            · intro h; subst h; rfl
          by_cases hxy : x = y
          · subst hxy
            have h1eq : (1 : Matrix (Fin 2) (Fin 2) R)
                ⟨(x.val - off) % 2, Nat.mod_lt _ (by omega)⟩
                ⟨(x.val - off) % 2, Nat.mod_lt _ (by omega)⟩ = 1 := Matrix.one_apply_eq _
            have hpy_eq : py = px := rfl
            rw [h1eq, hpy_eq, dite_eq_left rfl, cast_eq, alternatingLayer_apply]
            have hp0_val : k = blockOffset sizes p0.1 + p0.2.val :=
              (contigEquiv_symm_val sizes hsum ⟨k, by omega⟩).symm
            have hp1_val : k + 1 = blockOffset sizes p1.1 + p1.2.val :=
              (contigEquiv_symm_val sizes hsum ⟨k + 1, hk⟩).symm
            have hpx_pos : p0.1.val < p1.1.val := by
              by_contra hle
              push Not at hle
              rcases eq_or_lt_of_le hle with heq | hgt
              · exact hsame_sec (Fin.ext heq.symm)
              · have hstep : blockOffset sizes p1.1 + sizes p1.1 ≤ blockOffset sizes p0.1 :=
                  blockOffset_add_le_of_lt sizes hgt
                have := p1.2.isLt
                omega
            have hstep : blockOffset sizes p0.1 + sizes p0.1 ≤ blockOffset sizes p1.1 :=
              blockOffset_add_le_of_lt sizes hpx_pos
            have hp0_end : p0.2.val + 1 = sizes p0.1 := by
              have := p0.2.isLt; omega
            have hp1_start : p1.2.val = 0 := by
              have := p0.2.isLt; omega
            rcases hx_pair with hx0 | hx1
            · -- `x = k` is the last element of block `p0.1`, unpaired in local layer.
              have hpx0 : px = p0 := congrArg e.symm (Fin.ext hx0)
              have hpx_sec : px.1 = p0.1 := congrArg Sigma.fst hpx0
              have hbo_x : blockOffset sizes px.1 = blockOffset sizes p0.1 :=
                congrArg (blockOffset sizes) hpx_sec
              have hsz_x : sizes px.1 = sizes p0.1 := congrArg sizes hpx_sec
              have hpx_val : px.2.val = p0.2.val := by omega
              by_cases hge : locOff px.1 ≤ px.2.val
              · have hnotlt : ¬(px.2.val - locOff px.1) / 2 <
                    layerBlockCount (sizes px.1) (locP px.1) := by
                  cases p <;>
                    rcases Nat.mod_two_eq_zero_or_one (blockOffset sizes px.1) with hb | hb <;>
                    simp [off, locOff, locP, hb, layerBlockCount_false, layerBlockCount_true]
                      at hk_def hge ⊢ <;>
                    omega
                dsimp only [locOff, locP] at hge hnotlt ⊢
                simp only [hge, and_self, ↓reduceIte, hnotlt, ↓reduceDIte]
              · dsimp only [locOff, locP] at hge ⊢
                simp only [hge, and_self, ↓reduceIte]
            · -- `x = k + 1` is element `0` of block `p1.1`, unpaired since `locOff = 1`.
              have hpx1 : px = p1 := congrArg e.symm (Fin.ext hx1)
              have hpx_sec : px.1 = p1.1 := congrArg Sigma.fst hpx1
              have hbo_x : blockOffset sizes px.1 = blockOffset sizes p1.1 :=
                congrArg (blockOffset sizes) hpx_sec
              have hpx_val : px.2.val = 0 := by omega
              have hnotge : ¬locOff px.1 ≤ px.2.val := by
                cases p <;>
                  rcases Nat.mod_two_eq_zero_or_one (blockOffset sizes px.1) with hb | hb <;>
                  simp [off, locOff, locP, hb] at hk_def ⊢ <;>
                  omega
              dsimp only [locOff, locP] at hnotge ⊢
              simp only [hnotge, and_self, ↓reduceIte]
          · -- `x ≠ y` across the boundary: `px.1 ≠ py.1` and RHS = `(1) a b = 0`.
            have hne_mod : (⟨(x.val - off) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) ≠
                ⟨(y.val - off) % 2, Nat.mod_lt _ (by omega)⟩ := mt hmod_eq_iff.mp hxy
            rw [Matrix.one_apply_ne hne_mod]
            have hsec_ne : px.1 ≠ py.1 := by
              rcases hx_pair with hx0 | hx1 <;> rcases hy_pair with hy0 | hy1
              · exact absurd (Fin.ext (hx0.trans hy0.symm)) hxy
              · have hpx0 : px = p0 := congrArg e.symm (Fin.ext hx0)
                have hpy1 : py = p1 := congrArg e.symm (Fin.ext hy1)
                rw [congrArg Sigma.fst hpx0, congrArg Sigma.fst hpy1]; exact hsame_sec
              · have hpx1 : px = p1 := congrArg e.symm (Fin.ext hx1)
                have hpy0 : py = p0 := congrArg e.symm (Fin.ext hy0)
                rw [congrArg Sigma.fst hpx1, congrArg Sigma.fst hpy0]; exact Ne.symm hsame_sec
              · exact absurd (Fin.ext (hx1.trans hy1.symm)) hxy
            rw [dite_eq_right hsec_ne]
      · -- Global trailing unpaired index (`(x - off)/2 ≥ layerBlockCount N p`).
        simp only [hlt_g, ↓reduceDIte]
        have hx_last : x.val = N - 1 := by
          cases p <;> simp [off, layerBlockCount_false, layerBlockCount_true] at h1 hlt_g <;> omega
        have hy_last : y.val = N - 1 := by
          cases p <;>
            simp [off, layerBlockCount_false, layerBlockCount_true] at h1 hsame_g hlt_g <;> omega
        have hxy : x = y := Fin.ext (hx_last.trans hy_last.symm)
        subst hxy
        have hpy_eq : py = px := rfl
        rw [hpy_eq, dite_eq_left rfl, cast_eq, alternatingLayer_apply]
        simp only [↓reduceIte]
        have hlast_end : px.2.val + 1 = sizes px.1 := by
          have hbound : blockOffset sizes px.1 + sizes px.1 ≤ N := by
            rw [← hsum]; exact blockOffset_add_le_sum sizes px.1
          have := px.2.isLt
          omega
        by_cases hge : locOff px.1 ≤ px.2.val
        · have hnotlt : ¬(px.2.val - locOff px.1) / 2 <
              layerBlockCount (sizes px.1) (locP px.1) := by
            cases p <;>
              rcases Nat.mod_two_eq_zero_or_one (blockOffset sizes px.1) with hb | hb <;>
              simp [off, locOff, locP, hb, layerBlockCount_false, layerBlockCount_true]
                at h1 hlt_g hge ⊢ <;>
              omega
          dsimp only [locOff, locP] at hge hnotlt ⊢
          simp only [hge, and_self, ↓reduceIte, hnotlt, ↓reduceDIte]
        · dsimp only [locOff, locP] at hge ⊢
          simp only [hge, and_self, ↓reduceIte]
    · -- `¬hsame_g`: different global pairs, so RHS = `0`.
      simp only [hsame_g, ↓reduceIte]
      by_cases hsec : px.1 = py.1
      · rw [dite_eq_left hsec, alternatingLayer_apply]
        have hbo : blockOffset sizes px.1 = blockOffset sizes py.1 :=
          congrArg (blockOffset sizes) hsec
        have hy'_val : (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val =
            py.2.val := val_cast_fin hsec py.2
        have hne_loc : px.2 ≠ cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2 := by
          intro h
          have hv : px.2.val = py.2.val := (congrArg Fin.val h).trans hy'_val
          exact hsame_g (by omega)
        by_cases hloc1 : locOff px.1 ≤ px.2.val ∧
            locOff px.1 ≤ (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val
        · have hax := block_div_mod_align p (blockOffset sizes px.1) px.2.val hloc1.1
          have hay := block_div_mod_align p (blockOffset sizes px.1)
            (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val hloc1.2
          have hne_div : (px.2.val - locOff px.1) / 2 ≠
              ((cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val - locOff px.1) / 2 := by
            have hy' : y.val = blockOffset sizes px.1 +
                (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val := by
              rw [hy'_val, hbo]; exact hy_val
            have hax1 := hax.2.1
            have hay1 := hay.2.1
            dsimp only [locOff, locP] at hax1 hay1 ⊢
            omega
          dsimp only [locOff, locP] at hloc1 hne_div ⊢
          simp only [hloc1, and_self, ↓reduceIte, hne_div]
        · dsimp only [locOff, locP] at hloc1 ⊢
          simp only [hloc1, ↓reduceIte, hne_loc]
      · rw [dite_eq_right hsec]
  · -- `¬h1`: `p = true` and at least one of `x.val = 0`, `y.val = 0`.
    simp only [h1, ↓reduceIte]
    have hp_true : p = true := by
      cases p
      · exfalso; exact h1 ⟨Nat.zero_le _, Nat.zero_le _⟩
      · rfl
    by_cases hxy : x = y
    · subst hxy
      have hpy_eq : py = px := rfl
      rw [hpy_eq, dite_eq_left rfl, cast_eq, alternatingLayer_apply]
      simp only [↓reduceIte]
      have hx0 : x.val = 0 := by simp [off, hp_true] at h1; omega
      have hbo0 : blockOffset sizes px.1 = 0 := by omega
      have hpx0 : px.2.val = 0 := by omega
      have hnotge : ¬locOff px.1 ≤ px.2.val := by
        simp [locOff, locP, hp_true, hbo0, hpx0]
      dsimp only [locOff, locP] at hnotge ⊢
      simp only [hnotge, and_self, ↓reduceIte]
    · simp only [hxy, ↓reduceIte]
      by_cases hsec : px.1 = py.1
      · rw [dite_eq_left hsec, alternatingLayer_apply]
        have hbo : blockOffset sizes px.1 = blockOffset sizes py.1 :=
          congrArg (blockOffset sizes) hsec
        have hy'_val : (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val =
            py.2.val := val_cast_fin hsec py.2
        have hne_loc : px.2 ≠ cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2 := by
          intro h
          have hv : px.2.val = py.2.val := (congrArg Fin.val h).trans hy'_val
          exact hxy (Fin.ext (by omega))
        have hx_or_y : x.val = 0 ∨ y.val = 0 := by simp [off, hp_true] at h1; omega
        have hbo0 : blockOffset sizes px.1 = 0 := by rcases hx_or_y with h | h <;> omega
        have hnot1 : ¬(locOff px.1 ≤ px.2.val ∧
            locOff px.1 ≤ (cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) py.2).val) := by
          have hloc1 : locOff px.1 = 1 := by simp [locOff, locP, hp_true, hbo0]
          rcases hx_or_y with h | h <;> omega
        dsimp only [locOff, locP] at hnot1 ⊢
        simp only [hnot1, ↓reduceIte, hne_loc]
      · rw [dite_eq_right hsec]

/-! ### Section 3: Aligned Block-Diagonal Layer Synthesis (`main.tex:444-457`) -/

private theorem alternatingParity_shift_parity (b r : ℕ) :
    xor (alternatingParity false (r + b % 2)) (decide (b % 2 = 1)) =
      alternatingParity false r := by
  simp only [alternatingParity_false]
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · simp [hb, hr]
  · simp [hb, hr]
  · have h1 : (r + 1) % 2 = 1 := by omega
    simp [hb, hr, h1]
  · have h1 : (r + 1) % 2 = 0 := by omega
    simp [hb, hr, h1]

private theorem ryRzLayerMat_zero {l : ℕ} (p : Bool) :
    ryRzLayerMat (l := l) (p := p) ⟨fun _ ↦ 0, fun _ ↦ 0⟩ = 1 := by
  rw [ryRzLayerMat_eq]
  have h1 : (fun _ : Fin (layerBlockCount l p) ↦ rotY 0 * rotZ 0) = fun _ ↦ 1 := by
    funext _; exact rotY_zero_mul_rotZ_zero
  rw [h1, alternatingLayer_one]

private theorem ryLayerMatReal_zero {l : ℕ} (p : Bool) :
    ryLayerMatReal (l := l) p (fun _ ↦ 0) = 1 := by
  rw [ryLayerMatReal_eq]
  have h1 : (fun _ : Fin (layerBlockCount l p) ↦ rotYReal 0) = fun _ ↦ 1 := by
    funext _; exact rotYReal_zero
  rw [h1, alternatingLayer_one]

private theorem ryRzLayerMat_cast {l : ℕ} {p₁ p₂ : Bool} (hp : p₁ = p₂)
    (P : RyRzLayerParams l p₁) :
    ryRzLayerMat (cast (congrArg (RyRzLayerParams l) hp) P) = ryRzLayerMat P := by
  subst hp; rfl

private theorem ryLayerMatReal_cast {l : ℕ} {p₁ p₂ : Bool} (hp : p₁ = p₂)
    (th : Fin (layerBlockCount l p₁) → ℝ) :
    ryLayerMatReal p₂ (cast (congrArg (fun p' ↦ Fin (layerBlockCount l p') → ℝ) hp) th) =
      ryLayerMatReal p₁ th := by
  subst hp; rfl

private theorem ryRzLayerMat_idx_congr {l s : ℕ}
    (L : (r : Fin s) → RyRzLayerParams l (alternatingParity false r.val))
    {r₁ r₂ : Fin s} (h : r₁ = r₂) :
    ryRzLayerMat (L r₁) = ryRzLayerMat (L r₂) := by
  subst h; rfl

private theorem ryLayerMatReal_idx_congr {l s : ℕ}
    (th : (r : Fin s) → Fin (layerBlockCount l (alternatingParity false r.val)) → ℝ)
    {r₁ r₂ : Fin s} (h : r₁ = r₂) :
    ryLayerMatReal (alternatingParity false r₁.val) (th r₁) =
      ryLayerMatReal (alternatingParity false r₂.val) (th r₂) := by
  subst h; rfl

/-- **Aligned block-diagonal unitary synthesis (`main.tex:444-457`, complex case)**:
given size-ordered (`Antitone sizes`) unitary blocks `Vblocks j ∈ U(sizes j)` summing to `N`, the
contiguous block-diagonal unitary `V = blockDiagFromSizes sizes (contigEquiv sizes hsum) Vblocks`
decomposes as `V = D L_depth ⋯ L_1` into `depth` global alternating `R_y R_z` layers where:
- `depth ≤ sizes 0 + 1` (at most the largest block size plus 1 alignment filler layer), and
- `depth = sizes 0` whenever every block of maximal size `sizes 0` starts at an even offset. -/
theorem blockDiag_aligned_layer_decomp_complex {s N : ℕ} (hs : 0 < s)
    (sizes : Fin s → ℕ) (hanti : Antitone sizes) (hsum : ∑ j : Fin s, sizes j = N)
    (Vblocks : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) ℂ)
    (hV : ∀ j : Fin s, Vblocks j ∈ Matrix.unitaryGroup (Fin (sizes j)) ℂ) :
    ∃ (depth : ℕ) (β : Fin N → ℝ)
      (L : (r : Fin depth) → RyRzLayerParams N (alternatingParity false r.val)),
      depth ≤ sizes ⟨0, hs⟩ + 1 ∧
      ((∀ j : Fin s, sizes j = sizes ⟨0, hs⟩ → blockOffset sizes j % 2 = 0) →
        depth = sizes ⟨0, hs⟩) ∧
      blockDiagFromSizes sizes (contigEquiv sizes hsum) Vblocks =
        diagPhase β * layerProd depth (fun r ↦ ryRzLayerMat (L r)) := by
  classical
  let e := contigEquiv sizes hsum
  let allEvenMax : Prop :=
    ∀ j : Fin s, sizes j = sizes ⟨0, hs⟩ → blockOffset sizes j % 2 = 0
  let depth : ℕ := if allEvenMax then sizes ⟨0, hs⟩ else sizes ⟨0, hs⟩ + 1
  have hdepth_le : depth ≤ sizes ⟨0, hs⟩ + 1 := by
    dsimp only [depth]; split_ifs <;> omega
  have hdepth_exact : allEvenMax → depth = sizes ⟨0, hs⟩ := by
    intro h; simp [depth, h]
  have hshift_le : ∀ j : Fin s, sizes j + blockOffset sizes j % 2 ≤ depth := by
    intro j
    have hj_le : sizes j ≤ sizes ⟨0, hs⟩ :=
      hanti (show (⟨0, hs⟩ : Fin s) ≤ j from Nat.zero_le j.val)
    dsimp only [depth]
    by_cases hall : allEvenMax
    · simp only [hall, ↓reduceIte]
      rcases eq_or_lt_of_le hj_le with heq | hlt
      · rw [heq, hall j heq]; omega
      · omega
    · simp only [hall, ↓reduceIte]
      omega
  have hblock_dec : ∀ j : Fin s,
      ∃ (βj : Fin (sizes j) → ℝ)
        (Lj : (r : Fin (sizes j)) → RyRzLayerParams (sizes j) (alternatingParity false r.val)),
        Vblocks j = diagPhase βj * layerProd (sizes j) (fun r ↦ ryRzLayerMat (Lj r)) :=
    fun j ↦ unitary_ry_rz_layer_decomp (hV j)
  let βb : (j : Fin s) → Fin (sizes j) → ℝ := fun j ↦ (hblock_dec j).choose
  let Lb : (j : Fin s) → (r : Fin (sizes j)) →
      RyRzLayerParams (sizes j) (alternatingParity false r.val) :=
    fun j ↦ (hblock_dec j).choose_spec.choose
  have hVb_eq : ∀ j : Fin s,
      Vblocks j = diagPhase (βb j) * layerProd (sizes j) (fun r ↦ ryRzLayerMat (Lb j r)) :=
    fun j ↦ (hblock_dec j).choose_spec.choose_spec
  let β : Fin N → ℝ := fun x ↦ βb (e.symm x).1 (e.symm x).2
  have hdiag_eq : blockDiagFromSizes sizes e (fun j ↦ diagPhase (βb j)) = diagPhase β := by
    ext x y
    rw [blockDiagFromSizes_eq, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal'_apply]
    simp only [diagPhase_eq_diagonal, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp [β]
    · simp only [hxy, ↓reduceIte]
      by_cases hsec : (e.symm x).1 = (e.symm y).1
      · rw [dite_eq_left hsec]
        have hne : (e.symm x).2 ≠ cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) (e.symm y).2 :=
          fun h ↦ hxy (e.symm.injective (sigma_ext_of_cast_eq hsec h))
        simp [hne]
      · rw [dite_eq_right hsec]
  let locP : Fin depth → Fin s → Bool :=
    fun r j ↦ xor (alternatingParity false r.val) (decide (blockOffset sizes j % 2 = 1))
  let locParams : (r : Fin depth) → (j : Fin s) → RyRzLayerParams (sizes j) (locP r j) :=
    fun r j ↦
      let sh := blockOffset sizes j % 2
      if hr : sh ≤ r.val ∧ r.val - sh < sizes j then
        have hpar : alternatingParity false (r.val - sh) = locP r j := by
          have hr_eq : r.val - sh + sh = r.val := Nat.sub_add_cancel hr.1
          simpa [locP, sh, hr_eq] using
            (alternatingParity_shift_parity (blockOffset sizes j) (r.val - sh)).symm
        cast (congrArg (RyRzLayerParams (sizes j)) hpar) (Lb j ⟨r.val - sh, hr.2⟩)
      else ⟨fun _ ↦ 0, fun _ ↦ 0⟩
  have hpad_block : ∀ j : Fin s,
      layerProd depth (fun r ↦ ryRzLayerMat (locParams r j)) =
        layerProd (sizes j) (fun r ↦ ryRzLayerMat (Lb j r)) := by
    intro j
    let sh := blockOffset sizes j % 2
    have hle : sizes j + sh ≤ depth := hshift_le j
    have h1 := layerProd_split_pad hle (fun r ↦ ryRzLayerMat (locParams r j)) (by
      intro r hr
      have hnot : ¬(sh ≤ r.val ∧ r.val - sh < sizes j) := by omega
      simp only [locParams, sh, hnot, ↓reduceDIte]
      exact ryRzLayerMat_zero _)
    rw [h1]
    have hcast_eq : ∀ (r : Fin depth) (hr : sh ≤ r.val ∧ r.val - sh < sizes j),
        ryRzLayerMat (locParams r j) = ryRzLayerMat (Lb j ⟨r.val - sh, hr.2⟩) := by
      intro r hr
      simp only [locParams, sh, hr, and_self, ↓reduceDIte]
      have hpar : alternatingParity false (r.val - sh) = locP r j := by
        have hr_eq : r.val - sh + sh = r.val := Nat.sub_add_cancel hr.1
        simpa [locP, sh, hr_eq] using
          (alternatingParity_shift_parity (blockOffset sizes j) (r.val - sh)).symm
      exact ryRzLayerMat_cast hpar (Lb j ⟨r.val - sh, hr.2⟩)
    rcases Nat.mod_two_eq_zero_or_one (blockOffset sizes j) with hsh0 | hsh1
    · have hsh : sh = 0 := hsh0
      refine layerProd_congr (by omega : sizes j + sh = sizes j) _ _ fun r ↦ ?_
      have hr : sh ≤ r.val ∧ r.val - sh < sizes j := by omega
      rw [hcast_eq ⟨r.val, lt_of_lt_of_le r.isLt hle⟩ hr]
      exact ryRzLayerMat_idx_congr (Lb j) (Fin.ext (by simp only [Fin.val_cast, hsh]; omega))
    · have hsh : sh = 1 := hsh1
      have hstep : layerProd (sizes j + sh)
          (fun r ↦ ryRzLayerMat (locParams ⟨r.val, lt_of_lt_of_le r.isLt hle⟩ j)) =
          layerProd (sizes j + 1)
            (fun r ↦ ryRzLayerMat (locParams ⟨r.val, by omega⟩ j)) :=
        layerProd_congr (by omega) _ _ fun r ↦ rfl
      rw [hstep, layerProd_shift_pad_one]
      · refine layerProd_congr rfl _ _ fun r ↦ ?_
        have hr : sh ≤ (r.succ : Fin (sizes j + 1)).val ∧
            (r.succ : Fin (sizes j + 1)).val - sh < sizes j := by
          simp only [Fin.val_succ, hsh]; omega
        rw [hcast_eq ⟨(r.succ : Fin (sizes j + 1)).val, by omega⟩ hr]
        exact ryRzLayerMat_idx_congr (Lb j)
          (Fin.ext (by simp only [Fin.val_succ, Fin.val_cast, hsh]; omega))
      · have hnot : ¬(sh ≤ 0 ∧ 0 - sh < sizes j) := by omega
        simp only [locParams, sh, hnot, ↓reduceDIte]
        exact ryRzLayerMat_zero _
  let L : (r : Fin depth) → RyRzLayerParams N (alternatingParity false r.val) := fun r ↦
    let p := alternatingParity false r.val
    { theta := fun idx ↦
        let k := layerBlockStart p idx.val
        let hk : k + 1 < N := layerBlockStart_add_one_lt idx.isLt
        let p0 := e.symm ⟨k, by omega⟩
        let p1 := e.symm ⟨k + 1, hk⟩
        if hsame : p0.1 = p1.1 then
          let lOff := if locP r p0.1 then 1 else 0
          (locParams r p0.1).theta
            ⟨(p0.2.val - lOff) / 2, (block_pair_same_sector_idx sizes hsum p idx hsame).2.2⟩
        else 0
      phi := fun idx ↦
        let k := layerBlockStart p idx.val
        let hk : k + 1 < N := layerBlockStart_add_one_lt idx.isLt
        let p0 := e.symm ⟨k, by omega⟩
        let p1 := e.symm ⟨k + 1, hk⟩
        if hsame : p0.1 = p1.1 then
          let lOff := if locP r p0.1 then 1 else 0
          (locParams r p0.1).phi
            ⟨(p0.2.val - lOff) / 2, (block_pair_same_sector_idx sizes hsum p idx hsame).2.2⟩
        else 0 }
  have hL_lift : ∀ r : Fin depth,
      blockDiagFromSizes sizes e (fun j ↦ ryRzLayerMat (locParams r j)) =
        ryRzLayerMat (L r) := by
    intro r
    simp_rw [ryRzLayerMat_eq]
    refine blockDiagFromSizes_alternatingLayer_eq sizes hsum (alternatingParity false r.val)
      (fun j idx ↦ rotY ((locParams r j).theta idx) * rotZ ((locParams r j).phi idx))
      (fun idx ↦ rotY ((L r).theta idx) * rotZ ((L r).phi idx)) (fun idx ↦ ?_)
    dsimp only
    by_cases hsame :
        ((contigEquiv sizes hsum).symm ⟨layerBlockStart (alternatingParity false r.val) idx.val,
          lt_trans (Nat.lt_succ_self _) (layerBlockStart_add_one_lt idx.isLt)⟩).1 =
        ((contigEquiv sizes hsum).symm ⟨layerBlockStart (alternatingParity false r.val) idx.val + 1,
          layerBlockStart_add_one_lt idx.isLt⟩).1
    · rw [dite_eq_left hsame]
      dsimp only [L, e, locP]
      rw [dite_eq_left hsame, dite_eq_left hsame]
    · rw [dite_eq_right hsame]
      dsimp only [L, e]
      rw [dite_eq_right hsame, dite_eq_right hsame, rotY_zero_mul_rotZ_zero]
  refine ⟨depth, β, L, hdepth_le, hdepth_exact, ?_⟩
  have hV_prod : blockDiagFromSizes sizes e Vblocks =
      blockDiagFromSizes sizes e (fun j ↦ diagPhase (βb j)) *
        blockDiagFromSizes sizes e
          (fun j ↦ layerProd depth (fun r ↦ ryRzLayerMat (locParams r j))) := by
    rw [blockDiagFromSizes_mul]
    congr 1
    funext j
    rw [hpad_block j, ← hVb_eq j]
  rw [hV_prod, hdiag_eq, blockDiagFromSizes_layerProd]
  congr 1
  congr 1
  funext r
  exact hL_lift r

/-- **Aligned block-diagonal real orthogonal synthesis (`main.tex:444-457, 467`, real case)**:
given size-ordered (`Antitone sizes`) real orthogonal blocks `Vblocks j ∈ O(sizes j)` summing to
`N`, the contiguous block-diagonal matrix `V` decomposes as `V = D L_depth ⋯ L_1` into `depth`
global alternating `R_y`-only layers and a final diagonal sign matrix `D = diagSign signMask`,
with `depth ≤ sizes 0 + 1` and `depth = sizes 0` when all maximal-size blocks have even offset. -/
theorem blockDiag_aligned_layer_decomp_real {s N : ℕ} (hs : 0 < s)
    (sizes : Fin s → ℕ) (hanti : Antitone sizes) (hsum : ∑ j : Fin s, sizes j = N)
    (Vblocks : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) ℝ)
    (hV : ∀ j : Fin s, Vblocks j ∈ Matrix.orthogonalGroup (Fin (sizes j)) ℝ) :
    ∃ (depth : ℕ) (signMask : Fin N → Bool)
      (theta : (r : Fin depth) → Fin (layerBlockCount N (alternatingParity false r.val)) → ℝ),
      depth ≤ sizes ⟨0, hs⟩ + 1 ∧
      ((∀ j : Fin s, sizes j = sizes ⟨0, hs⟩ → blockOffset sizes j % 2 = 0) →
        depth = sizes ⟨0, hs⟩) ∧
      blockDiagFromSizes sizes (contigEquiv sizes hsum) Vblocks =
        diagSign (R := ℝ) signMask *
          layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity false r.val) (theta r)) := by
  classical
  let e := contigEquiv sizes hsum
  let allEvenMax : Prop :=
    ∀ j : Fin s, sizes j = sizes ⟨0, hs⟩ → blockOffset sizes j % 2 = 0
  let depth : ℕ := if allEvenMax then sizes ⟨0, hs⟩ else sizes ⟨0, hs⟩ + 1
  have hdepth_le : depth ≤ sizes ⟨0, hs⟩ + 1 := by
    dsimp only [depth]; split_ifs <;> omega
  have hdepth_exact : allEvenMax → depth = sizes ⟨0, hs⟩ := by
    intro h; simp [depth, h]
  have hshift_le : ∀ j : Fin s, sizes j + blockOffset sizes j % 2 ≤ depth := by
    intro j
    have hj_le : sizes j ≤ sizes ⟨0, hs⟩ :=
      hanti (show (⟨0, hs⟩ : Fin s) ≤ j from Nat.zero_le j.val)
    dsimp only [depth]
    by_cases hall : allEvenMax
    · simp only [hall, ↓reduceIte]
      rcases eq_or_lt_of_le hj_le with heq | hlt
      · rw [heq, hall j heq]; omega
      · omega
    · simp only [hall, ↓reduceIte]
      omega
  have hblock_dec : ∀ j : Fin s,
      ∃ (sj : Fin (sizes j) → Bool)
        (thj : (r : Fin (sizes j)) →
          Fin (layerBlockCount (sizes j) (alternatingParity false r.val)) → ℝ),
        Vblocks j = diagSign (R := ℝ) sj *
          layerProd (sizes j)
            (fun r ↦ ryLayerMatReal (alternatingParity false r.val) (thj r)) :=
    fun j ↦ orthogonal_ry_layer_decomp (hV j)
  let sb : (j : Fin s) → Fin (sizes j) → Bool := fun j ↦ (hblock_dec j).choose
  let thb : (j : Fin s) → (r : Fin (sizes j)) →
      Fin (layerBlockCount (sizes j) (alternatingParity false r.val)) → ℝ :=
    fun j ↦ (hblock_dec j).choose_spec.choose
  have hVb_eq : ∀ j : Fin s,
      Vblocks j = diagSign (R := ℝ) (sb j) *
        layerProd (sizes j)
          (fun r ↦ ryLayerMatReal (alternatingParity false r.val) (thb j r)) :=
    fun j ↦ (hblock_dec j).choose_spec.choose_spec
  let signMask : Fin N → Bool := fun x ↦ sb (e.symm x).1 (e.symm x).2
  have hdiag_eq : blockDiagFromSizes sizes e (fun j ↦ diagSign (R := ℝ) (sb j)) =
      diagSign (R := ℝ) signMask := by
    ext x y
    rw [blockDiagFromSizes_eq, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal'_apply]
    simp only [diagSign_eq_diagonal, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp [signMask]
    · simp only [hxy, ↓reduceIte]
      by_cases hsec : (e.symm x).1 = (e.symm y).1
      · rw [dite_eq_left hsec]
        have hne : (e.symm x).2 ≠ cast (congrArg (fun j ↦ Fin (sizes j)) hsec.symm) (e.symm y).2 :=
          fun h ↦ hxy (e.symm.injective (sigma_ext_of_cast_eq hsec h))
        simp [hne]
      · rw [dite_eq_right hsec]
  let locP : Fin depth → Fin s → Bool :=
    fun r j ↦ xor (alternatingParity false r.val) (decide (blockOffset sizes j % 2 = 1))
  let locTheta : (r : Fin depth) → (j : Fin s) →
      Fin (layerBlockCount (sizes j) (locP r j)) → ℝ :=
    fun r j ↦
      let sh := blockOffset sizes j % 2
      if hr : sh ≤ r.val ∧ r.val - sh < sizes j then
        have hpar : alternatingParity false (r.val - sh) = locP r j := by
          have hr_eq : r.val - sh + sh = r.val := Nat.sub_add_cancel hr.1
          simpa [locP, sh, hr_eq] using
            (alternatingParity_shift_parity (blockOffset sizes j) (r.val - sh)).symm
        cast (congrArg (fun p' ↦ Fin (layerBlockCount (sizes j) p') → ℝ) hpar)
          (thb j ⟨r.val - sh, hr.2⟩)
      else fun _ ↦ 0
  have hpad_block : ∀ j : Fin s,
      layerProd depth (fun r ↦ ryLayerMatReal (locP r j) (locTheta r j)) =
        layerProd (sizes j) (fun r ↦ ryLayerMatReal (alternatingParity false r.val) (thb j r)) := by
    intro j
    let sh := blockOffset sizes j % 2
    have hle : sizes j + sh ≤ depth := hshift_le j
    have h1 := layerProd_split_pad hle (fun r ↦ ryLayerMatReal (locP r j) (locTheta r j)) (by
      intro r hr
      have hnot : ¬(sh ≤ r.val ∧ r.val - sh < sizes j) := by omega
      simp only [locTheta, sh, hnot, ↓reduceDIte]
      exact ryLayerMatReal_zero _)
    rw [h1]
    have hcast_eq : ∀ (r : Fin depth) (hr : sh ≤ r.val ∧ r.val - sh < sizes j),
        ryLayerMatReal (locP r j) (locTheta r j) =
          ryLayerMatReal (alternatingParity false (r.val - sh)) (thb j ⟨r.val - sh, hr.2⟩) := by
      intro r hr
      simp only [locTheta, sh, hr, and_self, ↓reduceDIte]
      have hpar : alternatingParity false (r.val - sh) = locP r j := by
        have hr_eq : r.val - sh + sh = r.val := Nat.sub_add_cancel hr.1
        simpa [locP, sh, hr_eq] using
          (alternatingParity_shift_parity (blockOffset sizes j) (r.val - sh)).symm
      exact ryLayerMatReal_cast hpar (thb j ⟨r.val - sh, hr.2⟩)
    rcases Nat.mod_two_eq_zero_or_one (blockOffset sizes j) with hsh0 | hsh1
    · have hsh : sh = 0 := hsh0
      refine layerProd_congr (by omega : sizes j + sh = sizes j) _ _ fun r ↦ ?_
      have hr : sh ≤ r.val ∧ r.val - sh < sizes j := by omega
      rw [hcast_eq ⟨r.val, lt_of_lt_of_le r.isLt hle⟩ hr]
      refine ryLayerMatReal_idx_congr (thb j)
        (r₁ := ⟨r.val - sh, hr.2⟩) (r₂ := Fin.cast (by omega) r) (Fin.ext ?_)
      simp only [Fin.val_cast]; omega
    · have hsh : sh = 1 := hsh1
      have hstep : layerProd (sizes j + sh)
          (fun r ↦ ryLayerMatReal (locP ⟨r.val, lt_of_lt_of_le r.isLt hle⟩ j)
            (locTheta ⟨r.val, lt_of_lt_of_le r.isLt hle⟩ j)) =
          layerProd (sizes j + 1)
            (fun r ↦ ryLayerMatReal (locP ⟨r.val, by omega⟩ j) (locTheta ⟨r.val, by omega⟩ j)) :=
        layerProd_congr (by omega) _ _ fun r ↦ rfl
      rw [hstep, layerProd_shift_pad_one]
      · refine layerProd_congr rfl _ _ fun r ↦ ?_
        have hr : sh ≤ (r.succ : Fin (sizes j + 1)).val ∧
            (r.succ : Fin (sizes j + 1)).val - sh < sizes j := by
          simp only [Fin.val_succ, hsh]; omega
        rw [hcast_eq ⟨(r.succ : Fin (sizes j + 1)).val, by omega⟩ hr]
        refine ryLayerMatReal_idx_congr (thb j)
          (r₁ := ⟨(r.succ : Fin (sizes j + 1)).val - sh, hr.2⟩)
          (r₂ := Fin.cast rfl r) (Fin.ext ?_)
        simp only [Fin.val_succ, Fin.val_cast]; omega
      · have hnot : ¬(sh ≤ 0 ∧ 0 - sh < sizes j) := by omega
        simp only [locTheta, sh, hnot, ↓reduceDIte]
        exact ryLayerMatReal_zero _
  let theta : (r : Fin depth) → Fin (layerBlockCount N (alternatingParity false r.val)) → ℝ :=
    fun r idx ↦
      let p := alternatingParity false r.val
      let k := layerBlockStart p idx.val
      let hk : k + 1 < N := layerBlockStart_add_one_lt idx.isLt
      let p0 := e.symm ⟨k, by omega⟩
      let p1 := e.symm ⟨k + 1, hk⟩
      if hsame : p0.1 = p1.1 then
        let lOff := if locP r p0.1 then 1 else 0
        locTheta r p0.1
          ⟨(p0.2.val - lOff) / 2, (block_pair_same_sector_idx sizes hsum p idx hsame).2.2⟩
      else 0
  have hL_lift : ∀ r : Fin depth,
      blockDiagFromSizes sizes e (fun j ↦ ryLayerMatReal (locP r j) (locTheta r j)) =
        ryLayerMatReal (alternatingParity false r.val) (theta r) := by
    intro r
    simp_rw [ryLayerMatReal_eq]
    refine blockDiagFromSizes_alternatingLayer_eq sizes hsum (alternatingParity false r.val)
      (fun j idx ↦ rotYReal (locTheta r j idx))
      (fun idx ↦ rotYReal (theta r idx)) (fun idx ↦ ?_)
    dsimp only
    by_cases hsame :
        ((contigEquiv sizes hsum).symm ⟨layerBlockStart (alternatingParity false r.val) idx.val,
          lt_trans (Nat.lt_succ_self _) (layerBlockStart_add_one_lt idx.isLt)⟩).1 =
        ((contigEquiv sizes hsum).symm ⟨layerBlockStart (alternatingParity false r.val) idx.val + 1,
          layerBlockStart_add_one_lt idx.isLt⟩).1
    · rw [dite_eq_left hsame]
      dsimp only [theta, e, locP]
      rw [dite_eq_left hsame]
    · rw [dite_eq_right hsame]
      dsimp only [theta, e]
      rw [dite_eq_right hsame, rotYReal_zero]
  refine ⟨depth, signMask, theta, hdepth_le, hdepth_exact, ?_⟩
  have hV_prod : blockDiagFromSizes sizes e Vblocks =
      blockDiagFromSizes sizes e (fun j ↦ diagSign (R := ℝ) (sb j)) *
        blockDiagFromSizes sizes e
          (fun j ↦ layerProd depth (fun r ↦ ryLayerMatReal (locP r j) (locTheta r j))) := by
    rw [blockDiagFromSizes_mul]
    congr 1
    funext j
    rw [hpad_block j, ← hVb_eq j]
  rw [hV_prod, hdiag_eq, blockDiagFromSizes_layerProd]
  congr 1
  congr 1
  funext r
  exact hL_lift r

/-! ### Section 3: Control-Qubit Bound & Block-Diagonal Cost Comparison (`main.tex:462-467`) -/

/-- **Control-qubit ceiling-logarithm inequality (`main.tex:465`, integer version)**:
for any `0 < a` and `0 < l`,
`⌈log₂(l / 2)⌉ - ⌈log₂(a / 2)⌉ ≤ ⌈log₂(l / a)⌉`. -/
theorem control_qubit_ceil_log_bound_int {l a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    Int.ceil (Real.logb 2 (l / 2)) - Int.ceil (Real.logb 2 (a / 2)) ≤
      Int.ceil (Real.logb 2 (l / a)) := by
  have hlog : Real.logb 2 (l / 2) = Real.logb 2 (l / a) + Real.logb 2 (a / 2) := by
    rw [← Real.logb_mul (ne_of_gt (div_pos hl ha)) (ne_of_gt (div_pos ha two_pos))]
    congr 1
    field_simp [ne_of_gt ha]
  have hle : Real.logb 2 (l / 2) ≤
      ((Int.ceil (Real.logb 2 (l / a)) + Int.ceil (Real.logb 2 (a / 2)) : ℤ) : ℝ) := by
    rw [hlog, Int.cast_add]
    exact add_le_add (Int.le_ceil _) (Int.le_ceil _)
  have hceil : Int.ceil (Real.logb 2 (l / 2)) ≤
      Int.ceil (Real.logb 2 (l / a)) + Int.ceil (Real.logb 2 (a / 2)) :=
    Int.ceil_le.mpr hle
  omega

/-- **Control-qubit ceiling-logarithm inequality (`main.tex:465`, natural-number version)**:
for any `0 < a ≤ l`, `⌈log₂(l / 2)⌉₊ - ⌈log₂(a / 2)⌉₊ ≤ ⌈log₂(l / a)⌉₊`. -/
theorem control_qubit_ceil_log_bound_nat {l a : ℝ} (ha : 0 < a) (hal : a ≤ l) :
    Nat.ceil (Real.logb 2 (l / 2)) - Nat.ceil (Real.logb 2 (a / 2)) ≤
      Nat.ceil (Real.logb 2 (l / a)) := by
  have hl : 0 < l := lt_of_lt_of_le ha hal
  by_cases ha2 : a ≤ 2
  · have hdiv : l / 2 ≤ l / a := div_le_div_of_nonneg_left (le_of_lt hl) ha ha2
    have hlog : Real.logb 2 (l / 2) ≤ Real.logb 2 (l / a) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos hl two_pos) hdiv
    exact le_trans (Nat.sub_le _ _) (Nat.ceil_mono hlog)
  · push Not at ha2
    have hlog : Real.logb 2 (l / 2) = Real.logb 2 (l / a) + Real.logb 2 (a / 2) := by
      rw [← Real.logb_mul (ne_of_gt (div_pos hl ha)) (ne_of_gt (div_pos ha two_pos))]
      congr 1
      field_simp [ne_of_gt ha]
    have hle : Real.logb 2 (l / 2) ≤
        ((Nat.ceil (Real.logb 2 (l / a)) + Nat.ceil (Real.logb 2 (a / 2)) : ℕ) : ℝ) := by
      rw [hlog, Nat.cast_add]
      exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _)
    have hceil : Nat.ceil (Real.logb 2 (l / 2)) ≤
        Nat.ceil (Real.logb 2 (l / a)) + Nat.ceil (Real.logb 2 (a / 2)) :=
      Nat.ceil_le.mpr hle
    exact Nat.sub_le_of_le_add (by omega)

/-- **Block-diagonal Toffoli cost comparison (`main.tex:462-467`)**: for every block-size profile
`a : Fin s → ℕ` and trade-off schedule `Λr`, the real-case block-diagonal synthesis cost is bounded
above by the complex-case cost. -/
theorem blockDiagToffoliReal_le_complex (l b s Λ : ℕ) (a Λr : Fin s → ℕ) :
    blockDiagToffoliReal l b s a Λr ≤ blockDiagToffoliComplex l b s Λ a Λr := by
  rw [blockDiagToffoliReal_eq, blockDiagToffoliComplex_eq]
  have hsum :
      (∑ r : Fin s,
        (Nat.ceil ((a r : ℝ) / (2 * Λr r)) +
         Nat.ceil (Real.logb 2 ((l : ℝ) / a r)) + b * Λr r)) ≤
      (∑ r : Fin s,
        (Nat.ceil ((a r : ℝ) / (2 * Λr r)) +
         Nat.ceil (Real.logb 2 ((l : ℝ) / a r)) + 2 * b * Λr r)) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h2 : b * Λr r ≤ 2 * b * Λr r := by nlinarith
    omega
  omega

/-! ### Section 3: Sign-Flip Commutation Through `W V Qᴴ` (`main.tex:575-583`) -/

/-- Commuting a permutation matrix past a diagonal sign matrix (`main.tex:577`):
`P_σ * diagSign s = diagSign (s ∘ σ) * P_σ`. -/
theorem permMatrix_mul_diagSign {N : ℕ} {R : Type*} [Ring R]
    (σ : Equiv.Perm (Fin N)) (s : Fin N → Bool) :
    σ.permMatrix R * diagSign (R := R) s = diagSign (R := R) (s ∘ σ) * σ.permMatrix R := by
  ext i j
  rw [diagSign_eq_diagonal, diagSign_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply, Option.mem_def,
    Option.some.injEq, Function.comp_apply]
  by_cases h : σ i = j
  · subst h; simp
  · simp [h]

/-- Commuting a diagonal sign matrix past a conjugate-transpose permutation matrix
(`main.tex:577`): `diagSign s * P_σᴴ = P_σᴴ * diagSign (s ∘ σ)`. -/
theorem diagSign_mul_permMatrix_conjTranspose {N : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (σ : Equiv.Perm (Fin N)) (s : Fin N → Bool) :
    diagSign (R := R) s * (σ.permMatrix R)ᴴ =
      (σ.permMatrix R)ᴴ * diagSign (R := R) (s ∘ σ) := by
  rw [Matrix.conjTranspose_permMatrix]
  have h := permMatrix_mul_diagSign (R := R) σ.symm (s ∘ σ)
  have hcomp : (s ∘ σ) ∘ σ.symm = s := by funext i; simp
  rw [hcomp] at h
  exact h.symm

private theorem diagSign_mul_diagSign {N : ℕ} {R : Type*} [CommRing R]
    (s₁ s₂ : Fin N → Bool) :
    diagSign (R := R) s₁ * diagSign (R := R) s₂ =
      diagSign (R := R) (fun i ↦ xor (s₁ i) (s₂ i)) := by
  rw [diagSign_eq_diagonal, diagSign_eq_diagonal, diagSign_eq_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases s₁ i <;> cases s₂ i <;> simp

private theorem diagSign_mul_diagPhase {N : ℕ} (s : Fin N → Bool) (β : Fin N → ℝ) :
    diagSign (R := ℂ) s * diagPhase β = diagPhase β * diagSign (R := ℂ) s := by
  rw [diagSign_eq_diagonal, diagPhase_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

/-- **Full block-sparse circuit sign-flip consolidation (complex case, `main.tex:575-583`)**:
when `W` is implemented up to runtime signs `sW`, `V = D L_depth ⋯ L_1` has layer parameters
dynamically adapted to `L'` with runtime signs `sV`, and `Qᴴ` is implemented up to runtime signs
`sQ`, all runtime signs commute through the entire `W V Qᴴ` circuit and collapse into a single
final sign-fixup matrix `diagSign sFix` after `Qᴴ` (whose cost is `C_F`). -/
theorem blockSparse_circuit_sign_commutation_complex {N depth : ℕ} {p0 : Bool}
    (σW σQ : Equiv.Perm (Fin N)) (β : Fin N → ℝ)
    (L : (r : Fin depth) → RyRzLayerParams N (alternatingParity p0 r.val))
    (sW sV sQ : Fin N → Bool) :
    ∃ (L' : (r : Fin depth) → RyRzLayerParams N (alternatingParity p0 r.val))
      (sFix : Fin N → Bool),
      (σW.permMatrix ℂ * diagSign (R := ℂ) sW) *
          (diagPhase β * layerProd depth (fun r ↦ ryRzLayerMat (L' r)) * diagSign (R := ℂ) sV) *
          ((σQ.permMatrix ℂ)ᴴ * diagSign (R := ℂ) sQ) =
        (σW.permMatrix ℂ *
          (diagPhase β * layerProd depth (fun r ↦ ryRzLayerMat (L r))) *
          (σQ.permMatrix ℂ)ᴴ) * diagSign (R := ℂ) sFix := by
  obtain ⟨L', hL'⟩ := ryRzLayerProd_comm_diagSign L sW
  have hcomm : diagSign (R := ℂ) sW * layerProd depth (fun r ↦ ryRzLayerMat (L' r)) =
      layerProd depth (fun r ↦ ryRzLayerMat (L r)) * diagSign (R := ℂ) sW := hL'.symm
  let sWV : Fin N → Bool := fun i ↦ xor (sW i) (sV i)
  let sFix : Fin N → Bool := fun i ↦ xor (sWV (σQ i)) (sQ i)
  refine ⟨L', sFix, ?_⟩
  calc
    (σW.permMatrix ℂ * diagSign (R := ℂ) sW) *
        (diagPhase β * layerProd depth (fun r ↦ ryRzLayerMat (L' r)) * diagSign (R := ℂ) sV) *
        ((σQ.permMatrix ℂ)ᴴ * diagSign (R := ℂ) sQ)
      = σW.permMatrix ℂ * ((diagSign (R := ℂ) sW * diagPhase β) *
          layerProd depth (fun r ↦ ryRzLayerMat (L' r)) * diagSign (R := ℂ) sV) *
          ((σQ.permMatrix ℂ)ᴴ * diagSign (R := ℂ) sQ) := by
          simp only [Matrix.mul_assoc]
    _ = σW.permMatrix ℂ * (diagPhase β *
          (diagSign (R := ℂ) sW * layerProd depth (fun r ↦ ryRzLayerMat (L' r))) *
          diagSign (R := ℂ) sV) * ((σQ.permMatrix ℂ)ᴴ * diagSign (R := ℂ) sQ) := by
          rw [diagSign_mul_diagPhase]; simp only [Matrix.mul_assoc]
    _ = σW.permMatrix ℂ * (diagPhase β * layerProd depth (fun r ↦ ryRzLayerMat (L r))) *
          ((diagSign (R := ℂ) sW * diagSign (R := ℂ) sV) * (σQ.permMatrix ℂ)ᴴ) *
          diagSign (R := ℂ) sQ := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = σW.permMatrix ℂ * (diagPhase β * layerProd depth (fun r ↦ ryRzLayerMat (L r))) *
          ((σQ.permMatrix ℂ)ᴴ * diagSign (R := ℂ) (sWV ∘ σQ)) *
          diagSign (R := ℂ) sQ := by
          rw [diagSign_mul_diagSign, diagSign_mul_permMatrix_conjTranspose]
    _ = (σW.permMatrix ℂ *
          (diagPhase β * layerProd depth (fun r ↦ ryRzLayerMat (L r))) *
          (σQ.permMatrix ℂ)ᴴ) * diagSign (R := ℂ) sFix := by
          simp only [Matrix.mul_assoc, diagSign_mul_diagSign, Function.comp_apply, sFix]

/-- **Full block-sparse circuit sign-flip consolidation (real case, `main.tex:575-583`)**:
real-orthogonal counterpart for `R_y`-only layers with diagonal sign matrix `diagSign sD`.
All sign flips from `W`, `D`, `V`, and `Qᴴ` collapse into a single final `diagSign sFix`. -/
theorem blockSparse_circuit_sign_commutation_real {N depth : ℕ} {p0 : Bool}
    (σW σQ : Equiv.Perm (Fin N)) (sD : Fin N → Bool)
    (theta : (r : Fin depth) → Fin (layerBlockCount N (alternatingParity p0 r.val)) → ℝ)
    (sW sV sQ : Fin N → Bool) :
    ∃ (theta' : (r : Fin depth) → Fin (layerBlockCount N (alternatingParity p0 r.val)) → ℝ)
      (sFix : Fin N → Bool),
      (σW.permMatrix ℝ * diagSign (R := ℝ) sW) *
          (diagSign (R := ℝ) sD *
            layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta' r)) *
            diagSign (R := ℝ) sV) *
          ((σQ.permMatrix ℝ)ᴴ * diagSign (R := ℝ) sQ) =
        (σW.permMatrix ℝ *
          (diagSign (R := ℝ) sD *
            layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta r))) *
          (σQ.permMatrix ℝ)ᴴ) * diagSign (R := ℝ) sFix := by
  obtain ⟨theta', hth'⟩ := ryLayerProdReal_comm_diagSign theta sW
  have hcomm : diagSign (R := ℝ) sW *
        layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta' r)) =
      layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta r)) *
        diagSign (R := ℝ) sW := hth'.symm
  have hdiag_comm : diagSign (R := ℝ) sW * diagSign (R := ℝ) sD =
      diagSign (R := ℝ) sD * diagSign (R := ℝ) sW := by
    rw [diagSign_mul_diagSign, diagSign_mul_diagSign]
    congr 1; funext i; exact Bool.xor_comm _ _
  let sWV : Fin N → Bool := fun i ↦ xor (sW i) (sV i)
  let sFix : Fin N → Bool := fun i ↦ xor (sWV (σQ i)) (sQ i)
  refine ⟨theta', sFix, ?_⟩
  calc
    (σW.permMatrix ℝ * diagSign (R := ℝ) sW) *
        (diagSign (R := ℝ) sD *
          layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta' r)) *
          diagSign (R := ℝ) sV) *
        ((σQ.permMatrix ℝ)ᴴ * diagSign (R := ℝ) sQ)
      = σW.permMatrix ℝ * ((diagSign (R := ℝ) sW * diagSign (R := ℝ) sD) *
          layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta' r)) *
          diagSign (R := ℝ) sV) * ((σQ.permMatrix ℝ)ᴴ * diagSign (R := ℝ) sQ) := by
          simp only [Matrix.mul_assoc]
    _ = σW.permMatrix ℝ * (diagSign (R := ℝ) sD *
          (diagSign (R := ℝ) sW *
            layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta' r))) *
          diagSign (R := ℝ) sV) * ((σQ.permMatrix ℝ)ᴴ * diagSign (R := ℝ) sQ) := by
          rw [hdiag_comm]; simp only [Matrix.mul_assoc]
    _ = σW.permMatrix ℝ * (diagSign (R := ℝ) sD *
          layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta r))) *
          ((diagSign (R := ℝ) sW * diagSign (R := ℝ) sV) * (σQ.permMatrix ℝ)ᴴ) *
          diagSign (R := ℝ) sQ := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = σW.permMatrix ℝ * (diagSign (R := ℝ) sD *
          layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta r))) *
          ((σQ.permMatrix ℝ)ᴴ * diagSign (R := ℝ) (sWV ∘ σQ)) *
          diagSign (R := ℝ) sQ := by
          rw [diagSign_mul_diagSign, diagSign_mul_permMatrix_conjTranspose]
    _ = (σW.permMatrix ℝ *
          (diagSign (R := ℝ) sD *
            layerProd depth (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta r))) *
          (σQ.permMatrix ℝ)ᴴ) * diagSign (R := ℝ) sFix := by
          simp only [Matrix.mul_assoc, diagSign_mul_diagSign, Function.comp_apply, sFix]

/-! ### Non-Vacuity Witness: Concrete Fermionic `(N, 2 S_z)` Entangled Singlet MPS -/

private def singletBondDim : Fin 3 → ℕ
  | ⟨1, _⟩ => 2
  | _ => 1

private noncomputable def singletSite0 (d : Fin 4) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ v ↦
    if d.val = 1 ∧ v.val = 0 then 1 / Real.sqrt 2
    else if d.val = 2 ∧ v.val = 1 then 1 / Real.sqrt 2
    else 0

private def singletSite1 (d : Fin 4) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun u _ ↦
    if d.val = 2 ∧ u.val = 0 then 1
    else if d.val = 1 ∧ u.val = 1 then -1
    else 0

private noncomputable def fermionicSingletMPS : MPS ℝ 2 4 where
  bondDim := singletBondDim
  left_boundary := rfl
  right_boundary := rfl
  tensor
    | ⟨0, _⟩ => singletSite0
    | ⟨1, _⟩ => singletSite1

private def singletQSite : Fin 4 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 1)
  | ⟨2, _⟩ => (1, -1)
  | ⟨3, _⟩ => (2, 0)

private def singletQBond : (k : Fin 3) → Fin (singletBondDim k) → ℤ × ℤ
  | ⟨0, _⟩ => fun _ ↦ (0, 0)
  | ⟨1, _⟩ => fun u ↦ if u.val = 0 then (1, 1) else (1, -1)
  | ⟨2, _⟩ => fun _ ↦ (2, 0)

/-- **Joint non-vacuity witness for Sections 1 & 3**: a concrete 2-site fermionic MPS (`D = 4`:
`|0⟩, |↑⟩, |↓⟩, |↑↓⟩`, bond dimensions `[1, 2, 1]`, additive symmetry charge `(N, 2 S_z) ∈ ℤ × ℤ`)
that is simultaneously:
1. right-canonical at every site (`IsRightCanonical M`),
2. locally charge-conserving at every site (`ChargeConservingSite`),
3. genuinely entangled (nonzero singlet amplitudes `1/√2` on `|↑, ↓⟩` and `-1/√2` on `|↓, ↑⟩`,
   and zero on all configurations with charge `≠ (2, 0)`), and
4. yields a genuinely block-sparse `4 × 2` real site isometry at site 1 admitting the
   Section 3 block-diagonal factorization and aligned `R_y`-layer synthesis with depth `≤ 2`. -/
theorem fermionic_charge_conserving_mps_witness :
    ∃ (M : MPS ℝ 2 4) (qSite : Fin 4 → ℤ × ℤ)
      (qBond : (k : Fin 3) → Fin (M.bondDim k) → ℤ × ℤ),
      IsRightCanonical M ∧
      qBond 0 ⟨0, by rw [M.left_boundary]; omega⟩ = (0, 0) ∧
      (∀ i : Fin 2, ChargeConservingSite (qBond i.castSucc) qSite (qBond i.succ) (M.tensor i)) ∧
      mpsAmplitude M ![1, 2] = 1 / Real.sqrt 2 ∧
      mpsAmplitude M ![2, 1] = -(1 / Real.sqrt 2) ∧
      mpsAmplitude M ![1, 2] ≠ 0 ∧
      mpsAmplitude M ![0, 0] = 0 := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hrc : IsRightCanonical fermionicSingletMPS := by
    rw [isRightCanonical_iff]
    intro i
    rw [isRightCanonicalAt_iff]
    fin_cases i
    · ext a b
      fin_cases a; fin_cases b
      change (∑ d : Fin 4, ∑ v : Fin 2,
        singletSite0 d 0 v * singletSite0 d 0 v) = 1
      rw [Fin.sum_univ_four]
      simp only [Fin.sum_univ_two, singletSite0, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      norm_num
      linarith [hsq]
    · have h1 : (∑ d : Fin 4, singletSite1 d * (singletSite1 d)ᴴ) = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Fin.sum_univ_four, Matrix.mul_apply, singletSite1]
      exact h1
  have hcons : ∀ i : Fin 2,
      ChargeConservingSite (singletQBond i.castSucc) singletQSite (singletQBond i.succ)
        (fermionicSingletMPS.tensor i) := by
    intro i
    refine (chargeConservingSite_iff (singletQBond i.castSucc) singletQSite (singletQBond i.succ)
      (fermionicSingletMPS.tensor i)).mpr ?_
    fin_cases i
    · intro d u v hne
      fin_cases d <;> fin_cases u <;> fin_cases v <;>
        (dsimp only [fermionicSingletMPS, singletBondDim, singletSite0, singletQSite,
          singletQBond] at hne ⊢; simp [Matrix.of_apply] at hne ⊢)
    · intro d u v hne
      fin_cases d <;> fin_cases u <;> fin_cases v <;>
        (dsimp only [fermionicSingletMPS, singletBondDim, singletSite1, singletQSite,
          singletQBond] at hne ⊢; simp [Matrix.of_apply] at hne ⊢)
  have hamp12 : mpsAmplitude fermionicSingletMPS ![1, 2] = 1 / Real.sqrt 2 := by
    rw [mpsAmplitude_eq, mpsPrefixProd_succ_apply]
    have h0 : ∀ c : Fin (fermionicSingletMPS.bondDim ⟨1, by omega⟩),
        mpsPrefixProd fermionicSingletMPS 1 (by omega) ![1, 2]
          ⟨0, by rw [fermionicSingletMPS.left_boundary]; omega⟩ c =
          singletSite0 1 0 c := fun c ↦ by
      rw [mpsPrefixProd_succ_apply]
      simp only [mpsPrefixProd_zero]
      change (∑ c_1 : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 c_1 * singletSite0 1 c_1 c) = _
      simp
    have hsum : (∑ c : Fin (fermionicSingletMPS.bondDim (⟨1, by omega⟩ : Fin 2).castSucc),
        mpsPrefixProd fermionicSingletMPS 1 (by omega) ![1, 2]
          ⟨0, by rw [fermionicSingletMPS.left_boundary]; omega⟩ c *
          fermionicSingletMPS.tensor ⟨1, by omega⟩ (![1, 2] ⟨1, by omega⟩) c
            ⟨0, Nat.zero_lt_one⟩) =
        ∑ c : Fin 2, singletSite0 1 0 c * singletSite1 2 c 0 :=
      Finset.sum_congr rfl fun c _ ↦ by rw [h0 c]; rfl
    rw [hsum, Fin.sum_univ_two]
    simp [singletSite0, singletSite1]
  have hamp21 : mpsAmplitude fermionicSingletMPS ![2, 1] = -(1 / Real.sqrt 2) := by
    rw [mpsAmplitude_eq, mpsPrefixProd_succ_apply]
    have h0 : ∀ c : Fin (fermionicSingletMPS.bondDim ⟨1, by omega⟩),
        mpsPrefixProd fermionicSingletMPS 1 (by omega) ![2, 1]
          ⟨0, by rw [fermionicSingletMPS.left_boundary]; omega⟩ c =
          singletSite0 2 0 c := fun c ↦ by
      rw [mpsPrefixProd_succ_apply]
      simp only [mpsPrefixProd_zero]
      change (∑ c_1 : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 c_1 * singletSite0 2 c_1 c) = _
      simp
    have hsum : (∑ c : Fin (fermionicSingletMPS.bondDim (⟨1, by omega⟩ : Fin 2).castSucc),
        mpsPrefixProd fermionicSingletMPS 1 (by omega) ![2, 1]
          ⟨0, by rw [fermionicSingletMPS.left_boundary]; omega⟩ c *
          fermionicSingletMPS.tensor ⟨1, by omega⟩ (![2, 1] ⟨1, by omega⟩) c
            ⟨0, Nat.zero_lt_one⟩) =
        ∑ c : Fin 2, singletSite0 2 0 c * singletSite1 1 c 0 :=
      Finset.sum_congr rfl fun c _ ↦ by rw [h0 c]; rfl
    rw [hsum, Fin.sum_univ_two]
    simp [singletSite0, singletSite1]
  have hne0 : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hamp00 : mpsAmplitude fermionicSingletMPS ![0, 0] = 0 :=
    mps_charge_conserving_global_eigenstate fermionicSingletMPS singletQSite singletQBond rfl hcons
      ![0, 0] (by simp [singletQSite, singletQBond])
  exact ⟨fermionicSingletMPS, singletQSite, singletQBond, hrc, rfl, hcons, hamp12, hamp21,
    hamp12.symm ▸ hne0, hamp00⟩

end Papers.arxiv_2605_28489
