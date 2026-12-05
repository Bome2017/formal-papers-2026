module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.MbaHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MBA Divide-and-Conquer Block-Toeplitz Inversion and Block-Hankel Solver

This module implements the Morf–Bitmead–Anderson (MBA) superfast divide-and-conquer algorithm for
inverting strongly block-regular Stein-displacement-structured matrices and solving `q × q`
block-Hankel systems `H * Z = Y` with `s × s` blocks in `FreeM (FieldOpQuery F)`:

- `mbaInvM`: recursive MBA inversion splitting `q = k₁ + k₂` (`k₁ = q / 2`, `k₂ = q - k₁`) with
  base `q = 1` via Beneš-preconditioned Strassen inversion `strassenInvM`, computing an exact
  width-`(α + 1)` `dispMinus` generator of `A⁻¹`.
- `mbaInvM_failProb_le`: exact union bound `≤ 6 * q * s * (s + 1) * Nat.clog 2 s / |F|` over
  `Fin q → BenesPair s F`.
- `countQueries_mbaInvM_le`: unconditional worst-case field-operation cost
  `O(q * (log (q + 2))^6 * c * s^ω + q * s^2 * log s)` for all `q ≥ 1`, `s ≥ 1`, `ω ≥ 2`, `c ≥ 1`.
- `mbaBlockHankelSolveM`: solves `H * Z = Y` via `T = J_q * H` using `toeplitzDispGen` and
  `mbaInvM`, with unconditional worst-case cost and exact failure probability bound.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Recursive MBA inversion -/

/-- Recursive MBA divide-and-conquer inversion of a `(q * s) × (q * s)` matrix given by its
width-`α` `dispPlus` generator, returning a width-`(α + 1)` `dispMinus` generator of `A⁻¹`. -/
noncomputable def mbaInvM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ} :
    (q : ℕ) → (α : ℕ) → DispGen q s α F → (Fin q → BenesPair s F) →
    FreeM (FieldOpQuery F) (Option (DispGen q s (α + 1) F))
  | 0, _, _, _ => pure (some ⟨fun _ => Fin.elim0, fun _ => Fin.elim0⟩)
  | 1, α, g, θ => do
      let prods ← seqFinM fun l : Fin α => matMulFastM hmm (g.G l 0) (g.H l 0)
      let M ← matSumFinM prods
      let oMinv ← strassenInvM hmm (θ 0) M
      match oMinv with
      | none => pure none
      | some Minv =>
          pure (some
            { G := fun l _ => if l.1 = 0 then Minv else 0
              H := fun l _ => if l.1 = 0 then 1 else 0 })
  | q + 2, α, g, θ => do
      let k₁ := (q + 2) / 2
      let k₂ := (q + 2) - k₁
      have hsplit : k₁ + k₂ = q + 2 := by omega
      have hk₁ : 1 ≤ k₁ := by omega
      have hk₂ : 1 ≤ k₂ := by omega
      let g₁₁ := dispGenLeading hsplit g
      let θ₁ : Fin k₁ → BenesPair s F := fun i => θ ⟨i.1, by omega⟩
      let θ₂ : Fin k₂ → BenesPair s F := fun i => θ ⟨k₁ + i.1, by omega⟩
      let og₁₁Inv ← mbaInvM hmm k₁ α g₁₁ θ₁
      match og₁₁Inv with
      | none => pure none
      | some g₁₁Inv =>
          let gS ← buildSchurDispGenM hmm hsplit hk₁ hk₂ g g₁₁Inv
          let ogSInv ← mbaInvM hmm k₂ (α + 1) gS θ₂
          match ogSInv with
          | none => pure none
          | some gSInv =>
              let gInv ← buildInvDispGenM hmm hsplit (by omega) g g₁₁Inv gSInv
              pure (some gInv)
termination_by q => q
decreasing_by all_goals omega

/-! ### Failure probability bound of `mbaInvM` -/

private theorem failProb_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (P : Ω₂ → Prop) :
    failProb (fun ω => P (e ω)) = failProb P := by
  classical
  rw [failProb_eq_card_div, failProb_eq_card_div, Fintype.card_congr e]
  congr 1
  exact_mod_cast Finset.card_bij (fun ω _ => e ω)
    (fun ω hω => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact hω)
    (fun a _ b _ hab => e.injective hab)
    (fun y hy => ⟨e.symm y, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] at hy ⊢
      exact hy, e.apply_symm_apply y⟩)

/-- Exact failure probability bound for `mbaInvM`: for any strongly block-regular matrix `A`
with `dispPlus A = dispOuter g`, `mbaInvM` returns an exact `dispMinus` generator of `A⁻¹` with
failure probability at most `6 * q * s * (s + 1) * Nat.clog 2 s / |F|`. -/
theorem mbaInvM_failProb_le {F : Type} [Field F] [DecidableEq F] [Fintype F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ} :
    ∀ (q α : ℕ) (A : Matrix (Fin (q * s)) (Fin (q * s)) F) (g : DispGen q s α F),
      IsStronglyBlockRegular A → dispPlus A = dispOuter g →
      failProb (fun θ : Fin q → BenesPair s F =>
          ∃ gInv, (mbaInvM hmm q α g θ).eval fieldOpOracle = some gInv ∧
            dispMinus A⁻¹ = dispOuter gInv) ≤
        (6 * (q : ℝ) * (s : ℝ) * ((s : ℝ) + 1) * (Nat.clog 2 s : ℝ)) / (Fintype.card F : ℝ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
      intro α A g hreg hg
      match q with
      | 0 =>
          have hall : ∀ θ : Fin 0 → BenesPair s F,
              ∃ gInv, (mbaInvM hmm 0 α g θ).eval fieldOpOracle = some gInv ∧
                dispMinus A⁻¹ = dispOuter gInv := fun θ =>
            ⟨⟨fun _ => Fin.elim0, fun _ => Fin.elim0⟩, by simp [mbaInvM],
              by ext r; exact Fin.elim0 (r.cast (zero_mul s))⟩
          classical
          rw [failProb_eq_card_div]
          have hempty : (Finset.univ.filter fun θ : Fin 0 → BenesPair s F =>
              ¬ ∃ gInv, (mbaInvM hmm 0 α g θ).eval fieldOpOracle = some gInv ∧
                dispMinus A⁻¹ = dispOuter gInv) = ∅ := by
            ext θ; simp [hall θ]
          rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
          simp
      | 1 =>
          let e1 : Fin (1 * s) ≃ Fin s := finCongr (one_mul s)
          let M : Matrix (Fin s) (Fin s) F := A.submatrix e1.symm e1.symm
          have hM_eq : (∑ l : Fin α, g.G l 0 * g.H l 0) = M := by
            have h0 := congrArg (fun X => blockEntry X 0 0) hg
            rw [blockEntry_dispPlus, blockEntry_dispOuter] at h0
            have hnot : ¬ (1 ≤ (0 : Fin 1).1 ∧ 1 ≤ (0 : Fin 1).1) := by decide
            rw [dite_eq_right hnot] at h0
            rw [← h0]
            ext a b
            simp only [blockEntry_apply, M, Matrix.submatrix_apply]
            have hidx : ∀ x : Fin s, blockIdxEquiv 1 s (0, x) = e1.symm x := fun x =>
              Fin.ext (by simp [e1])
            rw [hidx a, hidx b]
          have hA_unit : IsUnit A := isStronglyBlockRegular_isUnit hreg
          have hM_unit : IsUnit M := by
            rw [Matrix.isUnit_iff_isUnit_det] at hA_unit ⊢
            simpa only [M, Matrix.det_submatrix_equiv_self] using hA_unit
          have hstr := strassenInvM_failProb_le hmm M hM_unit
          let eθ : (Fin 1 → BenesPair s F) ≃ BenesPair s F :=
            { toFun := fun θ => θ 0
              invFun := fun p _ => p
              left_inv := fun θ => funext fun i => by fin_cases i; rfl
              right_inv := fun _ => rfl }
          have hmono : failProb (fun θ : Fin 1 → BenesPair s F =>
              ∃ gInv, (mbaInvM hmm 1 α g θ).eval fieldOpOracle = some gInv ∧
                dispMinus A⁻¹ = dispOuter gInv) ≤
              failProb (fun θ : Fin 1 → BenesPair s F =>
                (strassenInvM hmm (eθ θ) M).eval fieldOpOracle = some M⁻¹) := by
            apply failProb_mono; intro θ hok
            simp only [eθ, Equiv.coe_fn_mk] at hok
            simp only [mbaInvM, eval_bind, eval_seqFinM, eval_matMulFastM, eval_matSumFinM,
              hM_eq, hok]
            refine ⟨_, rfl, ?_⟩
            apply blockMatrixOf_ext; intro i j
            fin_cases i; fin_cases j
            rw [blockEntry_dispMinus, blockEntry_dispOuter, Fin.sum_univ_succ]
            dsimp only
            rw [dite_eq_right (by omega : ¬ (0 + 1 < 1 ∧ 0 + 1 < 1))]
            simp only [Fin.val_zero, ite_true, mul_one]
            have hrest : (∑ l : Fin α, (if l.succ.1 = 0 then M⁻¹ else 0) *
                (if l.succ.1 = 0 then (1 : Matrix (Fin s) (Fin s) F) else 0)) = 0 :=
              Finset.sum_eq_zero fun l _ => by simp
            rw [hrest, add_zero]
            have hinv_sub : M⁻¹ = A⁻¹.submatrix e1.symm e1.symm := by
              have hAA : A⁻¹ * A = 1 :=
                Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
              have hMM : M * M⁻¹ = 1 :=
                Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
              have hsub_mul : A⁻¹.submatrix e1.symm e1.symm * M = 1 := by
                dsimp only [M]
                rw [Matrix.submatrix_mul_equiv _ _ _ e1.symm, hAA]
                ext a b; simp [Matrix.one_apply]
              calc M⁻¹ = 1 * M⁻¹ := (Matrix.one_mul _).symm
                _ = (A⁻¹.submatrix e1.symm e1.symm * M) * M⁻¹ := by rw [hsub_mul]
                _ = A⁻¹.submatrix e1.symm e1.symm * (M * M⁻¹) := Matrix.mul_assoc _ _ _
                _ = A⁻¹.submatrix e1.symm e1.symm := by rw [hMM, Matrix.mul_one]
            rw [hinv_sub]
            ext a b
            simp only [blockEntry_apply, Matrix.submatrix_apply]
            have hidx : ∀ (u : Fin 1) (x : Fin s), blockIdxEquiv 1 s (u, x) = e1.symm x :=
              fun u x => Fin.ext (by fin_cases u; simp [e1])
            rw [hidx _ a, hidx _ b]
          refine hmono.trans ?_
          rw [failProb_equiv eθ (fun p => (strassenInvM hmm p M).eval fieldOpOracle = some M⁻¹)]
          simpa using hstr
      | q' + 2 =>
          let k₁ := (q' + 2) / 2
          let k₂ := (q' + 2) - k₁
          have hsplit : k₁ + k₂ = q' + 2 := by omega
          have hk₁ : 1 ≤ k₁ := by omega
          have hk₂ : 1 ≤ k₂ := by omega
          have hk₁_lt : k₁ < q' + 2 := by omega
          have hk₂_lt : k₂ < q' + 2 := by omega
          let e := blockSplitEquiv hsplit s
          let A₁₁ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
          let A₁₂ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
          let A₂₁ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
          let A₂₂ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
          let S := A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂
          obtain ⟨hreg11, hregS⟩ := isStronglyBlockRegular_split hsplit hreg
          have hA_unit : IsUnit A := isStronglyBlockRegular_isUnit hreg
          have hA11_unit : IsUnit A₁₁ := isStronglyBlockRegular_isUnit hreg11
          have hS_unit : IsUnit S := isStronglyBlockRegular_isUnit hregS
          have hg11 : dispPlus A₁₁ = dispOuter (dispGenLeading hsplit g) :=
            dispPlus_leading_eq hsplit hk₁ hk₂ A g hg
          obtain ⟨g11_canon, hg11_canon⟩ : ∃ gc : DispGen k₁ s (α + 1) F,
              dispMinus A₁₁⁻¹ = dispOuter gc :=
            ⟨_, dispMinus_inv_eq hk₁ A₁₁ hA11_unit (dispGenLeading hsplit g) hg11⟩
          let gS_canon := (buildSchurDispGenM hmm hsplit hk₁ hk₂ g g11_canon).eval fieldOpOracle
          have hgS_canon : dispPlus S = dispOuter gS_canon :=
            eval_buildSchurDispGenM hmm hsplit hk₁ hk₂ A g hg hA11_unit g11_canon hg11_canon
          have hgS_indep : ∀ g11Inv : DispGen k₁ s (α + 1) F,
              dispMinus A₁₁⁻¹ = dispOuter g11Inv →
              (buildSchurDispGenM hmm hsplit hk₁ hk₂ g g11Inv).eval fieldOpOracle = gS_canon := by
            intro g11Inv h11
            have hm1 : matOfDispMinus g11Inv = A₁₁⁻¹ := matOfDispMinus_eq_of_dispMinus _ _ h11
            have hm2 : matOfDispMinus g11_canon = A₁₁⁻¹ :=
              matOfDispMinus_eq_of_dispMinus _ _ hg11_canon
            have hm1T : matOfDispMinus g11Inv.transpose = (A₁₁⁻¹)ᵀ := by
              apply matOfDispMinus_eq_of_dispMinus
              rw [dispMinus_transpose, h11, dispOuter_transpose]
            have hm2T : matOfDispMinus g11_canon.transpose = (A₁₁⁻¹)ᵀ := by
              apply matOfDispMinus_eq_of_dispMinus
              rw [dispMinus_transpose, hg11_canon, dispOuter_transpose]
            exact eval_buildSchurDispGenM_indep hmm hsplit hk₁ hk₂ g g11Inv g11_canon
              (hm1.trans hm2.symm) (hm1T.trans hm2T.symm)
          let eθ : (Fin (q' + 2) → BenesPair s F) ≃
              (Fin k₁ → BenesPair s F) × (Fin k₂ → BenesPair s F) :=
            { toFun := fun θ => (fun i => θ ⟨i.1, by omega⟩, fun i => θ ⟨k₁ + i.1, by omega⟩)
              invFun := fun p i =>
                if hi : i.1 < k₁ then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k₁, by omega⟩
              left_inv := fun θ => funext fun i => by
                by_cases hi : i.1 < k₁
                · simp only [dite_eq_left hi]
                · simp only [dite_eq_right hi]; congr 1; exact Fin.ext (by dsimp only; omega)
              right_inv := fun ⟨p₁, p₂⟩ => by
                apply Prod.ext <;> funext i
                · simp only [dite_eq_left i.2]
                · have hnot : ¬ k₁ + i.1 < k₁ := by omega
                  simp only [dite_eq_right hnot]; congr 1; exact Fin.ext (by dsimp only; omega) }
          let P1 : (Fin k₁ → BenesPair s F) → Prop := fun θ₁ =>
            ∃ g11Inv, (mbaInvM hmm k₁ α (dispGenLeading hsplit g) θ₁).eval fieldOpOracle =
              some g11Inv ∧ dispMinus A₁₁⁻¹ = dispOuter g11Inv
          let P2 : (Fin k₂ → BenesPair s F) → Prop := fun θ₂ =>
            ∃ gSInv, (mbaInvM hmm k₂ (α + 1) gS_canon θ₂).eval fieldOpOracle =
              some gSInv ∧ dispMinus S⁻¹ = dispOuter gSInv
          have hmono : failProb (fun θ : Fin (q' + 2) → BenesPair s F =>
              ∃ gInv, (mbaInvM hmm (q' + 2) α g θ).eval fieldOpOracle = some gInv ∧
                dispMinus A⁻¹ = dispOuter gInv) ≤
              failProb (fun θ : Fin (q' + 2) → BenesPair s F => P1 (eθ θ).1 ∧ P2 (eθ θ).2) := by
            apply failProb_mono
            intro θ ⟨⟨g11Inv, h11_eval, h11_disp⟩, ⟨gSInv, hS_eval, hS_disp⟩⟩
            have hgS_eq := hgS_indep g11Inv h11_disp
            simp only [eθ, Equiv.coe_fn_mk] at h11_eval hS_eval
            simp only [mbaInvM, eval_bind]
            rw [h11_eval]
            simp only [eval_bind, hgS_eq]
            rw [hS_eval]
            simp only [eval_bind, eval_pure]
            exact ⟨_, rfl,
              eval_buildInvDispGenM hmm hsplit (by omega) A hA_unit g hg g11Inv gSInv hA11_unit
                h11_disp hS_unit hS_disp⟩
          refine hmono.trans ?_
          rw [failProb_equiv eθ (fun p => P1 p.1 ∧ P2 p.2)]
          have hunion := failProb_and_le (fun p : (Fin k₁ → BenesPair s F) ×
            (Fin k₂ → BenesPair s F) => P1 p.1) (fun p => P2 p.2)
          rw [failProb_prod_left, failProb_prod_right] at hunion
          have ih1 := ih k₁ hk₁_lt α A₁₁ (dispGenLeading hsplit g) hreg11 hg11
          have ih2 := ih k₂ hk₂_lt (α + 1) S gS_canon hregS hgS_canon
          refine hunion.trans ?_
          have hqR : (k₁ : ℝ) + (k₂ : ℝ) = ((q' + 2 : ℕ) : ℝ) := by exact_mod_cast hsplit
          have hadd : (6 * (k₁ : ℝ) * (s : ℝ) * ((s : ℝ) + 1) * (Nat.clog 2 s : ℝ)) /
              (Fintype.card F : ℝ) +
              (6 * (k₂ : ℝ) * (s : ℝ) * ((s : ℝ) + 1) * (Nat.clog 2 s : ℝ)) /
              (Fintype.card F : ℝ) =
              (6 * ((q' + 2 : ℕ) : ℝ) * (s : ℝ) * ((s : ℝ) + 1) * (Nat.clog 2 s : ℝ)) /
              (Fintype.card F : ℝ) := by
            rw [← add_div, ← hqR]; ring
          linarith

/-! ### Worst-case field-operation cost bound of `mbaInvM` -/

private theorem clog2_half_le {q : ℕ} (hq : 2 ≤ q) :
    Nat.clog 2 (q / 2) ≤ Nat.clog 2 q - 1 ∧ Nat.clog 2 (q - q / 2) ≤ Nat.clog 2 q - 1 := by
  have hL1 : 1 ≤ Nat.clog 2 q := by
    by_contra h0
    have hz : Nat.clog 2 q = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) q
    rw [hz, pow_zero] at hle; omega
  have hqle : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog (by norm_num) q
  have hpow : 2 ^ Nat.clog 2 q = 2 * 2 ^ (Nat.clog 2 q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hL1, pow_succ']
  rw [hpow] at hqle
  constructor
  · exact Nat.clog_le_of_le_pow (by omega : q / 2 ≤ 2 ^ (Nat.clog 2 q - 1))
  · exact Nat.clog_le_of_le_pow (by omega : q - q / 2 ≤ 2 ^ (Nat.clog 2 q - 1))

/-- Unconditional worst-case field-operation cost of `mbaInvM`: at most
`100000 * q * (α + 2 + Nat.clog 2 q)^2 * (Nat.clog 2 (q + 2) + 1)^3 * (Nat.clog 2 q + 1) * c * s^ω`
plus `12 * q * s^2 * Nat.clog 2 s` for every `q ≥ 1`, `s ≥ 1`, `ω ≥ 2`, `c ≥ 1`. -/
theorem countQueries_mbaInvM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {s : ℕ} (hs : 1 ≤ s) :
    ∀ (q α : ℕ), 1 ≤ q → ∀ (g : DispGen q s α F) (θ : Fin q → BenesPair s F),
      ((mbaInvM hmm q α g θ).countQueries fieldOpOracle : ℝ) ≤
        100000 * (q : ℝ) * ((α + 2 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
          ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
          (c * (s : ℝ) ^ ω) +
        12 * (q : ℝ) * (s : ℝ) ^ 2 * (Nat.clog 2 s : ℝ) := by
  have hsq : ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hpow : (s : ℝ) ^ (2 : ℝ) ≤ (s : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hs1 hω
    rw [Real.rpow_two] at hpow
    have hnn : 0 ≤ (s : ℝ) ^ ω := by positivity
    push_cast; nlinarith
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
      intro α hq g θ
      match q with
      | 0 => omega
      | 1 =>
          simp only [mbaInvM, countQueries_eq_cost_one, cost_bind, cost_seqFinM]
          have hprods : (((∑ l : Fin α, (matMulFastM hmm (g.G l 0) (g.H l 0)).cost
              fieldOpOracle (fun _ => (1 : ℕ))) : ℕ) : ℝ) ≤ (α : ℝ) * (c * (s : ℝ) ^ ω) := by
            rw [Nat.cast_sum]
            calc _ ≤ ∑ _l : Fin α, (c * (s : ℝ) ^ ω) :=
                  Finset.sum_le_sum fun l _ => countQueries_matMulFastM_le hmm hs _ _
              _ = (α : ℝ) * (c * (s : ℝ) ^ ω) := by simp
          let ps := (seqFinM fun l : Fin α => matMulFastM hmm (g.G l 0) (g.H l 0)).eval
            fieldOpOracle
          have hsumM : (((matSumFinM ps).cost fieldOpOracle (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤
              (α : ℝ) * (c * (s : ℝ) ^ ω) := by
            rw [show (matSumFinM ps).cost fieldOpOracle (fun _ => (1 : ℕ)) = α * (s * s) from
              countQueries_matSumFinM ps]
            have : ((α * (s * s) : ℕ) : ℝ) = (α : ℝ) * ((s * s : ℕ) : ℝ) := by push_cast; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
          have hstr := countQueries_strassenInvM_le hmm hω hc hs (θ 0)
            ((matSumFinM ps).eval fieldOpOracle)
          simp only [countQueries_eq_cost_one] at hstr
          have htail0 : ∀ o : Option (Matrix (Fin s) (Fin s) F),
              (match o with
                | none => (pure none : FreeM (FieldOpQuery F) (Option (DispGen 1 s (α + 1) F)))
                | some Minv => pure (some ⟨fun l _ => if l.1 = 0 then Minv else 0,
                    fun l _ => if l.1 = 0 then 1 else 0⟩)).cost
                fieldOpOracle (fun _ => (1 : ℕ)) = 0 := fun o => by cases o <;> rfl
          rw [htail0, add_zero, Nat.cast_add, Nat.cast_add]
          have hclog1 : Nat.clog 2 1 = 0 := by norm_num
          have hclog3 : 1 ≤ Nat.clog 2 3 + 1 := by omega
          have hlog3_ge1 : (1 : ℝ) ≤ ((Nat.clog 2 3 + 1 : ℕ) : ℝ) ^ 3 :=
            one_le_pow₀ (by exact_mod_cast hclog3)
          have hpoly : 2 * (α : ℝ) + 20 ≤ 100000 * ((α + 2 : ℕ) : ℝ) ^ 2 := by
            have ha_eq : ((α + 2 : ℕ) : ℝ) = (α : ℝ) + 2 := by push_cast; ring
            rw [ha_eq]; nlinarith [show (0 : ℝ) ≤ (α : ℝ) by positivity]
          have hnn_cs : 0 ≤ c * (s : ℝ) ^ ω := by positivity
          rw [hclog1]
          push_cast at hprods hlog3_ge1 hpoly ⊢
          have hbig1 : 2 * (α : ℝ) + 20 ≤
              100000 * ((α : ℝ) + 2) ^ 2 * ((Nat.clog 2 3 : ℝ) + 1) ^ 3 := by
            have hnn_sq : 0 ≤ 100000 * ((α : ℝ) + 2) ^ 2 := by positivity
            nlinarith
          have hbig := mul_le_mul_of_nonneg_right hbig1 hnn_cs
          dsimp only [ps] at hsumM hstr
          linarith
      | q' + 2 =>
          let k₁ := (q' + 2) / 2
          let k₂ := (q' + 2) - k₁
          have hsplit : k₁ + k₂ = q' + 2 := by omega
          have hk₁ : 1 ≤ k₁ := by omega
          have hk₂ : 1 ≤ k₂ := by omega
          have hL1 : 1 ≤ Nat.clog 2 (q' + 2) := by
            by_contra h0
            have hz : Nat.clog 2 (q' + 2) = 0 := by omega
            have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (q' + 2)
            rw [hz, pow_zero] at hle; omega
          obtain ⟨hLk1, hLk2⟩ := clog2_half_le (show 2 ≤ q' + 2 by omega)
          have hLk1' : Nat.clog 2 k₁ ≤ Nat.clog 2 (q' + 2) - 1 := hLk1
          have hLk2' : Nat.clog 2 k₂ ≤ Nat.clog 2 (q' + 2) - 1 := hLk2
          let L := Nat.clog 2 (q' + 2)
          let Lq := Nat.clog 2 (q' + 2 + 2) + 1
          have hα1 : α + 2 + Nat.clog 2 k₁ ≤ α + 2 + L := by dsimp only [L]; omega
          have hα2 : α + 1 + 2 + Nat.clog 2 k₂ ≤ α + 2 + L := by dsimp only [L]; omega
          have hL1' : Nat.clog 2 k₁ + 1 ≤ L := by dsimp only [L]; omega
          have hL2' : Nat.clog 2 k₂ + 1 ≤ L := by dsimp only [L]; omega
          have hLq1 : Nat.clog 2 (k₁ + 2) + 1 ≤ Lq :=
            Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
          have hLq2 : Nat.clog 2 (k₂ + 2) + 1 ≤ Lq :=
            Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
          let A := ((α + 2 + L : ℕ) : ℝ)
          let B := ((Lq : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω)
          let Sterm := 12 * (s : ℝ) ^ 2 * (Nat.clog 2 s : ℝ)
          have hBnn : 0 ≤ B := by positivity
          have hAnn : 0 ≤ A := by positivity
          have hrec1 : ((mbaInvM hmm k₁ α (dispGenLeading hsplit g)
              (fun i => θ ⟨i.1, by omega⟩)).countQueries fieldOpOracle : ℝ) ≤
              100000 * (k₁ : ℝ) * A ^ 2 * B * (L : ℝ) + (k₁ : ℝ) * Sterm := by
            have h1 := ih k₁ (by omega) α hk₁ (dispGenLeading hsplit g) (fun i => θ ⟨i.1, by omega⟩)
            have hp1 : ((α + 2 + Nat.clog 2 k₁ : ℕ) : ℝ) ^ 2 ≤ A ^ 2 :=
              pow_le_pow_left₀ (by positivity)
                (show ((α + 2 + Nat.clog 2 k₁ : ℕ) : ℝ) ≤ ((α + 2 + L : ℕ) : ℝ) by
                  exact_mod_cast hα1) 2
            have hp2 : ((Nat.clog 2 (k₁ + 2) + 1 : ℕ) : ℝ) ^ 3 ≤ ((Lq : ℕ) : ℝ) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hLq1) 3
            have hp3 : ((Nat.clog 2 k₁ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1'
            have hm1 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
            have hm2 := mul_le_mul hm1 hp3 (by positivity) (by positivity)
            have hm3 := mul_le_mul_of_nonneg_left hm2
              (show 0 ≤ 100000 * (k₁ : ℝ) * (c * (s : ℝ) ^ ω) by positivity)
            dsimp only [B, Sterm]; linarith
          have hrec2 : ∀ gS : DispGen k₂ s (α + 1) F,
              ((mbaInvM hmm k₂ (α + 1) gS (fun i => θ ⟨k₁ + i.1, by omega⟩)).countQueries
                fieldOpOracle : ℝ) ≤
              100000 * (k₂ : ℝ) * A ^ 2 * B * (L : ℝ) + (k₂ : ℝ) * Sterm := fun gS => by
            have h2 := ih k₂ (by omega) (α + 1) hk₂ gS (fun i => θ ⟨k₁ + i.1, by omega⟩)
            have hp1 : ((α + 1 + 2 + Nat.clog 2 k₂ : ℕ) : ℝ) ^ 2 ≤ A ^ 2 :=
              pow_le_pow_left₀ (by positivity)
                (show ((α + 1 + 2 + Nat.clog 2 k₂ : ℕ) : ℝ) ≤ ((α + 2 + L : ℕ) : ℝ) by
                  exact_mod_cast hα2) 2
            have hp2 : ((Nat.clog 2 (k₂ + 2) + 1 : ℕ) : ℝ) ^ 3 ≤ ((Lq : ℕ) : ℝ) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hLq2) 3
            have hp3 : ((Nat.clog 2 k₂ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2'
            have hm1 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
            have hm2 := mul_le_mul hm1 hp3 (by positivity) (by positivity)
            have hm3 := mul_le_mul_of_nonneg_left hm2
              (show 0 ≤ 100000 * (k₂ : ℝ) * (c * (s : ℝ) ^ ω) by positivity)
            dsimp only [B, Sterm]; linarith
          have hα_A : ((α + 2 : ℕ) : ℝ) ^ 2 ≤ A ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (show ((α + 2 : ℕ) : ℝ) ≤ ((α + 2 + L : ℕ) : ℝ) by exact_mod_cast (by omega)) 2
          have hqR : (k₁ : ℝ) + (k₂ : ℝ) = ((q' + 2 : ℕ) : ℝ) := by exact_mod_cast hsplit
          have hL_succ : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
          have hSterm_nn : 0 ≤ Sterm := by positivity
          have hgoal_eq : 100000 * ((q' + 2 : ℕ) : ℝ) * A ^ 2 * B * ((L + 1 : ℕ) : ℝ) +
                ((q' + 2 : ℕ) : ℝ) * Sterm =
              (100000 * (k₁ : ℝ) * A ^ 2 * B * (L : ℝ) + (k₁ : ℝ) * Sterm) +
              (100000 * (k₂ : ℝ) * A ^ 2 * B * (L : ℝ) + (k₂ : ℝ) * Sterm) +
              100000 * ((q' + 2 : ℕ) : ℝ) * A ^ 2 * B := by
            rw [hL_succ, ← hqR]; ring
          have htarget : 100000 * ((q' + 2 : ℕ) : ℝ) * A ^ 2 * B * ((L + 1 : ℕ) : ℝ) +
                ((q' + 2 : ℕ) : ℝ) * Sterm =
              100000 * ((q' + 2 : ℕ) : ℝ) * ((α + 2 + Nat.clog 2 (q' + 2) : ℕ) : ℝ) ^ 2 *
                ((Nat.clog 2 (q' + 2 + 2) + 1 : ℕ) : ℝ) ^ 3 *
                ((Nat.clog 2 (q' + 2) + 1 : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) +
              12 * ((q' + 2 : ℕ) : ℝ) * (s : ℝ) ^ 2 * (Nat.clog 2 s : ℝ) := by
            dsimp only [A, B, L, Lq, Sterm]; ring
          rw [← htarget, hgoal_eq]
          simp only [mbaInvM, countQueries_eq_cost_one, cost_bind]
          cases ho1 : (mbaInvM hmm k₁ α (dispGenLeading hsplit g)
              (fun i => θ ⟨i.1, by omega⟩)).eval fieldOpOracle with
          | none =>
              simp only [cost_pure, add_zero]
              simp only [countQueries_eq_cost_one] at hrec1
              have hnn1 : 0 ≤ 100000 * (k₂ : ℝ) * A ^ 2 * B * (L : ℝ) + (k₂ : ℝ) * Sterm := by
                positivity
              have hnn2 : 0 ≤ 100000 * ((q' + 2 : ℕ) : ℝ) * A ^ 2 * B := by positivity
              linarith
          | some g₁₁Inv =>
              simp only [cost_bind]
              have hschur := countQueries_buildSchurDispGenM_le hmm hω hc hsplit hk₁ hk₂ hs g g₁₁Inv
              have hrec2' :=
                hrec2 ((buildSchurDispGenM hmm hsplit hk₁ hk₂ g g₁₁Inv).eval fieldOpOracle)
              simp only [countQueries_eq_cost_one] at hrec1 hschur hrec2'
              cases ho2 : (mbaInvM hmm k₂ (α + 1)
                  ((buildSchurDispGenM hmm hsplit hk₁ hk₂ g g₁₁Inv).eval fieldOpOracle)
                  (fun i => θ ⟨k₁ + i.1, by omega⟩)).eval fieldOpOracle with
              | none =>
                  simp only [cost_pure, add_zero, Nat.cast_add]
                  have hα_mul : ((α + 2 : ℕ) : ℝ) ^ 2 * ((q' + 2 : ℕ) : ℝ) * B ≤
                      A ^ 2 * ((q' + 2 : ℕ) : ℝ) * B := by
                    have h1 := mul_le_mul_of_nonneg_right hα_A
                      (show 0 ≤ ((q' + 2 : ℕ) : ℝ) * B by positivity)
                    linarith
                  have h30 : 30000 * ((α + 2 : ℕ) : ℝ) ^ 2 * ((q' + 2 : ℕ) : ℝ) * B ≤
                      100000 * ((q' + 2 : ℕ) : ℝ) * A ^ 2 * B := by
                    have hnnA : 0 ≤ A ^ 2 * ((q' + 2 : ℕ) : ℝ) * B := by positivity
                    linarith
                  dsimp only [A, B, L, Lq, Sterm] at hrec1 hrec2' h30 ⊢
                  push_cast at hrec1 hrec2' hschur h30 ⊢
                  linarith
              | some gSInv =>
                  simp only [cost_bind, cost_pure, add_zero, Nat.cast_add]
                  have hinv := countQueries_buildInvDispGenM_le hmm hω hc hsplit (by omega) hs
                    g g₁₁Inv gSInv
                  simp only [countQueries_eq_cost_one] at hinv
                  have hα_mul : ((α + 2 : ℕ) : ℝ) ^ 2 * ((q' + 2 : ℕ) : ℝ) * B ≤
                      A ^ 2 * ((q' + 2 : ℕ) : ℝ) * B := by
                    have h1 := mul_le_mul_of_nonneg_right hα_A
                      (show 0 ≤ ((q' + 2 : ℕ) : ℝ) * B by positivity)
                    linarith
                  have h100 : 30000 * ((α + 2 : ℕ) : ℝ) ^ 2 * ((q' + 2 : ℕ) : ℝ) * B +
                      70000 * ((α + 2 : ℕ) : ℝ) ^ 2 * ((q' + 2 : ℕ) : ℝ) * B ≤
                      100000 * ((q' + 2 : ℕ) : ℝ) * A ^ 2 * B := by linarith
                  dsimp only [A, B, L, Lq, Sterm] at hrec1 hrec2' h100 ⊢
                  push_cast at hrec1 hrec2' hschur hinv h100 ⊢
                  linarith

/-! ### Superfast block-Hankel linear system solver `H * Z = Y` -/

/-- Superfast MBA solver for a `q × q` block-Hankel system `H * Z = Y` (with `s × s` blocks),
given the `2 * q - 1` Hankel blocks `H_blk k = H_{i, j}` (`i + j = k`), right-hand side
`Y ∈ F^{(q*s) × s}`, and randomness `θ : Fin q → BenesPair s F`.
Forms the width-2 `dispPlus` generator of `T = J_q * H`, runs `mbaInvM`, and applies `T⁻¹` to
`J_q * Y`. -/
noncomputable def mbaBlockHankelSolveM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s : ℕ} (hq : 1 ≤ q)
    (H_blk : Fin (2 * q - 1) → Matrix (Fin s) (Fin s) F)
    (Y : Matrix (Fin (q * s)) (Fin s) F) (θ : Fin q → BenesPair s F) :
    FreeM (FieldOpQuery F) (Option (Matrix (Fin (q * s)) (Fin s) F)) := do
  let row0 : Fin q → Matrix (Fin s) (Fin s) F :=
    fun j => H_blk ⟨q - 1 + j.1, by have := j.2; omega⟩
  let col0 : Fin q → Matrix (Fin s) (Fin s) F :=
    fun i => H_blk ⟨q - 1 - i.1, by have := i.2; omega⟩
  let gT := toeplitzDispGen hq row0 col0
  let ogTInv ← mbaInvM hmm q 2 gT θ
  match ogTInv with
  | none => pure none
  | some gTInv =>
      let JY := blockColOf (revBlocks (toBlockCol Y))
      let Z ← applyDispMinusM hmm gTInv JY
      pure (some Z)

/-- Simultaneous-RHS failure probability and exactness of `mbaBlockHankelSolveM`: whenever `H` has
Hankel blocks `H_blk` and `T = J_q * H` is strongly block-regular, a single random `θ` makes
`mbaBlockHankelSolveM` return `some (H⁻¹ * Y)` for EVERY `Y` simultaneously with failure
probability at most `6 * q * s * (s + 1) * Nat.clog 2 s / |F|`. -/
theorem mbaBlockHankelSolveM_forall_rhs_failProb_le {F : Type} [Field F] [DecidableEq F]
    [Fintype F] {ω c : ℝ} (hmm : HasMatMulBound F ω c) {q s : ℕ} (hq : 1 ≤ q)
    (H : Matrix (Fin (q * s)) (Fin (q * s)) F)
    (H_blk : Fin (2 * q - 1) → Matrix (Fin s) (Fin s) F)
    (hH_blk : ∀ (i j : Fin q),
      blockEntry H i j = H_blk ⟨i.1 + j.1, by have := i.2; have := j.2; omega⟩)
    (hreg : IsStronglyBlockRegular (blockRevMat q s * H)) :
    failProb (fun θ : Fin q → BenesPair s F =>
        ∀ Y : Matrix (Fin (q * s)) (Fin s) F,
          (mbaBlockHankelSolveM hmm hq H_blk Y θ).eval fieldOpOracle = some (H⁻¹ * Y)) ≤
      (6 * (q : ℝ) * (s : ℝ) * ((s : ℝ) + 1) * (Nat.clog 2 s : ℝ)) / (Fintype.card F : ℝ) := by
  set T := blockRevMat (R := F) q s * H
  have hT_entry : ∀ i j : Fin q,
      blockEntry T i j = H_blk ⟨q - 1 - i.1 + j.1, by have := i.2; have := j.2; omega⟩ := by
    intro i j
    ext a b
    simp only [blockEntry_apply, T, Matrix.mul_apply, blockRevMat_apply]
    rw [Finset.sum_eq_single (blockRevPerm q s (blockIdxEquiv q s (i, a)))]
    · have hinv := blockRevPerm_involutive q s (blockIdxEquiv q s (i, a))
      simp only [hinv, ↓reduceIte, one_mul]
      rw [blockRevPerm_block]
      have h1 := congrFun (congrFun (hH_blk (Fin.rev i) j) a) b
      rw [blockEntry_apply] at h1
      rw [h1]
      exact congrFun (congrFun (congrArg H_blk (Fin.ext (by simp [Fin.val_rev]; omega))) a) b
    · intro k _ hk
      have hne : blockIdxEquiv q s (i, a) ≠ blockRevPerm q s k := by
        intro heq
        apply hk
        have h2 := congrArg (blockRevPerm q s) heq
        rw [blockRevPerm_involutive] at h2
        exact h2.symm
      simp [hne]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hToep : ∀ (i j : Fin q) (hi : 1 ≤ i.1) (hj : 1 ≤ j.1),
      blockEntry T i j = blockEntry T ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ := by
    intro i j hi hj
    rw [hT_entry, hT_entry]
    congr 1; exact Fin.ext (by have := i.2; have := j.2; dsimp only; omega)
  let row0 : Fin q → Matrix (Fin s) (Fin s) F :=
    fun j => H_blk ⟨q - 1 + j.1, by have := j.2; omega⟩
  let col0 : Fin q → Matrix (Fin s) (Fin s) F :=
    fun i => H_blk ⟨q - 1 - i.1, by have := i.2; omega⟩
  have hgT : dispPlus T = dispOuter (toeplitzDispGen hq row0 col0) := by
    have h1 := dispPlus_eq_toeplitzDispGen hq T hToep
    have hrow : (fun j : Fin q => blockEntry T ⟨0, hq⟩ j) = row0 := by
      funext j; rw [hT_entry]; rfl
    have hcol : (fun i : Fin q => blockEntry T i ⟨0, hq⟩) = col0 := by
      funext i; rw [hT_entry]; rfl
    rwa [hrow, hcol] at h1
  have hJY : ∀ Y : Matrix (Fin (q * s)) (Fin s) F,
      blockColOf (revBlocks (toBlockCol Y)) = blockRevMat q s * Y := by
    intro Y
    ext r c
    obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv q s).surjective r
    simp only [blockColOf_apply, revBlocks_apply, toBlockCol_apply, Matrix.mul_apply,
      blockRevMat_apply]
    rw [Finset.sum_eq_single (blockRevPerm q s (blockIdxEquiv q s (i, a)))]
    · have hinv := blockRevPerm_involutive q s (blockIdxEquiv q s (i, a))
      simp only [hinv, ↓reduceIte, one_mul]
      rw [blockRevPerm_block]
      congr 1; congr 1; apply Prod.ext
      · exact Fin.ext (by simp [Fin.val_rev]; omega)
      · rfl
    · intro k _ hk
      have hne : blockIdxEquiv q s (i, a) ≠ blockRevPerm q s k := by
        intro heq; apply hk
        have h2 := congrArg (blockRevPerm q s) heq
        rw [blockRevPerm_involutive] at h2; exact h2.symm
      simp [hne]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hT_unit : IsUnit T := isStronglyBlockRegular_isUnit hreg
  have hJ_unit : IsUnit (blockRevMat (R := F) q s) := isUnit_blockRevMat q s
  have hH_unit : IsUnit H := by
    have hEq : H = blockRevMat (R := F) q s * T := by
      simp only [T, ← Matrix.mul_assoc, blockRevMat_mul_self, Matrix.one_mul]
    rw [hEq]; exact hJ_unit.mul hT_unit
  have hTinv_J : T⁻¹ * blockRevMat (R := F) q s = H⁻¹ := by
    have hHH : H * H⁻¹ = 1 :=
      Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH_unit)
    have hTT : T⁻¹ * T = 1 :=
      Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT_unit)
    calc T⁻¹ * blockRevMat (R := F) q s
        = T⁻¹ * blockRevMat (R := F) q s * (H * H⁻¹) := by rw [hHH, Matrix.mul_one]
      _ = (T⁻¹ * (blockRevMat (R := F) q s * H)) * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ := by rw [hTT, Matrix.one_mul]
  refine (failProb_mono ?_).trans (mbaInvM_failProb_le hmm q 2 T (toeplitzDispGen hq row0 col0)
    hreg hgT)
  intro θ ⟨gTInv, heval, hdisp⟩ Y
  simp only [mbaBlockHankelSolveM, eval_bind]
  rw [heval]
  simp only [eval_bind, eval_applyDispMinusM, eval_pure,
    matOfDispMinus_eq_of_dispMinus T⁻¹ gTInv hdisp, hJY Y, ← Matrix.mul_assoc, hTinv_J]

/-- Failure probability and exactness of `mbaBlockHankelSolveM`: whenever `H` has Hankel blocks
`H_blk` and `T = J_q * H` is strongly block-regular, `mbaBlockHankelSolveM` returns
`some (H⁻¹ * Y)` with failure probability at most `6 * q * s * (s + 1) * Nat.clog 2 s / |F|`. -/
theorem mbaBlockHankelSolveM_failProb_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) {q s : ℕ} (hq : 1 ≤ q)
    (H : Matrix (Fin (q * s)) (Fin (q * s)) F)
    (H_blk : Fin (2 * q - 1) → Matrix (Fin s) (Fin s) F)
    (hH_blk : ∀ (i j : Fin q),
      blockEntry H i j = H_blk ⟨i.1 + j.1, by have := i.2; have := j.2; omega⟩)
    (hreg : IsStronglyBlockRegular (blockRevMat q s * H))
    (Y : Matrix (Fin (q * s)) (Fin s) F) :
    failProb (fun θ : Fin q → BenesPair s F =>
        (mbaBlockHankelSolveM hmm hq H_blk Y θ).eval fieldOpOracle = some (H⁻¹ * Y)) ≤
      (6 * (q : ℝ) * (s : ℝ) * ((s : ℝ) + 1) * (Nat.clog 2 s : ℝ)) / (Fintype.card F : ℝ) :=
  (failProb_mono fun _ h => h Y).trans
    (mbaBlockHankelSolveM_forall_rhs_failProb_le hmm hq H H_blk hH_blk hreg)

/-- Unconditional worst-case field-operation cost of `mbaBlockHankelSolveM`:
`O(q * (log (q + 2))^6 * c * s^ω + q * s^2 * log s)` for all `q ≥ 1`, `s ≥ 1`, `ω ≥ 2`, `c ≥ 1`. -/
theorem countQueries_mbaBlockHankelSolveM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {q s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (H_blk : Fin (2 * q - 1) → Matrix (Fin s) (Fin s) F)
    (Y : Matrix (Fin (q * s)) (Fin s) F) (θ : Fin q → BenesPair s F) :
    ((mbaBlockHankelSolveM hmm hq H_blk Y θ).countQueries fieldOpOracle : ℝ) ≤
      120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
        ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
        (c * (s : ℝ) ^ ω) +
      12 * (q : ℝ) * (s : ℝ) ^ 2 * (Nat.clog 2 s : ℝ) := by
  simp only [mbaBlockHankelSolveM, countQueries_eq_cost_one, cost_bind]
  have hmba := countQueries_mbaInvM_le hmm hω hc hs q 2 hq
    (toeplitzDispGen hq (fun j => H_blk ⟨q - 1 + j.1, by have := j.2; omega⟩)
      (fun i => H_blk ⟨q - 1 - i.1, by have := i.2; omega⟩)) θ
  simp only [countQueries_eq_cost_one] at hmba
  have hcast4 : ((2 + 2 + Nat.clog 2 q : ℕ) : ℝ) = ((4 + Nat.clog 2 q : ℕ) : ℝ) := rfl
  rw [hcast4] at hmba
  cases ho : (mbaInvM hmm q 2 _ θ).eval fieldOpOracle with
  | none =>
      simp only [cost_pure, add_zero]
      have hnn : 0 ≤ 20000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
          ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
          (c * (s : ℝ) ^ ω) := by positivity
      linarith
  | some gTInv =>
      simp only [cost_bind, cost_pure, add_zero, Nat.cast_add]
      have happ := countQueries_applyDispMinusM_le hmm hω hc hs gTInv
        (blockColOf (revBlocks (toBlockCol Y)))
      simp only [countQueries_eq_cost_one] at happ
      have hq1 : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ 2 * q)
      have h4 : (16 : ℝ) ≤ ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 := by
        have : (4 : ℝ) ≤ ((4 + Nat.clog 2 q : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 4 ≤ 4 + Nat.clog 2 q)
        nlinarith
      have hL1 : (1 : ℝ) ≤ ((Nat.clog 2 q + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      have hnn : 0 ≤ (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
        positivity
      have happ' : ((applyDispMinusM hmm gTInv
          (blockColOf (revBlocks (toBlockCol Y)))).countQueries fieldOpOracle : ℝ) ≤
          20000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
            ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
            (c * (s : ℝ) ^ ω) := by
        have h1 : 2883 * ((2 + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) ≤ 17298 * (q : ℝ) := by
          have : ((2 + 1 : ℕ) : ℝ) = 3 := by norm_num
          rw [this]; linarith
        have h2 : 17298 * (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) ≤
            20000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
              ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
              (c * (s : ℝ) ^ ω) := by
          have h16 : (1 : ℝ) ≤ ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) := by
            nlinarith
          nlinarith
        have h3 := mul_le_mul_of_nonneg_right h1
          (show 0 ≤ ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) by positivity)
        simp only [countQueries_eq_cost_one]
        linarith
      simp only [countQueries_eq_cost_one] at happ'
      push_cast at hmba happ' ⊢
      linarith

end Papers.arxiv_2607_05800
