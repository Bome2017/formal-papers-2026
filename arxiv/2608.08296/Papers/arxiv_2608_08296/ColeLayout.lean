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


public import Papers.arxiv_2608_08296.ColeNodeMerge

/-!
# Stage Invariant and Word-Expression Layout for Cole's Parallel Merge Sort

This module defines `ColeStageInv` (the three-array flat stage invariant for Cole's 1988 pipelined
CREW merge sort) together with load-free `WExpr` implementations of `coleListSize`, `coleSupSize`,
`coleStride`, and `coleStageOff` and their word-fitting and exact-evaluation specifications.

## Main definitions

- `WExpr.hasNoLoad`: syntactic check that a `WExpr` contains no memory `.load`.
- `ColeStageInv`: three-array flat stage invariant `(L_arr, rA_arr, rSup_arr)` at stage `t`.
- `coleListSizeExpr`, `coleSupSizeExpr`, `coleStrideExpr`, `coleStageOffExpr`: `WExpr` evaluators.

## Main results

- `WExpr.not_reads_of_hasNoLoad`: any `hasNoLoad` expression reads zero memory cells.
- `coleListSizeExpr_spec`, `coleSupSizeExpr_spec`, `coleStrideExpr_spec`, `coleStageOffExpr_spec`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Load-free word expressions read zero memory cells -/

/-- Syntactic check that a `WExpr` contains no `.load` subexpression. -/
@[expose] def WExpr.hasNoLoad : WExpr → Bool
  | .const _ | .reg _ | .wordWidth => true
  | .load _ _ => false
  | .unop _ e => e.hasNoLoad
  | .binop _ e₁ e₂ => e₁.hasNoLoad && e₂.hasNoLoad
  | .ite c t f => c.hasNoLoad && t.hasNoLoad && f.hasNoLoad

/-- Any expression with `hasNoLoad = true` reads zero memory cells under every machine state. -/
theorem WExpr.not_reads_of_hasNoLoad {e : WExpr} (h : e.hasNoLoad = true)
    (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ) (p : ArrId × ℕ) :
    ¬ e.Reads w mem arrEnv env p := by
  induction e with
  | const _ => exact id
  | reg _ => exact id
  | wordWidth => exact id
  | load _ _ => simp [WExpr.hasNoLoad] at h
  | unop _ e ih => exact ih h
  | binop _ e₁ e₂ ih₁ ih₂ =>
    simp only [WExpr.hasNoLoad, Bool.and_eq_true] at h
    rintro (h1 | h2)
    · exact ih₁ h.1 h1
    · exact ih₂ h.2 h2
  | ite c t f ihc iht ihf =>
    simp only [WExpr.hasNoLoad, Bool.and_eq_true] at h
    rintro (hc | hb)
    · exact ihc h.1.1 hc
    · split_ifs at hb
      · exact iht h.1.2 hb
      · exact ihf h.2 hb

/-! ### Three-array flat stage invariant -/

/-- Three-array flat stage invariant `ColeStageInv k keys h t mem L_arr rA_arr rSup_arr` at stage
`t` (`t ≤ 3 * h`) of Cole's pipelined merge sort. -/
@[expose] def ColeStageInv (k : ℕ) (keys : ℕ → ℕ) (h t : ℕ)
    (mem : Mem) (L_arr rA_arr rSup_arr : ArrId) : Prop :=
  let lt := coleLt k keys
  (∀ i ≤ h, t ≤ 3 * i + 2 → ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleListSize i t),
    mem L_arr (coleStageOff h t i + u * coleListSize i t + p) =
      (coleList lt i u t)[p]'(by rw [length_coleList]; exact hp)) ∧
  (∀ i, 1 ≤ i → i ≤ h → 2 * i < t → t ≤ 3 * i → ∀ u < 2 ^ (h - i),
    ∀ p (hp : p < coleListSize i t),
    mem rA_arr (coleStageOff h t i + u * coleListSize i t + p) =
      rankOf lt (coleSup lt (i - 1) (2 * u) t)
        ((coleList lt i u t)[p]'(by rw [length_coleList]; exact hp))) ∧
  (∀ i < h, ∀ ht : t ≤ 3 * i + 2, ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleSupSize i t),
    mem rSup_arr (coleStageOff h t i + u * coleListSize i t + p) =
      rankOf lt (coleSup lt i u (t + 1))
        ((coleSup lt i u t)[p]'(by rw [length_coleSup lt (by omega)]; exact hp)))

/-! ### Word expressions for Cole's stage layout functions -/

/-- `WExpr` computing `coleListSize i t`. -/
@[expose] def coleListSizeExpr (iE tE : WExpr) : WExpr :=
  .ite (.eq iE (.const 0)) (.const 1)
    (.ite (.le tE (.mul (.const 2) iE)) (.const 0)
      (.shl (.const 1)
        (.ite (.le iE (.sub tE (.mul (.const 2) iE))) iE (.sub tE (.mul (.const 2) iE)))))

/-- `WExpr` computing `coleSupSize i t`. -/
@[expose] def coleSupSizeExpr (iE tE : WExpr) : WExpr :=
  .ite (.le tE (.add (.mul (.const 2) iE) (.const 2))) (.const 0)
    (.shl (.const 1)
      (.ite (.le iE (.sub tE (.add (.mul (.const 2) iE) (.const 3))))
        iE (.sub tE (.add (.mul (.const 2) iE) (.const 3)))))

/-- `WExpr` computing `coleStride i t`. -/
@[expose] def coleStrideExpr (iE tE : WExpr) : WExpr :=
  .ite (.le tE (.add (.mul (.const 3) iE) (.const 1))) (.const 4)
    (.ite (.eq tE (.add (.mul (.const 3) iE) (.const 2))) (.const 2) (.const 1))

/-- `WExpr` computing `coleStageOff h t i` given `hE, P_E (= 2^h), tE, iE`. -/
@[expose] def coleStageOffExpr (hE PE tE iE : WExpr) : WExpr :=
  .ite (.eq tE (.add (.mul (.const 3) iE) (.const 2))) (.const 0)
    (.ite (.eq tE (.add (.mul (.const 3) iE) (.const 1))) PE
      (.sub
        (.add (.mul (.const 2) PE)
          (.mul (.const 2)
            (.shl (.const 1)
              (.sub (.add hE tE)
                (.mul (.const 3) (.div (.add tE (.const 2)) (.const 3)))))))
        (.mul (.const 2)
          (.shl (.const 1) (.sub (.add hE tE) (.mul (.const 3) iE))))))

/-- Exact word-fitting, evaluation, and zero-read specification of `coleListSizeExpr`. -/
theorem coleListSizeExpr_spec {w : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {iE tE : WExpr} {i t : ℕ}
    (hw : 4 ≤ w)
    (hiF : iE.Fits w mem arrEnv env) (htF : tE.Fits w mem arrEnv env)
    (hiE : iE.eval w mem arrEnv env = i) (htE : tE.eval w mem arrEnv env = t)
    (hiN : iE.hasNoLoad = true) (htN : tE.hasNoLoad = true)
    (h2i : 2 * i < 2 ^ w) (hpow : 2 ^ i < 2 ^ w) :
    (coleListSizeExpr iE tE).Fits w mem arrEnv env ∧
    (coleListSizeExpr iE tE).eval w mem arrEnv env = coleListSize i t ∧
    (∀ p, ¬ (coleListSizeExpr iE tE).Reads w mem arrEnv env p) := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have h2iF : (WExpr.mul (.const 2) iE).Fits w mem arrEnv env :=
    WExpr.fits_mul (WExpr.fits_const (by omega)) hiF (by simp [hiE]; omega)
  have hsubF : (WExpr.sub tE (.mul (.const 2) iE)).Fits w mem arrEnv env :=
    WExpr.fits_sub htF h2iF
  have hminF : (WExpr.ite (.le iE (.sub tE (.mul (.const 2) iE)))
      iE (.sub tE (.mul (.const 2) iE))).Fits w mem arrEnv env :=
    WExpr.fits_ite (WExpr.fits_le (w := w) (by omega) hiF hsubF) (fun _ ↦ hiF) (fun _ ↦ hsubF)
  have hminVal : (WExpr.ite (.le iE (.sub tE (.mul (.const 2) iE)))
      iE (.sub tE (.mul (.const 2) iE))).eval w mem arrEnv env = min i (t - 2 * i) := by
    simp only [WExpr.eval_const, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_le,
        WordBinOp.eval_sub, WordBinOp.eval_mul, hiE, htE]
    split_ifs <;> omega
  refine ⟨?_, ?_, fun p ↦ WExpr.not_reads_of_hasNoLoad (by
    simp [coleListSizeExpr, WExpr.hasNoLoad, hiN, htN]) w mem arrEnv env p⟩
  · unfold coleListSizeExpr
    refine WExpr.fits_ite (WExpr.fits_eq (w := w) (by omega) hiF (WExpr.fits_const (by omega)))
      (fun _ ↦ WExpr.fits_const (by omega)) (fun _ ↦ ?_)
    refine WExpr.fits_ite (WExpr.fits_le (w := w) (by omega) htF h2iF)
      (fun _ ↦ WExpr.fits_const (by omega)) (fun _ ↦ ?_)
    refine WExpr.fits_shl (WExpr.fits_const (by omega)) hminF ?_
    rw [hminVal]
    change 1 <<< min i (t - 2 * i) < 2 ^ w
    rw [Nat.shiftLeft_eq, one_mul]
    exact lt_of_le_of_lt (two_pow_le_of_le (Nat.min_le_left _ _)) hpow
  · unfold coleListSizeExpr; rw [coleListSize_eq_if]
    by_cases hi0 : i = 0
    · simp [hiE, hi0]
    · by_cases hle : t ≤ 2 * i
      · simp [hiE, htE, hi0, hle]
      · simp only [WExpr.eval_const, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_eq,
          WordBinOp.eval_le, WordBinOp.eval_sub, WordBinOp.eval_mul, WordBinOp.eval_shl, hiE, htE,
          hi0, hle, ite_false]
        have hm := hminVal
        simp only [WExpr.eval_const, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_le,
            WordBinOp.eval_sub, WordBinOp.eval_mul, hiE, htE] at hm
        rw [hm, Nat.shiftLeft_eq, one_mul]; simp

/-- Exact word-fitting, evaluation, and zero-read specification of `coleSupSizeExpr`. -/
theorem coleSupSizeExpr_spec {w : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {iE tE : WExpr} {i t : ℕ}
    (hw : 4 ≤ w)
    (hiF : iE.Fits w mem arrEnv env) (htF : tE.Fits w mem arrEnv env)
    (hiE : iE.eval w mem arrEnv env = i) (htE : tE.eval w mem arrEnv env = t)
    (hiN : iE.hasNoLoad = true) (htN : tE.hasNoLoad = true)
    (h2i3 : 2 * i + 3 < 2 ^ w) (hpow : 2 ^ i < 2 ^ w) :
    (coleSupSizeExpr iE tE).Fits w mem arrEnv env ∧
    (coleSupSizeExpr iE tE).eval w mem arrEnv env = coleSupSize i t ∧
    (∀ p, ¬ (coleSupSizeExpr iE tE).Reads w mem arrEnv env p) := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have h2iF : (WExpr.mul (.const 2) iE).Fits w mem arrEnv env :=
    WExpr.fits_mul (WExpr.fits_const (by omega)) hiF (by simp [hiE]; omega)
  have h2i2F : (WExpr.add (.mul (.const 2) iE) (.const 2)).Fits w mem arrEnv env :=
    WExpr.fits_add h2iF (WExpr.fits_const (by omega))
      (by simp [hiE]; omega)
  have h2i3F : (WExpr.add (.mul (.const 2) iE) (.const 3)).Fits w mem arrEnv env :=
    WExpr.fits_add h2iF (WExpr.fits_const (by omega))
      (by simp [hiE]; omega)
  have hsubF : (WExpr.sub tE (.add (.mul (.const 2) iE) (.const 3))).Fits w mem arrEnv env :=
    WExpr.fits_sub htF h2i3F
  have hminF : (WExpr.ite (.le iE (.sub tE (.add (.mul (.const 2) iE) (.const 3))))
      iE (.sub tE (.add (.mul (.const 2) iE) (.const 3)))).Fits w mem arrEnv env :=
    WExpr.fits_ite (WExpr.fits_le (w := w) (by omega) hiF hsubF) (fun _ ↦ hiF) (fun _ ↦ hsubF)
  have hminVal : (WExpr.ite (.le iE (.sub tE (.add (.mul (.const 2) iE) (.const 3))))
      iE (.sub tE (.add (.mul (.const 2) iE) (.const 3)))).eval w mem arrEnv env =
      min i (t - 2 * i - 3) := by
    simp only [WExpr.eval_const, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_le,
        WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, hiE, htE]
    split_ifs <;> omega
  refine ⟨?_, ?_, fun p ↦ WExpr.not_reads_of_hasNoLoad (by
    simp [coleSupSizeExpr, WExpr.hasNoLoad, hiN, htN]) w mem arrEnv env p⟩
  · unfold coleSupSizeExpr
    refine WExpr.fits_ite (WExpr.fits_le (w := w) (by omega) htF h2i2F)
      (fun _ ↦ WExpr.fits_const (by omega)) (fun _ ↦ ?_)
    refine WExpr.fits_shl (WExpr.fits_const (by omega)) hminF ?_
    rw [hminVal]
    change 1 <<< min i (t - 2 * i - 3) < 2 ^ w
    rw [Nat.shiftLeft_eq, one_mul]
    exact lt_of_le_of_lt (two_pow_le_of_le (Nat.min_le_left _ _)) hpow
  · unfold coleSupSizeExpr; rw [coleSupSize_eq_if]
    by_cases hle : t ≤ 2 * i + 2
    · simp [hiE, htE, hle]
    · simp only [WExpr.eval_const, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_le,
        WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, WordBinOp.eval_shl, hiE, htE,
        hle, ite_false]
      have hm := hminVal
      simp only [WExpr.eval_const, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_le,
          WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, hiE, htE]
        at hm
      rw [hm, Nat.shiftLeft_eq, one_mul]; simp

/-- Exact word-fitting, evaluation, and zero-read specification of `coleStrideExpr`. -/
theorem coleStrideExpr_spec {w : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {iE tE : WExpr} {i t : ℕ}
    (hw : 4 ≤ w)
    (hiF : iE.Fits w mem arrEnv env) (htF : tE.Fits w mem arrEnv env)
    (hiE : iE.eval w mem arrEnv env = i) (htE : tE.eval w mem arrEnv env = t)
    (hiN : iE.hasNoLoad = true) (htN : tE.hasNoLoad = true)
    (h3i2 : 3 * i + 2 < 2 ^ w) :
    (coleStrideExpr iE tE).Fits w mem arrEnv env ∧
    (coleStrideExpr iE tE).eval w mem arrEnv env = coleStride i t ∧
    (∀ p, ¬ (coleStrideExpr iE tE).Reads w mem arrEnv env p) := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have h3iF : (WExpr.mul (.const 3) iE).Fits w mem arrEnv env :=
    WExpr.fits_mul (WExpr.fits_const (by omega)) hiF (by simp [hiE]; omega)
  have h3i1F : (WExpr.add (.mul (.const 3) iE) (.const 1)).Fits w mem arrEnv env :=
    WExpr.fits_add h3iF (WExpr.fits_const (by omega))
      (by simp [hiE]; omega)
  have h3i2F : (WExpr.add (.mul (.const 3) iE) (.const 2)).Fits w mem arrEnv env :=
    WExpr.fits_add h3iF (WExpr.fits_const (by omega))
      (by simp [hiE]; omega)
  refine ⟨?_, ?_, fun p ↦ WExpr.not_reads_of_hasNoLoad (by
    simp [coleStrideExpr, WExpr.hasNoLoad, hiN, htN])
      w mem arrEnv env p⟩
  · unfold coleStrideExpr
    refine WExpr.fits_ite (WExpr.fits_le (w := w) (by omega) htF h3i1F)
      (fun _ ↦ WExpr.fits_const (by omega)) (fun _ ↦ ?_)
    exact WExpr.fits_ite (WExpr.fits_eq (w := w) (by omega) htF h3i2F)
      (fun _ ↦ WExpr.fits_const (by omega)) (fun _ ↦ WExpr.fits_const (by omega))
  · unfold coleStrideExpr; rw [coleStride_eq_if]
    simp only [WExpr.eval_const, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_le,
        WordBinOp.eval_eq, WordBinOp.eval_add, WordBinOp.eval_mul, hiE, htE]
    split_ifs <;> omega

/-- Exact word-fitting, evaluation, and zero-read specification of `coleStageOffExpr`. -/
theorem coleStageOffExpr_spec {w : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {hE PE tE iE : WExpr} {h t i : ℕ}
    (hw : 4 ≤ w)
    (hhF : hE.Fits w mem arrEnv env) (hPF : PE.Fits w mem arrEnv env)
    (htF : tE.Fits w mem arrEnv env) (hiF : iE.Fits w mem arrEnv env)
    (hhE : hE.eval w mem arrEnv env = h) (hPE : PE.eval w mem arrEnv env = 2 ^ h)
    (htE : tE.eval w mem arrEnv env = t) (hiE : iE.eval w mem arrEnv env = i)
    (hhN : hE.hasNoLoad = true) (hPN : PE.hasNoLoad = true)
    (htN : tE.hasNoLoad = true) (hiN : iE.hasNoLoad = true)
    (htle : t ≤ 3 * i + 2) (h4P : 4 * 2 ^ h < 2 ^ w)
    (hht : h + t + 2 < 2 ^ w) (h3i2 : 3 * i + 2 < 2 ^ w) :
    (coleStageOffExpr hE PE tE iE).Fits w mem arrEnv env ∧
    (coleStageOffExpr hE PE tE iE).eval w mem arrEnv env = coleStageOff h t i ∧
    (∀ p, ¬ (coleStageOffExpr hE PE tE iE).Reads w mem arrEnv env p) := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have h3iF : (WExpr.mul (.const 3) iE).Fits w mem arrEnv env :=
    WExpr.fits_mul (WExpr.fits_const (by omega)) hiF (by simp [hiE]; omega)
  have h3i1F : (WExpr.add (.mul (.const 3) iE) (.const 1)).Fits w mem arrEnv env :=
    WExpr.fits_add h3iF (WExpr.fits_const (by omega))
      (by simp [hiE]; omega)
  have h3i2F : (WExpr.add (.mul (.const 3) iE) (.const 2)).Fits w mem arrEnv env :=
    WExpr.fits_add h3iF (WExpr.fits_const (by omega))
      (by simp [hiE]; omega)
  have ht2F : (WExpr.add tE (.const 2)).Fits w mem arrEnv env :=
    WExpr.fits_add htF (WExpr.fits_const (by omega)) (by simp [htE]; omega)
  have hi0F : (WExpr.div (.add tE (.const 2)) (.const 3)).Fits w mem arrEnv env :=
    WExpr.fits_div ht2F (WExpr.fits_const (by omega)) (by simp)
  have h3i0F :
      (WExpr.mul (.const 3) (.div (.add tE (.const 2)) (.const 3))).Fits w mem arrEnv env :=
    WExpr.fits_mul (WExpr.fits_const (by omega)) hi0F
      (by simp [htE]; omega)
  have hhtF : (WExpr.add hE tE).Fits w mem arrEnv env :=
    WExpr.fits_add hhF htF (by simp [hhE, htE]; omega)
  have hE0F : (WExpr.shl (.const 1)
      (.sub (.add hE tE) (.mul (.const 3) (.div (.add tE (.const 2)) (.const 3))))).Fits
        w mem arrEnv env := by
    refine WExpr.fits_shl (WExpr.fits_const (by omega)) (WExpr.fits_sub hhtF h3i0F) ?_
    simp only [WExpr.eval_const, WExpr.eval_binop, WordBinOp.eval_sub, WordBinOp.eval_add,
        WordBinOp.eval_mul, WordBinOp.eval_div, hhE, htE]
    rw [Nat.shiftLeft_eq, one_mul]
    have hle : 2 ^ (h + t - 3 * ((t + 2) / 3)) ≤ 2 ^ h := two_pow_le_of_le (by omega)
    omega
  refine ⟨?_, ?_, fun p ↦ WExpr.not_reads_of_hasNoLoad (by
    simp [coleStageOffExpr, WExpr.hasNoLoad, hhN, hPN, htN, hiN]) w mem arrEnv env p⟩
  · unfold coleStageOffExpr
    refine WExpr.fits_ite (WExpr.fits_eq (w := w) (by omega) htF h3i2F)
      (fun _ ↦ WExpr.fits_const (by omega)) (fun hne2 ↦ ?_)
    refine WExpr.fits_ite (WExpr.fits_eq (w := w) (by omega) htF h3i1F)
      (fun _ ↦ hPF) (fun hne1 ↦ ?_)
    have ht3i : t ≤ 3 * i := by
      simp only [WExpr.eval_const, WExpr.eval_binop, WordBinOp.eval_eq, WordBinOp.eval_add,
          WordBinOp.eval_mul, htE, hiE] at hne2 hne1
      split_ifs at hne2; split_ifs at hne1; omega
    have hEdF : (WExpr.shl (.const 1) (.sub (.add hE tE) (.mul (.const 3) iE))).Fits
        w mem arrEnv env := by
      refine WExpr.fits_shl (WExpr.fits_const (by omega)) (WExpr.fits_sub hhtF h3iF) ?_
      simp only [WExpr.eval_const, WExpr.eval_binop, WordBinOp.eval_sub, WordBinOp.eval_add,
          WordBinOp.eval_mul, hhE, htE, hiE]
      rw [Nat.shiftLeft_eq, one_mul]
      have hle : 2 ^ (h + t - 3 * i) ≤ 2 ^ h := two_pow_le_of_le (by omega)
      omega
    have h2PF : (WExpr.mul (.const 2) PE).Fits w mem arrEnv env :=
      WExpr.fits_mul (WExpr.fits_const (by omega)) hPF (by simp [hPE]; omega)
    have h2E0F : (WExpr.mul (.const 2)
        (.shl (.const 1)
          (.sub (.add hE tE) (.mul (.const 3) (.div (.add tE (.const 2)) (.const 3)))))).Fits
          w mem arrEnv env := by
      refine WExpr.fits_mul (WExpr.fits_const (by omega)) hE0F ?_
      simp only [WExpr.eval_const, WExpr.eval_binop, WordBinOp.eval_shl, WordBinOp.eval_sub,
          WordBinOp.eval_add, WordBinOp.eval_mul, WordBinOp.eval_div, hhE, htE]
      rw [Nat.shiftLeft_eq, one_mul]
      have hle : 2 ^ (h + t - 3 * ((t + 2) / 3)) ≤ 2 ^ h := two_pow_le_of_le (by omega)
      omega
    have h2EdF : (WExpr.mul (.const 2)
        (.shl (.const 1) (.sub (.add hE tE) (.mul (.const 3) iE)))).Fits w mem arrEnv env := by
      refine WExpr.fits_mul (WExpr.fits_const (by omega)) hEdF ?_
      simp only [WExpr.eval_const, WExpr.eval_binop, WordBinOp.eval_shl, WordBinOp.eval_sub,
          WordBinOp.eval_add, WordBinOp.eval_mul, hhE, htE, hiE]
      rw [Nat.shiftLeft_eq, one_mul]
      have hle : 2 ^ (h + t - 3 * i) ≤ 2 ^ h := two_pow_le_of_le (by omega)
      omega
    refine WExpr.fits_sub (WExpr.fits_add h2PF h2E0F ?_) h2EdF
    simp only [WExpr.eval_const, WExpr.eval_binop, WordBinOp.eval_mul, WordBinOp.eval_shl,
        WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_div, hPE, hhE, htE]
    rw [Nat.shiftLeft_eq, one_mul]
    have hle : 2 ^ (h + t - 3 * ((t + 2) / 3)) ≤ 2 ^ h := two_pow_le_of_le (by omega)
    omega
  · unfold coleStageOffExpr; rw [coleStageOff_eq_if]
    dsimp only
    simp only [WExpr.eval_const, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_eq,
        WordBinOp.eval_add, WordBinOp.eval_sub, WordBinOp.eval_mul, WordBinOp.eval_div,
        WordBinOp.eval_shl, hhE, hPE, htE, hiE]
    by_cases h2 : t = 3 * i + 2
    · simp [h2]
    · by_cases h1 : t = 3 * i + 1
      · simp [h1]
      · simp [h1, h2, Nat.shiftLeft_eq]

end Papers.arxiv_2608_08296
