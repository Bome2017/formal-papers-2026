module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04809.BruhatBijection

import Mathlib.Tactic.FinCases

/-!
# Balanced Parametrizations and Recursive Coordinate Equations

This module formalizes the block and parity parametrizations ($A_k$, $B_k$, $B_k^\circ$), the
minimum and maximum insertion maps ($I_d^-$ and $I_h^+$), the induced bijection $F_k$ on
$\mathfrak{S}_k \times \mathfrak{S}_k$, and the simultaneous inductive proof of properties
$(D_k)$ and $(E_k)$ from Section 8 of S. Pan, M. Skandera, and J. Wang, *From Unit Interval
Orders to Totally Nonnegative Matrices: Permanental Inequalities and Bruhat-Increasing
Bijections* (`arXiv:2610.04809`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_04809.paramA`, `Papers.arxiv_2610_04809.paramAEquiv`: the block
  parametrization $A_k : \mathfrak{S}_k \times \mathfrak{S}_k \simeq \mathfrak{A}_{2k}$.
* `Papers.arxiv_2610_04809.paramB`, `Papers.arxiv_2610_04809.paramBEquiv`,
  `Papers.arxiv_2610_04809.paramBcirc`: the parity-alternating parametrizations
  $B_k : \mathfrak{S}_k \times \mathfrak{S}_k \simeq \mathfrak{B}_{2k}$ and
  $B_{k+1}^\circ : \mathfrak{S}_{k+1} \times \mathfrak{S}_k \to \mathfrak{B}_{2k+1}$.
* `Papers.arxiv_2610_04809.insMin`, `Papers.arxiv_2610_04809.insMax`: minimum and maximum
  insertions $I_d^-$ and $I_h^+$, with `mapRU` and `inss` intertwining lemmas.
* `Papers.arxiv_2610_04809.paramF`, `Papers.arxiv_2610_04809.paramF_mapRU`,
  `Papers.arxiv_2610_04809.paramF_insMin_insMax`: the coordinate bijection $F_k$ representing
  $f_{2k}$, together with properties $(D_k)$ and $(E_{k+1})$.
-/

public section

namespace Papers.arxiv_2610_04809

/-! ### Section 1: Block and Parity Parametrizations `paramA`, `paramB`, `paramBcirc` -/

private theorem paramA_inv_aux {k : ℕ} (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin k))
    (hσ : ∀ i, σ₂ (σ₁ i) = i) (hτ : ∀ i, τ₂ (τ₁ i) = i) (x : Fin (2 * k)) :
    (let y : Fin (2 * k) :=
      if h : x.val < k then ⟨(σ₁ ⟨x.val, h⟩).val, by omega⟩
      else ⟨k + (τ₁ ⟨x.val - k, by omega⟩).val, by omega⟩
    if h : y.val < k then ⟨(σ₂ ⟨y.val, h⟩).val, by omega⟩
    else ⟨k + (τ₂ ⟨y.val - k, by omega⟩).val, by omega⟩) = x := by
  apply Fin.ext; by_cases hx : x.val < k
  · have hσ' : (σ₁ ⟨x.val, hx⟩).val < k := (σ₁ ⟨x.val, hx⟩).isLt
    dsimp only; simp only [hx, ↓reduceDIte, hσ']; exact congrArg Fin.val (hσ ⟨x.val, hx⟩)
  · have hτ' : ¬ k + (τ₁ ⟨x.val - k, by omega⟩).val < k := by omega
    dsimp only; simp only [hx, ↓reduceDIte, hτ']
    have hsub : (⟨k + (τ₁ ⟨x.val - k, by omega⟩).val - k, by omega⟩ : Fin k) =
        τ₁ ⟨x.val - k, by omega⟩ := by ext; dsimp only; omega
    rw [hsub, hτ]; dsimp only; omega

/-- Block parametrization $A_k(\sigma, \tau) \in \mathfrak{A}_{2k}$ placing $\sigma$ on the
lower half `{0, ..., k - 1}` and `k + τ` on the upper half `{k, ..., 2k - 1}`. -/
def paramA (k : ℕ) (σ τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k)) where
  toFun i := if h : i.val < k then ⟨(σ ⟨i.val, h⟩).val, by omega⟩
    else ⟨k + (τ ⟨i.val - k, by omega⟩).val, by omega⟩
  invFun j := if h : j.val < k then ⟨(σ.symm ⟨j.val, h⟩).val, by omega⟩
    else ⟨k + (τ.symm ⟨j.val - k, by omega⟩).val, by omega⟩
  left_inv := paramA_inv_aux σ σ.symm τ τ.symm σ.symm_apply_apply τ.symm_apply_apply
  right_inv := paramA_inv_aux σ.symm σ τ.symm τ σ.apply_symm_apply τ.apply_symm_apply

theorem paramA_def (k : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    (paramA k σ τ : Fin (2 * k) → Fin (2 * k)) = fun i ↦
      if h : i.val < k then ⟨(σ ⟨i.val, h⟩).val, by omega⟩
      else ⟨k + (τ ⟨i.val - k, by omega⟩).val, by omega⟩ := by rfl

@[simp, grind =]
theorem paramA_apply_lt {k : ℕ} (σ τ : Equiv.Perm (Fin k)) {i : Fin (2 * k)} (hi : i.val < k) :
    paramA k σ τ i = ⟨(σ ⟨i.val, hi⟩).val, by omega⟩ := by
  change (if h : i.val < k then _ else _) = _; simp [hi]

@[simp, grind =]
theorem paramA_apply_ge {k : ℕ} (σ τ : Equiv.Perm (Fin k)) {i : Fin (2 * k)} (hi : k ≤ i.val) :
    paramA k σ τ i = ⟨k + (τ ⟨i.val - k, by omega⟩).val, by omega⟩ := by
  change (if h : i.val < k then _ else _) = _; simp [not_lt.mpr hi]

@[simp]
theorem paramA_symm (k : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    (paramA k σ τ).symm = paramA k σ.symm τ.symm := by rfl

theorem paramA_mem_setAn {k : ℕ} (σ τ : Equiv.Perm (Fin k)) : paramA k σ τ ∈ setAn (2 * k) := by
  refine mem_setAn.mpr fun i hi ↦ ?_
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv] at hi ⊢; rw [paramA_apply_lt σ τ hi]; exact (σ ⟨i.val, hi⟩).isLt

@[simp]
theorem paramA_one (k : ℕ) : paramA k 1 1 = 1 := by
  ext i; by_cases hi : i.val < k
  · rw [paramA_apply_lt 1 1 hi]; rfl
  · rw [paramA_apply_ge 1 1 (not_lt.mp hi)]; dsimp only [Equiv.Perm.coe_one, id_eq]; omega

private def paramAProj₁ {k : ℕ} (w : {w // w ∈ setAn (2 * k)}) : Equiv.Perm (Fin k) where
  toFun i := ⟨(w.1 ⟨i.val, by omega⟩).val, by
    have := mem_setAn.mp w.2 ⟨i.val, by omega⟩ (by dsimp only; omega); omega⟩
  invFun j := ⟨(w.1.symm ⟨j.val, by omega⟩).val, by
    have hlt : (w.1 (w.1.symm ⟨j.val, by omega⟩)).val < (2 * k) / 2 := by
      rw [w.1.apply_symm_apply]; dsimp only; omega
    have := (val_lt_half_iff_of_mem_setAn w.2 _).mp hlt; omega⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp

private def paramAProj₂ {k : ℕ} (w : {w // w ∈ setAn (2 * k)}) : Equiv.Perm (Fin k) where
  toFun i := ⟨(w.1 ⟨k + i.val, by omega⟩).val - k, by omega⟩
  invFun j := ⟨(w.1.symm ⟨k + j.val, by omega⟩).val - k, by omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hge := (half_le_val_iff_of_mem_setAn w.2 ⟨k + i.val, by omega⟩).mpr
      (by dsimp only; omega)
    have hmk : (⟨k + ((w.1 ⟨k + i.val, by omega⟩).val - k), by omega⟩ : Fin (2 * k)) =
        w.1 ⟨k + i.val, by omega⟩ := by ext; dsimp only; omega
    rw [hmk, w.1.symm_apply_apply]; dsimp only; omega
  right_inv j := by
    apply Fin.ext; dsimp only
    have hge : (2 * k) / 2 ≤ (w.1 (w.1.symm ⟨k + j.val, by omega⟩)).val := by
      rw [w.1.apply_symm_apply]; dsimp only; omega
    have hsymm := (half_le_val_iff_of_mem_setAn w.2 _).mp hge
    have hmk : (⟨k + ((w.1.symm ⟨k + j.val, by omega⟩).val - k), by omega⟩ : Fin (2 * k)) =
        w.1.symm ⟨k + j.val, by omega⟩ := by ext; dsimp only; omega
    rw [hmk, w.1.apply_symm_apply]; dsimp only; omega

/-- Equivalence $\mathfrak{S}_k \times \mathfrak{S}_k \simeq \mathfrak{A}_{2k}$ via $A_k$. -/
def paramAEquiv (k : ℕ) : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) ≃ {w // w ∈ setAn (2 * k)} where
  toFun p := ⟨paramA k p.1 p.2, paramA_mem_setAn p.1 p.2⟩
  invFun w := (paramAProj₁ w, paramAProj₂ w)
  left_inv := fun ⟨σ, τ⟩ ↦ by
    refine Prod.ext (Equiv.ext fun i ↦ Fin.ext ?_) (Equiv.ext fun i ↦ Fin.ext ?_)
    · change (paramA k σ τ ⟨i.val, _⟩).val = (σ i).val; rw [paramA_apply_lt σ τ i.isLt]
    · change (paramA k σ τ ⟨k + i.val, _⟩).val - k = (τ i).val
      rw [paramA_apply_ge σ τ (by dsimp only; omega)]; dsimp only
      have hidx : (⟨k + i.val - k, by omega⟩ : Fin k) = i := by ext; dsimp only; omega
      rw [hidx]; omega
  right_inv w := by
    refine Subtype.ext (Equiv.ext fun i ↦ Fin.ext ?_)
    by_cases hi : i.val < k
    · rw [paramA_apply_lt _ _ hi]; rfl
    · rw [paramA_apply_ge _ _ (not_lt.mp hi)]
      change k + ((w.1 ⟨k + (i.val - k), _⟩).val - k) = (w.1 i).val
      have hge := (half_le_val_iff_of_mem_setAn w.2 ⟨k + (i.val - k), by omega⟩).mpr
        (by dsimp only; omega)
      have hidx : (⟨k + (i.val - k), by omega⟩ : Fin (2 * k)) = i := by ext; dsimp only; omega
      rw [hidx] at hge ⊢; omega

@[simp]
theorem paramAEquiv_apply_coe (k : ℕ) (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
    (paramAEquiv k p).1 = paramA k p.1 p.2 := by rfl

theorem paramA_inj {k : ℕ} {σ₁ τ₁ σ₂ τ₂ : Equiv.Perm (Fin k)}
    (h : paramA k σ₁ τ₁ = paramA k σ₂ τ₂) : σ₁ = σ₂ ∧ τ₁ = τ₂ :=
  Prod.mk.inj ((paramAEquiv k).injective (Subtype.ext h))

@[simp]
theorem paramA_eq_paramA_iff {k : ℕ} {σ₁ τ₁ σ₂ τ₂ : Equiv.Perm (Fin k)} :
    paramA k σ₁ τ₁ = paramA k σ₂ τ₂ ↔ σ₁ = σ₂ ∧ τ₁ = τ₂ :=
  ⟨paramA_inj, fun ⟨hσ, hτ⟩ ↦ hσ ▸ hτ ▸ rfl⟩

private theorem paramB_inv_aux {k : ℕ} (α₁ α₂ β₁ β₂ : Equiv.Perm (Fin k))
    (hα : ∀ i, α₂ (α₁ i) = i) (hβ : ∀ i, β₂ (β₁ i) = i) (x : Fin (2 * k)) :
    (let y : Fin (2 * k) :=
      if x.val % 2 = 0 then ⟨2 * (α₁ ⟨x.val / 2, by omega⟩).val, by omega⟩
      else ⟨2 * (β₁ ⟨x.val / 2, by omega⟩).val + 1, by omega⟩
    if y.val % 2 = 0 then ⟨2 * (α₂ ⟨y.val / 2, by omega⟩).val, by omega⟩
    else ⟨2 * (β₂ ⟨y.val / 2, by omega⟩).val + 1, by omega⟩) = x := by
  apply Fin.ext; by_cases hx : x.val % 2 = 0
  · have hev : (2 * (α₁ ⟨x.val / 2, by omega⟩).val) % 2 = 0 := by omega
    dsimp only; simp only [hx, ↓reduceIte, hev]
    have hidx : (⟨(2 * (α₁ ⟨x.val / 2, by omega⟩).val) / 2, by omega⟩ : Fin k) =
        α₁ ⟨x.val / 2, by omega⟩ := by ext; dsimp only; omega
    rw [hidx, hα]; dsimp only; omega
  · have hodd : ¬ (2 * (β₁ ⟨x.val / 2, by omega⟩).val + 1) % 2 = 0 := by omega
    dsimp only; simp only [hx, ↓reduceIte, hodd]
    have hidx : (⟨(2 * (β₁ ⟨x.val / 2, by omega⟩).val + 1) / 2, by omega⟩ : Fin k) =
        β₁ ⟨x.val / 2, by omega⟩ := by ext; dsimp only; omega
    rw [hidx, hβ]; dsimp only; omega

/-- Parity-alternating parametrization $B_k(\alpha, \beta) \in \mathfrak{B}_{2k}$ placing
$2\alpha_m$ at even $0$-based positions $2m$ and $2\beta_m + 1$ at odd positions $2m + 1$. -/
def paramB (k : ℕ) (α β : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k)) where
  toFun i := if i.val % 2 = 0 then ⟨2 * (α ⟨i.val / 2, by omega⟩).val, by omega⟩
    else ⟨2 * (β ⟨i.val / 2, by omega⟩).val + 1, by omega⟩
  invFun j := if j.val % 2 = 0 then ⟨2 * (α.symm ⟨j.val / 2, by omega⟩).val, by omega⟩
    else ⟨2 * (β.symm ⟨j.val / 2, by omega⟩).val + 1, by omega⟩
  left_inv := paramB_inv_aux α α.symm β β.symm α.symm_apply_apply β.symm_apply_apply
  right_inv := paramB_inv_aux α.symm α β.symm β α.apply_symm_apply β.apply_symm_apply

theorem paramB_def (k : ℕ) (α β : Equiv.Perm (Fin k)) :
    (paramB k α β : Fin (2 * k) → Fin (2 * k)) = fun i ↦
      if i.val % 2 = 0 then ⟨2 * (α ⟨i.val / 2, by omega⟩).val, by omega⟩
      else ⟨2 * (β ⟨i.val / 2, by omega⟩).val + 1, by omega⟩ := by rfl

@[simp, grind =]
theorem paramB_apply_even {k : ℕ} (α β : Equiv.Perm (Fin k)) {i : Fin (2 * k)}
    (hi : i.val % 2 = 0) : paramB k α β i = ⟨2 * (α ⟨i.val / 2, by omega⟩).val, by omega⟩ := by
  change (if i.val % 2 = 0 then _ else _) = _; simp [hi]

@[simp, grind =]
theorem paramB_apply_odd {k : ℕ} (α β : Equiv.Perm (Fin k)) {i : Fin (2 * k)}
    (hi : i.val % 2 = 1) :
    paramB k α β i = ⟨2 * (β ⟨i.val / 2, by omega⟩).val + 1, by omega⟩ := by
  change (if i.val % 2 = 0 then _ else _) = _; simp [hi]

@[simp]
theorem paramB_symm (k : ℕ) (α β : Equiv.Perm (Fin k)) :
    (paramB k α β).symm = paramB k α.symm β.symm := by rfl

theorem paramB_mem_setBn {k : ℕ} (α β : Equiv.Perm (Fin k)) : paramB k α β ∈ setBn (2 * k) := by
  refine mem_setBn.mpr fun i ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
  · rw [paramB_apply_even α β hi]; dsimp only; omega
  · rw [paramB_apply_odd α β hi]; dsimp only; omega

@[simp]
theorem paramB_one (k : ℕ) : paramB k 1 1 = 1 := by
  ext i; rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
  · rw [paramB_apply_even 1 1 hi]; dsimp only [Equiv.Perm.coe_one, id_eq]; omega
  · rw [paramB_apply_odd 1 1 hi]; dsimp only [Equiv.Perm.coe_one, id_eq]; omega

private def paramBProj {k : ℕ} (r : Fin 2) (u : {u // u ∈ setBn (2 * k)}) :
    Equiv.Perm (Fin k) where
  toFun i := ⟨(u.1 ⟨2 * i.val + r.val, by omega⟩).val / 2, by omega⟩
  invFun j := ⟨(u.1.symm ⟨2 * j.val + r.val, by omega⟩).val / 2, by omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hpar := mem_setBn.mp u.2 ⟨2 * i.val + r.val, by omega⟩
    have hr := r.isLt
    have hmk : (⟨2 * ((u.1 ⟨2 * i.val + r.val, by omega⟩).val / 2) + r.val, by omega⟩ :
        Fin (2 * k)) = u.1 ⟨2 * i.val + r.val, by omega⟩ := by ext; dsimp only at hpar ⊢; omega
    rw [hmk, u.1.symm_apply_apply]; dsimp only; omega
  right_inv j := by
    apply Fin.ext; dsimp only
    have hpar := mem_setBn.mp u.2 (u.1.symm ⟨2 * j.val + r.val, by omega⟩)
    rw [u.1.apply_symm_apply] at hpar; have hr := r.isLt
    have hmk : (⟨2 * ((u.1.symm ⟨2 * j.val + r.val, by omega⟩).val / 2) + r.val, by omega⟩ :
        Fin (2 * k)) = u.1.symm ⟨2 * j.val + r.val, by omega⟩ := by
      ext; dsimp only at hpar ⊢; omega
    rw [hmk, u.1.apply_symm_apply]; dsimp only; omega

/-- Equivalence $\mathfrak{S}_k \times \mathfrak{S}_k \simeq \mathfrak{B}_{2k}$ via $B_k$. -/
def paramBEquiv (k : ℕ) : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) ≃ {u // u ∈ setBn (2 * k)} where
  toFun p := ⟨paramB k p.1 p.2, paramB_mem_setBn p.1 p.2⟩
  invFun u := (paramBProj 0 u, paramBProj 1 u)
  left_inv := fun ⟨α, β⟩ ↦ by
    refine Prod.ext (Equiv.ext fun i ↦ Fin.ext ?_) (Equiv.ext fun i ↦ Fin.ext ?_)
    · change (paramB k α β ⟨2 * i.val + 0, _⟩).val / 2 = (α i).val
      rw [paramB_apply_even α β (by dsimp only; omega)]; dsimp only
      have hidx : (⟨(2 * i.val + 0) / 2, by omega⟩ : Fin k) = i := by ext; dsimp only; omega
      rw [hidx]; omega
    · change (paramB k α β ⟨2 * i.val + 1, _⟩).val / 2 = (β i).val
      rw [paramB_apply_odd α β (by dsimp only; omega)]; dsimp only
      have hidx : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin k) = i := by ext; dsimp only; omega
      rw [hidx]; omega
  right_inv u := by
    refine Subtype.ext (Equiv.ext fun i ↦ Fin.ext ?_)
    have hpar := mem_setBn.mp u.2 i
    rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
    · rw [paramB_apply_even _ _ hi]
      change 2 * ((u.1 ⟨2 * (i.val / 2) + 0, _⟩).val / 2) = (u.1 i).val
      have hidx : (⟨2 * (i.val / 2) + 0, by omega⟩ : Fin (2 * k)) = i := by ext; dsimp only; omega
      rw [hidx]; omega
    · rw [paramB_apply_odd _ _ hi]
      change 2 * ((u.1 ⟨2 * (i.val / 2) + 1, _⟩).val / 2) + 1 = (u.1 i).val
      have hidx : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * k)) = i := by ext; dsimp only; omega
      rw [hidx]; omega

@[simp]
theorem paramBEquiv_apply_coe (k : ℕ) (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
    (paramBEquiv k p).1 = paramB k p.1 p.2 := by rfl

theorem paramB_inj {k : ℕ} {α₁ β₁ α₂ β₂ : Equiv.Perm (Fin k)}
    (h : paramB k α₁ β₁ = paramB k α₂ β₂) : α₁ = α₂ ∧ β₁ = β₂ :=
  Prod.mk.inj ((paramBEquiv k).injective (Subtype.ext h))

@[simp]
theorem paramB_eq_paramB_iff {k : ℕ} {α₁ β₁ α₂ β₂ : Equiv.Perm (Fin k)} :
    paramB k α₁ β₁ = paramB k α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ :=
  ⟨paramB_inj, fun ⟨hα, hβ⟩ ↦ hα ▸ hβ ▸ rfl⟩

private theorem paramBcirc_inv_aux {k : ℕ}
    (α₁ α₂ : Equiv.Perm (Fin (k + 1))) (β₁ β₂ : Equiv.Perm (Fin k))
    (hα : ∀ i, α₂ (α₁ i) = i) (hβ : ∀ i, β₂ (β₁ i) = i) (x : Fin (2 * k + 1)) :
    (let y : Fin (2 * k + 1) :=
      if h : x.val % 2 = 0 then ⟨2 * (α₁ ⟨x.val / 2, by omega⟩).val, by omega⟩
      else ⟨2 * (β₁ ⟨x.val / 2, by omega⟩).val + 1, by omega⟩
    if h : y.val % 2 = 0 then ⟨2 * (α₂ ⟨y.val / 2, by omega⟩).val, by omega⟩
    else ⟨2 * (β₂ ⟨y.val / 2, by omega⟩).val + 1, by omega⟩) = x := by
  apply Fin.ext; by_cases hx : x.val % 2 = 0
  · have hev : (2 * (α₁ ⟨x.val / 2, by omega⟩).val) % 2 = 0 := by omega
    dsimp only; simp only [hx, ↓reduceDIte, hev]
    have hidx : (⟨(2 * (α₁ ⟨x.val / 2, by omega⟩).val) / 2, by omega⟩ : Fin (k + 1)) =
        α₁ ⟨x.val / 2, by omega⟩ := by ext; dsimp only; omega
    rw [hidx, hα]; dsimp only; omega
  · have hodd : ¬ (2 * (β₁ ⟨x.val / 2, by omega⟩).val + 1) % 2 = 0 := by omega
    dsimp only; simp only [hx, ↓reduceDIte, hodd]
    have hidx : (⟨(2 * (β₁ ⟨x.val / 2, by omega⟩).val + 1) / 2, by omega⟩ : Fin k) =
        β₁ ⟨x.val / 2, by omega⟩ := by ext; dsimp only; omega
    rw [hidx, hβ]; dsimp only; omega

/-- Odd-size parity-alternating parametrization $B_{k+1}^\circ(\alpha, \beta) \in
\mathfrak{B}_{2k+1}$ for $\alpha \in \mathfrak{S}_{k+1}$ and $\beta \in \mathfrak{S}_k$. -/
def paramBcirc (k : ℕ) (α : Equiv.Perm (Fin (k + 1))) (β : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (2 * k + 1)) where
  toFun i := if h : i.val % 2 = 0 then ⟨2 * (α ⟨i.val / 2, by omega⟩).val, by omega⟩
    else ⟨2 * (β ⟨i.val / 2, by omega⟩).val + 1, by omega⟩
  invFun j := if h : j.val % 2 = 0 then ⟨2 * (α.symm ⟨j.val / 2, by omega⟩).val, by omega⟩
    else ⟨2 * (β.symm ⟨j.val / 2, by omega⟩).val + 1, by omega⟩
  left_inv := paramBcirc_inv_aux α α.symm β β.symm α.symm_apply_apply β.symm_apply_apply
  right_inv := paramBcirc_inv_aux α.symm α β.symm β α.apply_symm_apply β.apply_symm_apply

theorem paramBcirc_def (k : ℕ) (α : Equiv.Perm (Fin (k + 1))) (β : Equiv.Perm (Fin k)) :
    (paramBcirc k α β : Fin (2 * k + 1) → Fin (2 * k + 1)) = fun i ↦
      if h : i.val % 2 = 0 then ⟨2 * (α ⟨i.val / 2, by omega⟩).val, by omega⟩
      else ⟨2 * (β ⟨i.val / 2, by omega⟩).val + 1, by omega⟩ := by rfl

@[simp, grind =]
theorem paramBcirc_apply_even {k : ℕ} (α : Equiv.Perm (Fin (k + 1))) (β : Equiv.Perm (Fin k))
    {i : Fin (2 * k + 1)} (hi : i.val % 2 = 0) :
    paramBcirc k α β i = ⟨2 * (α ⟨i.val / 2, by omega⟩).val, by omega⟩ := by
  change (if h : i.val % 2 = 0 then _ else _) = _; simp [hi]

@[simp, grind =]
theorem paramBcirc_apply_odd {k : ℕ} (α : Equiv.Perm (Fin (k + 1))) (β : Equiv.Perm (Fin k))
    {i : Fin (2 * k + 1)} (hi : i.val % 2 = 1) :
    paramBcirc k α β i = ⟨2 * (β ⟨i.val / 2, by omega⟩).val + 1, by omega⟩ := by
  have hne : ¬ i.val % 2 = 0 := by omega
  change (if h : i.val % 2 = 0 then _ else _) = _; simp [hne]

@[simp]
theorem paramBcirc_symm (k : ℕ) (α : Equiv.Perm (Fin (k + 1))) (β : Equiv.Perm (Fin k)) :
    (paramBcirc k α β).symm = paramBcirc k α.symm β.symm := by rfl

theorem paramBcirc_mem_setBn {k : ℕ} (α : Equiv.Perm (Fin (k + 1))) (β : Equiv.Perm (Fin k)) :
    paramBcirc k α β ∈ setBn (2 * k + 1) := by
  refine mem_setBn.mpr fun i ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
  · rw [paramBcirc_apply_even α β hi]; dsimp only; omega
  · rw [paramBcirc_apply_odd α β hi]; dsimp only; omega

theorem paramBcirc_inj {k : ℕ} {α₁ α₂ : Equiv.Perm (Fin (k + 1))} {β₁ β₂ : Equiv.Perm (Fin k)}
    (h : paramBcirc k α₁ β₁ = paramBcirc k α₂ β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨Equiv.ext fun i ↦ Fin.ext ?_, Equiv.ext fun i ↦ Fin.ext ?_⟩
  · have hi := congrArg (fun u : Equiv.Perm (Fin (2 * k + 1)) ↦ (u ⟨2 * i.val, by omega⟩).val) h
    change (paramBcirc k α₁ β₁ ⟨2 * i.val, _⟩).val = (paramBcirc k α₂ β₂ ⟨2 * i.val, _⟩).val at hi
    rw [paramBcirc_apply_even α₁ β₁ (by dsimp only; omega),
      paramBcirc_apply_even α₂ β₂ (by dsimp only; omega)] at hi; dsimp only at hi
    have hidx : (⟨(2 * i.val) / 2, by omega⟩ : Fin (k + 1)) = i := by ext; dsimp only; omega
    rw [hidx] at hi; omega
  · have hi := congrArg
      (fun u : Equiv.Perm (Fin (2 * k + 1)) ↦ (u ⟨2 * i.val + 1, by omega⟩).val) h
    change (paramBcirc k α₁ β₁ ⟨2 * i.val + 1, _⟩).val =
      (paramBcirc k α₂ β₂ ⟨2 * i.val + 1, _⟩).val at hi
    rw [paramBcirc_apply_odd α₁ β₁ (by dsimp only; omega),
      paramBcirc_apply_odd α₂ β₂ (by dsimp only; omega)] at hi; dsimp only at hi
    have hidx : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin k) = i := by ext; dsimp only; omega
    rw [hidx] at hi; omega

@[simp]
theorem paramBcirc_eq_paramBcirc_iff {k : ℕ} {α₁ α₂ : Equiv.Perm (Fin (k + 1))}
    {β₁ β₂ : Equiv.Perm (Fin k)} :
    paramBcirc k α₁ β₁ = paramBcirc k α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ :=
  ⟨paramBcirc_inj, fun ⟨hα, hβ⟩ ↦ hα ▸ hβ ▸ rfl⟩

/-! ### Section 2: Insertions `insMax`, `insMin`, and `RU` Identities -/

/-- Maximum insertion map $I_h^+ = \mathrm{ins}_h : \mathfrak{S}_k \to \mathfrak{S}_{k+1}$
inserting `Fin.last k` at position `h`. -/
def insMax {k : ℕ} (h : Fin (k + 1)) (w : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  ins h w

theorem insMax_def {k : ℕ} (h : Fin (k + 1)) (w : Equiv.Perm (Fin k)) :
    insMax h w = ins h w := by rfl

@[simp, grind =]
theorem insMax_apply_same {k : ℕ} (h : Fin (k + 1)) (w : Equiv.Perm (Fin k)) :
    insMax h w h = Fin.last k := ins_apply_same h w

@[simp, grind =]
theorem insMax_apply_succAbove {k : ℕ} (h : Fin (k + 1)) (w : Equiv.Perm (Fin k)) (i : Fin k) :
    insMax h w (h.succAbove i) = (w i).castSucc := ins_apply_succAbove h w i

@[simp, grind =]
theorem insMax_symm_last {k : ℕ} (h : Fin (k + 1)) (w : Equiv.Perm (Fin k)) :
    (insMax h w).symm (Fin.last k) = h := ins_symm_last h w

@[simp, grind =]
theorem insMax_symm_castSucc {k : ℕ} (h : Fin (k + 1)) (w : Equiv.Perm (Fin k)) (m : Fin k) :
    (insMax h w).symm m.castSucc = h.succAbove (w.symm m) := ins_symm_castSucc h w m

theorem insMax_apply_of_lt {k : ℕ} (h : Fin (k + 1)) (w : Equiv.Perm (Fin k)) {j : Fin (k + 1)}
    (hj : j < h) : insMax h w j = (w ⟨j.val, by omega⟩).castSucc := ins_apply_of_lt h w hj

theorem insMax_apply_of_gt {k : ℕ} (h : Fin (k + 1)) (w : Equiv.Perm (Fin k)) {j : Fin (k + 1)}
    (hj : h < j) : insMax h w j = (w ⟨j.val - 1, by omega⟩).castSucc := ins_apply_of_gt h w hj

@[simp]
theorem insMax_eq_insMax_iff {k : ℕ} {h₁ h₂ : Fin (k + 1)} {w₁ w₂ : Equiv.Perm (Fin k)} :
    insMax h₁ w₁ = insMax h₂ w₂ ↔ h₁ = h₂ ∧ w₁ = w₂ := ins_eq_ins_iff

/-- Minimum insertion map $I_d^- : \mathfrak{S}_k \to \mathfrak{S}_{k+1}$ inserting `0` at
position `d` and shifting each entry of `w` via `Fin.succ`. -/
def insMin {k : ℕ} (d : Fin (k + 1)) (w : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := d.insertNth 0 fun i ↦ (w i).succ
  invFun := (0 : Fin (k + 1)).insertNth d fun j ↦ d.succAbove (w.symm j)
  left_inv x := d.succAboveCases (by simp) (fun i ↦ by
    rw [Fin.insertNth_apply_succAbove, ← Fin.succAbove_zero, Fin.insertNth_apply_succAbove,
      w.symm_apply_apply]) x
  right_inv y := (0 : Fin (k + 1)).succAboveCases (by simp) (fun j ↦ by simp) y

theorem insMin_def {k : ℕ} (d : Fin (k + 1)) (w : Equiv.Perm (Fin k)) :
    (insMin d w : Fin (k + 1) → Fin (k + 1)) = d.insertNth 0 fun i ↦ (w i).succ := by rfl

@[simp, grind =]
theorem insMin_apply_same {k : ℕ} (d : Fin (k + 1)) (w : Equiv.Perm (Fin k)) :
    insMin d w d = 0 := by simp [insMin]

@[simp, grind =]
theorem insMin_apply_succAbove {k : ℕ} (d : Fin (k + 1)) (w : Equiv.Perm (Fin k)) (i : Fin k) :
    insMin d w (d.succAbove i) = (w i).succ := by simp [insMin]

@[simp, grind =]
theorem insMin_symm_zero {k : ℕ} (d : Fin (k + 1)) (w : Equiv.Perm (Fin k)) :
    (insMin d w).symm 0 = d := by simp [insMin]

@[simp, grind =]
theorem insMin_symm_succ {k : ℕ} (d : Fin (k + 1)) (w : Equiv.Perm (Fin k)) (j : Fin k) :
    (insMin d w).symm j.succ = d.succAbove (w.symm j) := (insMin d w).injective (by simp)

theorem insMin_apply_of_lt {k : ℕ} (d : Fin (k + 1)) (w : Equiv.Perm (Fin k)) {j : Fin (k + 1)}
    (hj : j < d) : insMin d w j = (w ⟨j.val, by omega⟩).succ := by
  have hjeq : d.succAbove ⟨j.val, by omega⟩ = j := by
    ext; rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (Fin.lt_def.mp hj))]; rfl
  rw [← insMin_apply_succAbove d w ⟨j.val, by omega⟩, hjeq]

theorem insMin_apply_of_gt {k : ℕ} (d : Fin (k + 1)) (w : Equiv.Perm (Fin k)) {j : Fin (k + 1)}
    (hj : d < j) : insMin d w j = (w ⟨j.val - 1, by omega⟩).succ := by
  have hjeq : d.succAbove ⟨j.val - 1, by omega⟩ = j := by
    ext; rw [Fin.succAbove_of_le_castSucc _ _
      (Fin.le_def.mpr (by change d.val ≤ j.val - 1; omega))]
    change (j.val - 1) + 1 = j.val; omega
  rw [← insMin_apply_succAbove d w ⟨j.val - 1, by omega⟩, hjeq]

@[simp]
theorem insMin_eq_insMin_iff {k : ℕ} {d₁ d₂ : Fin (k + 1)} {w₁ w₂ : Equiv.Perm (Fin k)} :
    insMin d₁ w₁ = insMin d₂ w₂ ↔ d₁ = d₂ ∧ w₁ = w₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hw⟩ ↦ hd ▸ hw ▸ rfl⟩
  have hd : d₁ = d₂ := by simpa using congrArg (fun u : Equiv.Perm (Fin (k + 1)) ↦ u.symm 0) h
  subst hd; refine ⟨rfl, Equiv.ext fun i ↦ Fin.succ_injective k ?_⟩
  simpa using congrArg (fun u : Equiv.Perm (Fin (k + 1)) ↦ u (d₁.succAbove i)) h

/-- $A_k(\sigma, \tau)^{RU} = A_k(\tau^{RU}, \sigma^{RU})$. -/
@[simp]
theorem mapRU_paramA (k : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    mapRU (paramA k σ τ) = paramA k (mapRU τ) (mapRU σ) := by
  refine Equiv.ext fun i ↦ Fin.ext ?_
  rw [mapRU_apply]; by_cases hi : i.val < k
  · have hrev : k ≤ (Fin.rev i).val := by rw [Fin.val_rev]; omega
    have hidx : (⟨(Fin.rev i).val - k, by omega⟩ : Fin k) = Fin.rev ⟨i.val, hi⟩ := by
      ext; dsimp only; rw [Fin.val_rev, Fin.val_rev]; dsimp only; omega
    rw [paramA_apply_lt _ _ hi, paramA_apply_ge σ τ hrev, Fin.val_rev]; dsimp only
    rw [hidx, mapRU_apply, Fin.val_rev]; omega
  · have hge : k ≤ i.val := not_lt.mp hi
    have hrev : (Fin.rev i).val < k := by rw [Fin.val_rev]; omega
    have hidx : (⟨(Fin.rev i).val, hrev⟩ : Fin k) = Fin.rev ⟨i.val - k, by omega⟩ := by
      ext; dsimp only; rw [Fin.val_rev, Fin.val_rev]; dsimp only; omega
    rw [paramA_apply_ge _ _ hge, paramA_apply_lt σ τ hrev, Fin.val_rev]; dsimp only
    rw [hidx, mapRU_apply, Fin.val_rev]; omega

/-- $B_k(\alpha, \beta)^{RU} = B_k(\beta^{RU}, \alpha^{RU})$. -/
@[simp]
theorem mapRU_paramB (k : ℕ) (α β : Equiv.Perm (Fin k)) :
    mapRU (paramB k α β) = paramB k (mapRU β) (mapRU α) := by
  refine Equiv.ext fun i ↦ Fin.ext ?_
  rw [mapRU_apply]
  have hidx : (⟨(Fin.rev i).val / 2, by rw [Fin.val_rev]; omega⟩ : Fin k) =
      Fin.rev ⟨i.val / 2, by omega⟩ := by
    ext; dsimp only; rw [Fin.val_rev, Fin.val_rev]; dsimp only; omega
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
  · have hrev : (Fin.rev i).val % 2 = 1 := by rw [Fin.val_rev]; omega
    rw [paramB_apply_even _ _ hi, paramB_apply_odd α β hrev, Fin.val_rev]; dsimp only
    rw [hidx, mapRU_apply, Fin.val_rev]; omega
  · have hrev : (Fin.rev i).val % 2 = 0 := by rw [Fin.val_rev]; omega
    rw [paramB_apply_odd _ _ hi, paramB_apply_even α β hrev, Fin.val_rev]; dsimp only
    rw [hidx, mapRU_apply, Fin.val_rev]; omega

/-- $(I_h^+(w))^{RU} = I_{h.\mathrm{rev}}^-(w^{RU})$. -/
@[simp]
theorem mapRU_insMax {k : ℕ} (h : Fin (k + 1)) (w : Equiv.Perm (Fin k)) :
    mapRU (insMax h w) = insMin h.rev (mapRU w) := by
  refine Equiv.ext fun x ↦ h.rev.succAboveCases ?_ (fun i ↦ ?_) x
  · rw [mapRU_apply, Fin.rev_rev, insMax_apply_same, Fin.rev_last, insMin_apply_same]
  · rw [mapRU_apply, Fin.rev_succAbove, Fin.rev_rev, insMax_apply_succAbove,
      insMin_apply_succAbove, Fin.rev_castSucc, mapRU_apply]

/-- $(I_d^-(w))^{RU} = I_{d.\mathrm{rev}}^+(w^{RU})$. -/
@[simp]
theorem mapRU_insMin {k : ℕ} (d : Fin (k + 1)) (w : Equiv.Perm (Fin k)) :
    mapRU (insMin d w) = insMax d.rev (mapRU w) := by
  refine (mapRU_involutive _).injective ?_
  rw [mapRU_mapRU, mapRU_insMax, Fin.rev_rev, mapRU_mapRU]

theorem exists_insMin_of_symm_zero {k : ℕ} {σ : Equiv.Perm (Fin (k + 1))} {d : Fin (k + 1)}
    (hd : σ.symm 0 = d) : ∃ σ' : Equiv.Perm (Fin k), insMin d σ' = σ := by
  refine ⟨mapRU (removeMax (mapRU σ)), ?_⟩
  have hsymm : (mapRU σ).symm (Fin.last k) = d.rev :=
    (mapRU σ).injective (by rw [(mapRU σ).apply_symm_apply, mapRU_apply, Fin.rev_rev, ← hd,
      σ.apply_symm_apply, Fin.rev_zero])
  calc insMin d (mapRU (removeMax (mapRU σ)))
      = mapRU (insMax d.rev (removeMax (mapRU σ))) := by rw [mapRU_insMax, Fin.rev_rev]
    _ = mapRU (mapRU σ) := by rw [insMax_def, ← hsymm, ins_removeMax]
    _ = σ := mapRU_mapRU σ

theorem exists_insMin {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    ∃ (d : Fin (k + 1)) (σ' : Equiv.Perm (Fin k)), insMin d σ' = σ :=
  ⟨σ.symm 0, exists_insMin_of_symm_zero rfl⟩

/-! ### Section 3: Coordinate Bijection `paramF`, `B circ` Lemmas, and `(E_k)`, `(D_k)` -/

/-- Coordinate bijection $F_k : \mathfrak{S}_k \times \mathfrak{S}_k \to
\mathfrak{S}_k \times \mathfrak{S}_k$ representing $f_{2k}$ in the $A_k$ and $B_k$ coordinates. -/
def paramF (k : ℕ) (σ τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) :=
  (paramBEquiv k).symm
    ⟨fMap (2 * k) (paramA k σ τ), fMap_mem_setBn (paramA_mem_setAn σ τ)⟩

theorem paramF_def (k : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    paramF k σ τ = (paramBEquiv k).symm
      ⟨fMap (2 * k) (paramA k σ τ), fMap_mem_setBn (paramA_mem_setAn σ τ)⟩ := by rfl

theorem paramB_paramF (k : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    paramB k (paramF k σ τ).1 (paramF k σ τ).2 = fMap (2 * k) (paramA k σ τ) := by
  change (paramBEquiv k (paramF k σ τ)).1 = fMap (2 * k) (paramA k σ τ)
  rw [paramF_def, (paramBEquiv k).apply_symm_apply]

theorem paramF_eq_iff (k : ℕ) (σ τ α β : Equiv.Perm (Fin k)) :
    paramF k σ τ = (α, β) ↔ fMap (2 * k) (paramA k σ τ) = paramB k α β := by
  refine ⟨fun h ↦ by rw [← paramB_paramF k σ τ, h], fun h ↦ ?_⟩
  rw [← paramB_paramF k σ τ] at h
  exact Prod.ext (paramB_inj h).1 (paramB_inj h).2

/-- $\mathrm{inss}_{2s}(B_k(w, v)) = B_{k+1}^\circ(I_s^+(w), v)$ in $0$-based indexing. -/
theorem inss_even_paramB {k : ℕ} (w v : Equiv.Perm (Fin k)) (s : Fin (k + 1)) :
    inss ⟨2 * s.val, by omega⟩ (paramB k w v) = paramBcirc k (insMax s w) v := by
  let q : Fin (2 * k + 1) := ⟨2 * s.val, by omega⟩
  have hqval : q.val = 2 * s.val := rfl
  have hqeven : Even (2 * k - q.val) := ⟨k - s.val, by rw [hqval]; omega⟩
  refine Equiv.ext fun j ↦ Fin.ext ?_
  rcases lt_trichotomy j q with hlt | rfl | hgt
  · have hltv : j.val < 2 * s.val := hqval ▸ Fin.lt_def.mp hlt
    rw [inss_apply_of_lt q _ hlt, Fin.val_castSucc]
    rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
    · have hjdiv : (⟨j.val / 2, by omega⟩ : Fin (k + 1)) < s :=
        Fin.lt_def.mpr (by change j.val / 2 < s.val; omega)
      rw [paramB_apply_even w v hj, paramBcirc_apply_even _ v hj]; dsimp only
      rw [insMax_apply_of_lt s w hjdiv]; rfl
    · rw [paramB_apply_odd w v hj, paramBcirc_apply_odd _ v hj]
  · rw [inss_apply_same, Fin.val_last, paramBcirc_apply_even _ v (by rw [hqval]; omega)]
    dsimp only; have hidx : (⟨q.val / 2, by omega⟩ : Fin (k + 1)) = s := by ext; dsimp only; omega
    rw [hidx, insMax_apply_same]; dsimp only [Fin.val_last]
  · have hgtv : 2 * s.val < j.val := hqval ▸ Fin.lt_def.mp hgt
    rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
    · rw [inss_apply_of_gt_even q _ hgt (by rw [hqval]; omega), Fin.val_castSucc]
      have hjgt : s < (⟨j.val / 2, by omega⟩ : Fin (k + 1)) :=
        Fin.lt_def.mpr (by change s.val < j.val / 2; omega)
      rw [paramB_apply_even w v (by dsimp only; omega), paramBcirc_apply_even _ v hj]; dsimp only
      rw [insMax_apply_of_gt s w hjgt]
      have hidx : (⟨(j.val - 2) / 2, by omega⟩ : Fin k) = ⟨j.val / 2 - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx]; rfl
    · rw [inss_apply_of_gt_odd q _ hqeven hgt (by rw [hqval]; omega), Fin.val_castSucc,
        paramB_apply_odd w v hj, paramBcirc_apply_odd _ v hj]

/-- $\mathrm{inss}_{2h+1}(B_{k+1}^\circ(w, v)) = B_{k+1}(w, I_h^+(v))$ in $0$-based indexing. -/
theorem inss_odd_paramBcirc {k : ℕ} (w : Equiv.Perm (Fin (k + 1))) (v : Equiv.Perm (Fin k))
    (h : Fin (k + 1)) :
    inss ⟨2 * h.val + 1, by omega⟩ (paramBcirc k w v) = paramB (k + 1) w (insMax h v) := by
  let q : Fin (2 * k + 2) := ⟨2 * h.val + 1, by omega⟩
  have hqval : q.val = 2 * h.val + 1 := rfl
  have hqeven : Even (2 * k + 1 - q.val) := ⟨k - h.val, by rw [hqval]; omega⟩
  refine Equiv.ext fun j ↦ Fin.ext ?_
  rcases lt_trichotomy j q with hlt | rfl | hgt
  · have hltv : j.val < 2 * h.val + 1 := hqval ▸ Fin.lt_def.mp hlt
    rw [inss_apply_of_lt q _ hlt, Fin.val_castSucc]
    rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
    · rw [paramBcirc_apply_even w v hj, paramB_apply_even w _ hj]
    · have hjlt : (⟨j.val / 2, by omega⟩ : Fin (k + 1)) < h :=
        Fin.lt_def.mpr (by change j.val / 2 < h.val; omega)
      rw [paramBcirc_apply_odd w v hj, paramB_apply_odd w _ hj]; dsimp only
      rw [insMax_apply_of_lt h v hjlt]; rfl
  · rw [inss_apply_same, Fin.val_last, paramB_apply_odd w _ (by rw [hqval]; omega)]; dsimp only
    have hidx : (⟨q.val / 2, by omega⟩ : Fin (k + 1)) = h := by ext; dsimp only; omega
    rw [hidx, insMax_apply_same]; dsimp only [Fin.val_last]
  · have hgtv : 2 * h.val + 1 < j.val := hqval ▸ Fin.lt_def.mp hgt
    rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
    · rw [inss_apply_of_gt_odd q _ hqeven hgt (by rw [hqval]; omega), Fin.val_castSucc,
        paramBcirc_apply_even w v hj, paramB_apply_even w _ hj]
    · rw [inss_apply_of_gt_even q _ hgt (by rw [hqval]; omega), Fin.val_castSucc]
      have hjgt : h < (⟨j.val / 2, by omega⟩ : Fin (k + 1)) :=
        Fin.lt_def.mpr (by change h.val < j.val / 2; omega)
      rw [paramBcirc_apply_odd w v (by dsimp only; omega), paramB_apply_odd w _ hj]; dsimp only
      rw [insMax_apply_of_gt h v hjgt]
      have hidx : (⟨(j.val - 2) / 2, by omega⟩ : Fin k) = ⟨j.val / 2 - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx]; rfl

/-- $(B_{k+1}^\circ(w, v))^{RU} = B_{k+1}^\circ(w^{RU}, v^{RU})$. -/
@[simp]
theorem mapRU_paramBcirc (k : ℕ) (w : Equiv.Perm (Fin (k + 1))) (v : Equiv.Perm (Fin k)) :
    mapRU (paramBcirc k w v) = paramBcirc k (mapRU w) (mapRU v) := by
  refine Equiv.ext fun i ↦ Fin.ext ?_
  rw [mapRU_apply]; rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
  · have hrev : (Fin.rev i).val % 2 = 0 := by rw [Fin.val_rev]; omega
    have hidx : (⟨(Fin.rev i).val / 2, by omega⟩ : Fin (k + 1)) =
        Fin.rev ⟨i.val / 2, by omega⟩ := by
      ext; dsimp only; rw [Fin.val_rev, Fin.val_rev]; dsimp only; omega
    rw [paramBcirc_apply_even _ _ hi, paramBcirc_apply_even w v hrev, Fin.val_rev]; dsimp only
    rw [hidx, mapRU_apply, Fin.val_rev]; omega
  · have hrev : (Fin.rev i).val % 2 = 1 := by rw [Fin.val_rev]; omega
    have hidx : (⟨(Fin.rev i).val / 2, by omega⟩ : Fin k) = Fin.rev ⟨i.val / 2, by omega⟩ := by
      ext; dsimp only; rw [Fin.val_rev, Fin.val_rev]; dsimp only; omega
    rw [paramBcirc_apply_odd _ _ hi, paramBcirc_apply_odd w v hrev, Fin.val_rev]; dsimp only
    rw [hidx, mapRU_apply, Fin.val_rev]; omega

@[simp]
theorem paramF_zero (σ τ : Equiv.Perm (Fin 0)) : paramF 0 σ τ = (σ, τ) :=
  Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

@[simp]
theorem paramF_one (σ τ : Equiv.Perm (Fin 1)) : paramF 1 σ τ = (σ, τ) :=
  Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

private theorem perm_fin_two_cases : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide

@[simp]
theorem paramF_two (σ τ : Equiv.Perm (Fin 2)) : paramF 2 σ τ = (σ, τ) := by
  rw [paramF_eq_iff]
  rcases perm_fin_two_cases σ with rfl | rfl <;> rcases perm_fin_two_cases τ with rfl | rfl
  · rw [paramA_one, paramB_one, fMap_four_values.1]
  · rw [show paramA 2 1 (Equiv.swap 0 1) = Equiv.swap 2 3 by decide,
      show paramB 2 1 (Equiv.swap 0 1) = Equiv.swap 1 3 by decide, fMap_four_values.2.1]
  · rw [show paramA 2 (Equiv.swap 0 1) 1 = Equiv.swap 0 1 by decide,
      show paramB 2 (Equiv.swap 0 1) 1 = Equiv.swap 0 2 by decide, fMap_four_values.2.2.1]
  · rw [show paramA 2 (Equiv.swap 0 1) (Equiv.swap 0 1) = Equiv.swap 0 1 * Equiv.swap 2 3 by
        decide,
      show paramB 2 (Equiv.swap 0 1) (Equiv.swap 0 1) = Equiv.swap 0 2 * Equiv.swap 1 3 by
        decide, fMap_four_values.2.2.2]

private theorem ins_upper_paramA {k : ℕ} (α : Equiv.Perm (Fin (k + 1))) (β : Equiv.Perm (Fin k))
    (h : Fin (k + 1)) (u : Equiv.Perm (Fin (2 * k + 1)))
    (hu_lt : ∀ (j : Fin (2 * k + 1)) (hj : j.val < k + 1), (u j).val = (α ⟨j.val, hj⟩).val)
    (hu_ge : ∀ (j : Fin (2 * k + 1)) (_ : k + 1 ≤ j.val),
      (u j).val = k + 1 + (β ⟨j.val - (k + 1), by omega⟩).val) :
    ins ⟨k + 1 + h.val, by omega⟩ u = paramA (k + 1) α (insMax h β) := by
  let q₀ : Fin (2 * k + 2) := ⟨k + 1 + h.val, by omega⟩
  change ins q₀ u = paramA (k + 1) α (insMax h β); refine Equiv.ext fun j ↦ Fin.ext ?_
  by_cases hj : j.val < k + 1
  · rw [ins_apply_of_lt q₀ u (Fin.lt_def.mpr (by dsimp only [q₀]; omega)), Fin.val_castSucc,
      hu_lt ⟨j.val, by omega⟩ hj, paramA_apply_lt _ _ hj]
  · have hjge : k + 1 ≤ j.val := not_lt.mp hj
    rw [paramA_apply_ge _ _ hjge]; dsimp only
    rcases lt_trichotomy j q₀ with hjq | rfl | hqj
    · have hjqv : j.val < k + 1 + h.val := Fin.lt_def.mp hjq
      rw [ins_apply_of_lt q₀ u hjq, Fin.val_castSucc, hu_ge ⟨j.val, by omega⟩ hjge,
        insMax_apply_of_lt h β (Fin.lt_def.mpr (by change j.val - (k + 1) < h.val; omega))]
      rfl
    · rw [ins_apply_same, Fin.val_last]
      have hidx : (⟨q₀.val - (k + 1), by omega⟩ : Fin (k + 1)) = h := by
        ext; dsimp only [q₀]; omega
      rw [hidx, insMax_apply_same]; dsimp only [Fin.val_last]; omega
    · have hqjv : k + 1 + h.val < j.val := Fin.lt_def.mp hqj
      rw [ins_apply_of_gt q₀ u hqj, Fin.val_castSucc,
        hu_ge ⟨j.val - 1, by omega⟩ (by dsimp only; omega),
        insMax_apply_of_gt h β (Fin.lt_def.mpr (by change h.val < j.val - (k + 1); omega))]
      dsimp only [Fin.val_castSucc]
      have hidx : (⟨j.val - 1 - (k + 1), by omega⟩ : Fin k) =
          ⟨j.val - (k + 1) - 1, by omega⟩ := by ext; dsimp only; omega
      rw [hidx]

private theorem paramA_insMin_insMax {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (d h : Fin (k + 1)) :
    ins ⟨k + 1 + h.val, by omega⟩
        (mapRU (ins ⟨k + d.rev.val, by omega⟩ (paramA k (mapRU τ) (mapRU σ)))) =
      paramA (k + 1) (insMin d σ) (insMax h τ) := by
  let p₀ : Fin (2 * k + 1) := ⟨k + d.rev.val, by omega⟩
  let d' : Fin (2 * k + 1) := ⟨d.val, by omega⟩
  have hrev_p : p₀.rev = d' := by
    apply Fin.ext; have hp : p₀.val = k + d.rev.val := rfl
    have hd : d.rev.val = k + 1 - (d.val + 1) := Fin.val_rev d
    rw [Fin.val_rev, hp, hd]; dsimp only [d']; omega
  have heq : mapRU (ins p₀ (paramA k (mapRU τ) (mapRU σ))) = insMin d' (paramA k σ τ) := by
    rw [← insMax_def p₀, mapRU_insMax, hrev_p, mapRU_paramA, mapRU_mapRU, mapRU_mapRU]
  change ins ⟨k + 1 + h.val, _⟩ (mapRU (ins p₀ (paramA k (mapRU τ) (mapRU σ)))) = _; rw [heq]
  refine ins_upper_paramA (insMin d σ) τ h _ (fun j hj ↦ ?_) (fun j hjge ↦ ?_)
  · rcases lt_trichotomy (⟨j.val, hj⟩ : Fin (k + 1)) d with hjd | hjd | hdj
    · have hjlt : j.val < k := by have : j.val < d.val := Fin.lt_def.mp hjd; omega
      rw [insMin_apply_of_lt d' _ (Fin.lt_def.mpr (Fin.lt_def.mp hjd)), Fin.val_succ,
        paramA_apply_lt _ _ hjlt, insMin_apply_of_lt d σ hjd, Fin.val_succ]
    · have hj_eq : j = d' := Fin.ext (show j.val = d.val from congrArg Fin.val hjd)
      rw [hjd, insMin_apply_same, hj_eq, insMin_apply_same]; rfl
    · have hjlt : (⟨j.val - 1, by omega⟩ : Fin (2 * k)).val < k := by dsimp only; omega
      rw [insMin_apply_of_gt d' _ (Fin.lt_def.mpr (Fin.lt_def.mp hdj)), Fin.val_succ,
        paramA_apply_lt _ _ hjlt, insMin_apply_of_gt d σ hdj, Fin.val_succ]
  · rw [insMin_apply_of_gt d' _ (Fin.lt_def.mpr (by dsimp only [d']; omega)), Fin.val_succ,
      paramA_apply_ge _ _ (by dsimp only; omega)]; dsimp only
    have hidx : (⟨j.val - 1 - k, by omega⟩ : Fin k) = ⟨j.val - (k + 1), by omega⟩ := by
      ext; dsimp only; omega
    rw [hidx]; omega

private theorem paramF_insMin_step {k : ℕ}
    (ihD : ∀ σ τ : Equiv.Perm (Fin k),
      paramF k (mapRU τ) (mapRU σ) = (mapRU (paramF k σ τ).2, mapRU (paramF k σ τ).1))
    (σ τ : Equiv.Perm (Fin k)) (d h : Fin (k + 1)) :
    paramF (k + 1) (insMin d σ) (insMax h τ) =
      (insMin d (paramF k σ τ).2, insMax h (paramF k σ τ).1) := by
  rw [paramF_eq_iff]
  let α := (paramF k σ τ).1; let β := (paramF k σ τ).2
  let p₀ : Fin (2 * k + 1) := ⟨k + d.rev.val, by omega⟩
  let q₀ : Fin (2 * k + 2) := ⟨k + 1 + h.val, by omega⟩
  let A_RU : Equiv.Perm (Fin (2 * k)) := paramA k (mapRU τ) (mapRU σ)
  let Wtilde : Equiv.Perm (Fin (2 * k + 1)) := mapRU (ins p₀ A_RU)
  have hf_even : fMap (2 * k) A_RU = paramB k (mapRU β) (mapRU α) :=
    (paramF_eq_iff k _ _ _ _).mp (ihD σ τ)
  have hf_odd : fMap (2 * k + 1) (ins p₀ A_RU) = paramBcirc k (mapRU (insMin d β)) (mapRU α) := by
    rw [fMap_odd_ins (by dsimp only [p₀]; omega) (paramA_mem_setAn (mapRU τ) (mapRU σ)), hf_even]
    have hidx : (⟨2 * (p₀.val - k), by have := p₀.isLt; omega⟩ : Fin (2 * k + 1)) =
        ⟨2 * d.rev.val, by omega⟩ := by ext; dsimp only [p₀]; omega
    rw [hidx, inss_even_paramB, ← mapRU_insMin]
  have hWtilde_mem : Wtilde ∈ setTildeAn (2 * k + 1) :=
    mapRU_mem_setTildeAn (mem_setAn_odd_iff.mpr
      ⟨p₀, A_RU, by dsimp only [p₀]; omega, paramA_mem_setAn _ _, rfl⟩)
  have hf_tilde : fTildeMap (2 * k + 1) Wtilde = paramBcirc k (insMin d β) α := by
    rw [fTildeMap_def, show mapRU Wtilde = ins p₀ A_RU from mapRU_mapRU _, hf_odd,
      mapRU_paramBcirc, mapRU_mapRU, mapRU_mapRU]
  rw [← paramA_insMin_insMax σ τ d h]
  change fMap (2 * k + 2) (ins q₀ Wtilde) = paramB (k + 1) (insMin d β) (insMax h α)
  rw [fMap_even_ins (by dsimp only [q₀]; omega) hWtilde_mem, hf_tilde]
  have hidx : (⟨2 * (q₀.val - (k + 1)) + 1, by have := q₀.isLt; omega⟩ : Fin (2 * k + 2)) =
      ⟨2 * h.val + 1, by omega⟩ := by ext; dsimp only [q₀]; omega
  rw [hidx, inss_odd_paramBcirc]

private theorem paramF_mutual :
    ∀ k : ℕ,
      (∀ σ τ : Equiv.Perm (Fin k),
        paramF k (mapRU τ) (mapRU σ) = (mapRU (paramF k σ τ).2, mapRU (paramF k σ τ).1)) ∧
      (∀ (σ τ : Equiv.Perm (Fin k)) (d h : Fin (k + 1)),
        paramF (k + 1) (insMin d σ) (insMax h τ) =
          (insMin d (paramF k σ τ).2, insMax h (paramF k σ τ).1))
  | 0 =>
    let hD0 : ∀ σ τ : Equiv.Perm (Fin 0),
        paramF 0 (mapRU τ) (mapRU σ) = (mapRU (paramF 0 σ τ).2, mapRU (paramF 0 σ τ).1) :=
      fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    ⟨hD0, paramF_insMin_step hD0⟩
  | k + 1 => by
    obtain ⟨ihD, ihE⟩ := paramF_mutual k
    have hD : ∀ σ τ : Equiv.Perm (Fin (k + 1)),
        paramF (k + 1) (mapRU τ) (mapRU σ) =
          (mapRU (paramF (k + 1) σ τ).2, mapRU (paramF (k + 1) σ τ).1) := fun σ τ ↦ by
      obtain ⟨d, σ', rfl⟩ := exists_insMin σ
      let h : Fin (k + 1) := τ.symm (Fin.last k)
      let τ' : Equiv.Perm (Fin k) := removeMax τ
      rw [show τ = insMax h τ' from (ins_removeMax τ).symm, ihE σ' τ' d h]; dsimp only
      rw [mapRU_insMin, mapRU_insMax, ihE (mapRU τ') (mapRU σ') h.rev d.rev, ihD σ' τ']
      dsimp only; rw [← mapRU_insMax, ← mapRU_insMin]
    exact ⟨hD, paramF_insMin_step hD⟩

/-- Symmetry identity $F_k(\tau^{RU}, \sigma^{RU}) = (\beta^{RU}, \alpha^{RU})$ where
$F_k(\sigma, \tau) = (\alpha, \beta)$. -/
theorem paramF_mapRU (k : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    paramF k (mapRU τ) (mapRU σ) = (mapRU (paramF k σ τ).2, mapRU (paramF k σ τ).1) :=
  (paramF_mutual k).1 σ τ

/-- Insertion equivariance $F_{k+1}(I_d^-(\sigma), I_h^+(\tau)) = (I_d^-(\beta), I_h^+(\alpha))$
where $F_k(\sigma, \tau) = (\alpha, \beta)$. -/
theorem paramF_insMin_insMax {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (d h : Fin (k + 1)) :
    paramF (k + 1) (insMin d σ) (insMax h τ) =
      (insMin d (paramF k σ τ).2, insMax h (paramF k σ τ).1) :=
  (paramF_mutual k).2 σ τ d h

/-- Worked $k = 3$ example $F_3(231, 231) = (321, 132)$ in $0$-based `Equiv.Perm (Fin 3)`. -/
theorem example_paramF_three :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    paramF 3 σ σ = (Equiv.swap 0 2, Equiv.swap 1 2) := by
  dsimp only; rw [paramF_eq_iff]; decide

end Papers.arxiv_2610_04809
