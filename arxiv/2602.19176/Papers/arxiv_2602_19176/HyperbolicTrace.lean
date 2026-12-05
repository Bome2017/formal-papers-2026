module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debattam Das, Krishnendu Gongopadhyay,
   Khushi Mishra, "Combinatorial Structure of Inert and Ambiguous Classes in Modular Group",
   arXiv:2602.19176 (v1), https://arxiv.org/abs/2602.19176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19176.ABWords

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Hyperbolic Trace Criterion for `(AB)`-Words and Power Invariance in `PSL(2, ℤ)`

Nonnegative unitriangular `SL(2, ℤ)` lifts `posBlockL` and `posBlockR` for the signed modular
blocks `AB` and `AB⁻¹`, exact characterization of hyperbolic `(AB)`-words in terms of non-constant
`±1` exponent sequences, parabolicity of constant-exponent words `(AB)^N` and `(AB⁻¹)^N`, and
invariance of hyperbolicity under positive powers in `PSL(2, ℤ)` and `ConjClasses PSL(2, ℤ)` for
`arXiv:2602.19176v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_19176.posBlockL`, `Papers.arxiv_2602_19176.posBlockR`,
  `Papers.arxiv_2602_19176.modA_mul_modB_eq_mk_posBlockL`,
  `Papers.arxiv_2602_19176.modA_mul_modB_inv_eq_mk_posBlockR`: nonnegative unitriangular
  `SL(2, ℤ)` lifts `[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]` of `AB` and `AB⁻¹`.
* `Papers.arxiv_2602_19176.isHyperbolicPSL_abWord_iff`,
  `Papers.arxiv_2602_19176.two_le_of_isHyperbolicPSL_abWord`,
  `Papers.arxiv_2602_19176.not_isHyperbolicPSL_abWord_const_one`,
  `Papers.arxiv_2602_19176.not_isHyperbolicPSL_abWord_const_neg_one`: an `(AB)`-word `abWord N α`
  (`1 ≤ N`, `α ∈ signSeqs N`) is hyperbolic if and only if `α` takes both signs, forcing `2 ≤ N`.
* `Papers.arxiv_2602_19176.isHyperbolicPSL_pow_iff`,
  `Papers.arxiv_2602_19176.isHyperbolicClass_conjPow_iff`: for `1 ≤ k`, `γ ^ k` is hyperbolic in
  `PSL(2, ℤ)` if and only if `γ` is hyperbolic, and likewise for `conjPow k` on conjugacy classes.

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`):
  - Trace hyperbolicity condition `|tr(M)| > 2`, primitive and non-primitive hyperbolic powers,
    and `(AB)`-word representations (Section 1.1 lines 118–165, Section 2 lines 311–365,
    767–785, Section 3 lines 839–875, 1048–1069).

## Formalization notes

None in this module (the exclusion of the two constant palindromic parabolic words `(AB)^t` and
`(AB⁻¹)^t` in the ambiguous-class count is used downstream and documented in
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2602_19176

open scoped MatrixGroups

/-! ### Nonnegative unitriangular `SL(2, ℤ)` lifts for `AB` and `AB⁻¹` -/

/-- The upper-unitriangular matrix `[[1, 1], [0, 1]]` in `SL(2, ℤ)` lifting `modA * modB`. -/
def posBlockL : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], by simp [Matrix.det_fin_two]⟩

/-- Explicit `2 × 2` integer matrix of `posBlockL`. -/
theorem posBlockL_val :
    (posBlockL : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![0, 1]] := by rfl

/-- The lower-unitriangular matrix `[[1, 0], [1, 1]]` in `SL(2, ℤ)` lifting `modA * modB⁻¹`. -/
def posBlockR : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, 0], ![1, 1]], by simp [Matrix.det_fin_two]⟩

/-- Explicit `2 × 2` integer matrix of `posBlockR`. -/
theorem posBlockR_val :
    (posBlockR : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 0], ![1, 1]] := by rfl

/-- In `PSL(2, ℤ)`, the positive block `modA * modB` lifts to `posBlockL` (`S * (S * T) = -T`). -/
theorem modA_mul_modB_eq_mk_posBlockL : modA * modB = (posBlockL : PSL(2, ℤ)) := by
  rw [modA_def, modB_def, ← QuotientGroup.mk_mul,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
  right
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [posBlockL_val, ModularGroup.coe_S, TauCeti.ModularGroup.coe_R]

/-- In `PSL(2, ℤ)`, the negative block `modA * modB⁻¹` lifts to `posBlockR`. -/
theorem modA_mul_modB_inv_eq_mk_posBlockR : modA * modB⁻¹ = (posBlockR : PSL(2, ℤ)) := by
  rw [modA_def, modB_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
  left
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [posBlockR_val, ModularGroup.coe_S, TauCeti.ModularGroup.coe_R,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]

/-! ### Parabolicity of constant-sign `(AB)`-words and nonnegativity of mixed products -/

private lemma posBlockL_pow_val (N : ℕ) :
    ((posBlockL ^ N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, (N : ℤ)], ![0, 1]] := by
  induction N with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, posBlockL_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma posBlockR_pow_val (N : ℕ) :
    ((posBlockR ^ N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, 0], ![(N : ℤ), 1]] := by
  induction N with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, posBlockR_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma abWord_const (N : ℕ) (e : ℤ) :
    abWord N (fun _ ↦ e) = (modA * modB ^ e) ^ N := by
  rw [abWord_def]
  induction N with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, ih, pow_succ']

/-- The constant-`1` word `abWord N (fun _ ↦ 1) = (AB)^N` is parabolic (or trivial for `N = 0`),
hence never hyperbolic. -/
theorem not_isHyperbolicPSL_abWord_const_one (N : ℕ) :
    ¬ IsHyperbolicPSL (abWord N (fun _ ↦ 1)) := by
  rw [abWord_const, zpow_one, modA_mul_modB_eq_mk_posBlockL, ← QuotientGroup.mk_pow,
    isHyperbolicPSL_mk_iff_two_lt_abs_trace, posBlockL_pow_val]
  simp [Matrix.trace_fin_two]

/-- The constant-`(-1)` word `abWord N (fun _ ↦ -1) = (AB⁻¹)^N` is parabolic (or trivial for
`N = 0`), hence never hyperbolic. -/
theorem not_isHyperbolicPSL_abWord_const_neg_one (N : ℕ) :
    ¬ IsHyperbolicPSL (abWord N (fun _ ↦ -1)) := by
  rw [abWord_const, zpow_neg_one, modA_mul_modB_inv_eq_mk_posBlockR, ← QuotientGroup.mk_pow,
    isHyperbolicPSL_mk_iff_two_lt_abs_trace, posBlockR_pow_val]
  simp [Matrix.trace_fin_two]

private def signedBlockSL (e : ℤ) : SL(2, ℤ) :=
  if 0 ≤ e then posBlockL else posBlockR

private lemma signedBlockSL_one : signedBlockSL 1 = posBlockL := rfl

private lemma signedBlockSL_neg_one : signedBlockSL (-1) = posBlockR := rfl

private lemma mk_signedBlockSL {e : ℤ} (he : e = 1 ∨ e = -1) :
    (signedBlockSL e : PSL(2, ℤ)) = modA * modB ^ e := by
  rcases he with rfl | rfl
  · rw [signedBlockSL_one, zpow_one, modA_mul_modB_eq_mk_posBlockL]
  · rw [signedBlockSL_neg_one, zpow_neg_one, modA_mul_modB_inv_eq_mk_posBlockR]

private def abWordSL (N : ℕ) (α : ZMod N → ℤ) : SL(2, ℤ) :=
  (List.ofFn fun j : Fin N ↦ signedBlockSL (α (j.val : ZMod N))).prod

private lemma abWordSL_def (N : ℕ) (α : ZMod N → ℤ) :
    abWordSL N α = (List.ofFn fun j : Fin N ↦ signedBlockSL (α (j.val : ZMod N))).prod := rfl

private lemma mk_abWordSL {N : ℕ} {α : ZMod N → ℤ} (hα : α ∈ signSeqs N) :
    (abWordSL N α : PSL(2, ℤ)) = abWord N α := by
  change QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) (abWordSL N α) = abWord N α
  rw [abWordSL_def, map_list_prod, List.map_ofFn, abWord_def]
  congr 2
  funext j
  exact mk_signedBlockSL (mem_signSeqs_iff.mp hα (j.val : ZMod N))

/-- Entrywise nonnegativity with positive diagonal on `SL(2, ℤ)`, preserved by products of
`posBlockL` and `posBlockR`. -/
private def IsNonnegDiagPos (M : SL(2, ℤ)) : Prop :=
  1 ≤ M 0 0 ∧ 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 ∧ 1 ≤ M 1 1

private lemma isNonnegDiagPos_iff {M : SL(2, ℤ)} :
    IsNonnegDiagPos M ↔ 1 ≤ M 0 0 ∧ 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 ∧ 1 ≤ M 1 1 := Iff.rfl

private lemma isNonnegDiagPos_one : IsNonnegDiagPos 1 := by
  rw [isNonnegDiagPos_iff]; simp

private lemma isNonnegDiagPos_posBlockL : IsNonnegDiagPos posBlockL := by
  rw [isNonnegDiagPos_iff]; simp [posBlockL_val]

private lemma isNonnegDiagPos_posBlockR : IsNonnegDiagPos posBlockR := by
  rw [isNonnegDiagPos_iff]; simp [posBlockR_val]

private lemma isNonnegDiagPos_signedBlockSL (e : ℤ) : IsNonnegDiagPos (signedBlockSL e) := by
  change IsNonnegDiagPos (if 0 ≤ e then posBlockL else posBlockR)
  split_ifs
  · exact isNonnegDiagPos_posBlockL
  · exact isNonnegDiagPos_posBlockR

private lemma isNonnegDiagPos_mul {M K : SL(2, ℤ)} (hM : IsNonnegDiagPos M)
    (hK : IsNonnegDiagPos K) : IsNonnegDiagPos (M * K) := by
  rcases isNonnegDiagPos_iff.mp hM with ⟨hM00, hM01, hM10, hM11⟩
  rcases isNonnegDiagPos_iff.mp hK with ⟨hK00, hK01, hK10, hK11⟩
  rw [isNonnegDiagPos_iff]
  have hmul : ∀ i j : Fin 2, (M * K) i j = M i 0 * K 0 j + M i 1 * K 1 j := fun i j ↦ by
    change ((M : Matrix (Fin 2) (Fin 2) ℤ) * (K : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul 0 0, hmul 0 1, hmul 1 0, hmul 1 1]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma isNonnegDiagPos_list_prod {L : List SL(2, ℤ)}
    (hL : ∀ M ∈ L, IsNonnegDiagPos M) : IsNonnegDiagPos L.prod := by
  induction L with
  | nil => exact isNonnegDiagPos_one
  | cons M tl ih =>
    rw [List.prod_cons]
    exact isNonnegDiagPos_mul (hL M List.mem_cons_self)
      (ih fun K hK ↦ hL K (List.mem_cons_of_mem M hK))

private lemma three_le_trace_posBlockL_mul_posBlockR {mid : SL(2, ℤ)}
    (hmid : IsNonnegDiagPos mid) :
    3 ≤ ((posBlockL * mid * posBlockR : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  rcases isNonnegDiagPos_iff.mp hmid with ⟨h00, h01, h10, h11⟩
  have htr : ((posBlockL * mid * posBlockR : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      mid 0 0 + mid 0 1 + mid 1 0 + 2 * mid 1 1 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, posBlockL_val, posBlockR_val,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  omega

private lemma ofFn_prod_head_mid_last {G : Type*} [Monoid G] (m : ℕ) (f : Fin (m + 2) → G) :
    (List.ofFn f).prod =
      f 0 * (List.ofFn fun j : Fin m ↦ f j.succ.castSucc).prod * f (Fin.last (m + 1)) := by
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ', List.prod_concat, mul_assoc]
  rfl

private lemma isHyperbolicPSL_abWord_of_boundary (m : ℕ) {β : ZMod (m + 2) → ℤ}
    (hβ : β ∈ signSeqs (m + 2)) (hβ0 : β 0 = 1) (hβlast : β ((m + 1 : ℕ) : ZMod (m + 2)) = -1) :
    IsHyperbolicPSL (abWord (m + 2) β) := by
  rw [← mk_abWordSL hβ, isHyperbolicPSL_mk_iff_two_lt_abs_trace]
  set f : Fin (m + 2) → SL(2, ℤ) := fun j ↦ signedBlockSL (β (j.val : ZMod (m + 2)))
  set mid : SL(2, ℤ) := (List.ofFn fun j : Fin m ↦ f j.succ.castSucc).prod
  have hf0 : f 0 = posBlockL := by
    change signedBlockSL (β ((0 : ℕ) : ZMod (m + 2))) = posBlockL
    rw [Nat.cast_zero, hβ0, signedBlockSL_one]
  have hflast : f (Fin.last (m + 1)) = posBlockR := by
    change signedBlockSL (β ((m + 1 : ℕ) : ZMod (m + 2))) = posBlockR
    rw [hβlast, signedBlockSL_neg_one]
  have hprod : abWordSL (m + 2) β = posBlockL * mid * posBlockR := by
    rw [abWordSL_def]
    change (List.ofFn f).prod = posBlockL * mid * posBlockR
    rw [ofFn_prod_head_mid_last m f, hf0, hflast]
  have hmid : IsNonnegDiagPos mid := by
    refine isNonnegDiagPos_list_prod fun M hM ↦ ?_
    rw [List.mem_ofFn] at hM
    obtain ⟨j, rfl⟩ := hM
    exact isNonnegDiagPos_signedBlockSL _
  have htr : 3 ≤ ((abWordSL (m + 2) β : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    rw [hprod]
    exact three_le_trace_posBlockL_mul_posBlockR hmid
  exact lt_of_lt_of_le (by decide) (htr.trans (le_abs_self _))

private lemma exists_neg_one_succ_one {N : ℕ} (hN : 1 ≤ N) {α : ZMod N → ℤ}
    (hα : α ∈ signSeqs N) (hne : ∃ i j : ZMod N, α i ≠ α j) :
    ∃ r : ZMod N, α r = -1 ∧ α (r + 1) = 1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hα' := mem_signSeqs_iff.mp hα
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hex_pair : (∃ u : ZMod N, α u = -1) ∧ (∃ v : ZMod N, α v = 1) := by
    rcases hα' i₀ with hi | hi <;> rcases hα' j₀ with hj | hj
    · exact absurd (hi.trans hj.symm) hij
    · exact ⟨⟨j₀, hj⟩, ⟨i₀, hi⟩⟩
    · exact ⟨⟨i₀, hi⟩, ⟨j₀, hj⟩⟩
    · exact absurd (hi.trans hj.symm) hij
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hex_pair
  have hex_nat : ∃ k : ℕ, α (u + (k : ZMod N)) = 1 :=
    ⟨(v - u).val, by rw [ZMod.natCast_zmod_val, add_sub_cancel, hv]⟩
  set k := Nat.find hex_nat
  have hk_spec : α (u + (k : ZMod N)) = 1 := Nat.find_spec hex_nat
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, Nat.cast_zero, add_zero, hu] at hk_spec
    omega
  have hk_prev_ne : α (u + ((k - 1 : ℕ) : ZMod N)) ≠ 1 := Nat.find_min hex_nat (by omega)
  have hk_prev : α (u + ((k - 1 : ℕ) : ZMod N)) = -1 := by
    rcases hα' (u + ((k - 1 : ℕ) : ZMod N)) with h1 | hneg1
    · exact absurd h1 hk_prev_ne
    · exact hneg1
  refine ⟨u + ((k - 1 : ℕ) : ZMod N), hk_prev, ?_⟩
  have hcast : u + ((k - 1 : ℕ) : ZMod N) + 1 = u + (k : ZMod N) := by
    calc u + ((k - 1 : ℕ) : ZMod N) + 1
        = u + (((k - 1 + 1 : ℕ) : ZMod N)) := by push_cast; ring
      _ = u + (k : ZMod N) := by rw [show k - 1 + 1 = k by omega]
  rwa [hcast]

/-! ### Hyperbolicity characterization for `(AB)`-words -/

/-- For `1 ≤ N` and `α ∈ signSeqs N`, `abWord N α` is hyperbolic in `PSL(2, ℤ)` if and only if
`α` is non-constant (takes both values `1` and `-1`). -/
theorem isHyperbolicPSL_abWord_iff {N : ℕ} (hN : 1 ≤ N) {α : ZMod N → ℤ}
    (hα : α ∈ signSeqs N) :
    IsHyperbolicPSL (abWord N α) ↔ ∃ i j : ZMod N, α i ≠ α j := by
  refine ⟨fun hhyp ↦ ?_, fun hne ↦ ?_⟩
  · by_contra hconst
    push Not at hconst
    rcases mem_signSeqs_iff.mp hα 0 with h0 | h0
    · have heq : α = fun _ ↦ 1 := funext fun i ↦ (hconst i 0).trans h0
      exact not_isHyperbolicPSL_abWord_const_one N (heq ▸ hhyp)
    · have heq : α = fun _ ↦ -1 := funext fun i ↦ (hconst i 0).trans h0
      exact not_isHyperbolicPSL_abWord_const_neg_one N (heq ▸ hhyp)
  · have hN2 : 2 ≤ N := by
      by_contra hlt
      have hN1 : N = 1 := by omega
      subst hN1
      obtain ⟨i, j, hij⟩ := hne
      exact hij (congr_arg α (Subsingleton.elim i j))
    obtain ⟨r, hr_neg, hr_one⟩ := exists_neg_one_succ_one hN hα hne
    have : NeZero N := ⟨by omega⟩
    set s : ℤ := -((r.val : ℤ) + 1)
    set β : ZMod N → ℤ := deltaShift s α
    have hs_cast : (s : ZMod N) = -(r + 1) := by
      simp only [s, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_zmod_val]
    have hβ_mem : β ∈ signSeqs N := (mem_signSeqs_deltaShift_iff s).mpr hα
    have hβ0 : β 0 = 1 := by
      simp only [β, deltaShift_apply, zero_sub, hs_cast, neg_neg]
      exact hr_one
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
    have hβlast : β ((m + 1 : ℕ) : ZMod (m + 2)) = -1 := by
      have hz : ((m + 2 : ℕ) : ZMod (m + 2)) = 0 := ZMod.natCast_self (m + 2)
      have hlast_eq : ((m + 1 : ℕ) : ZMod (m + 2)) = -1 := by
        have hsum : ((m + 1 + 1 : ℕ) : ZMod (m + 2)) = 0 := by
          rw [show m + 1 + 1 = m + 2 by omega, hz]
        push_cast at hsum ⊢
        linear_combination hsum
      simp only [β, deltaShift_apply, hlast_eq, hs_cast]
      have harg : (-1 : ZMod (m + 2)) - -(r + 1) = r := by ring
      rwa [harg]
    exact (isHyperbolicPSL_of_isConj (isConj_abWord_deltaShift (m + 2) s α)).mpr
      (isHyperbolicPSL_abWord_of_boundary m hβ_mem hβ0 hβlast)

/-- Any hyperbolic `(AB)`-word `abWord N α` with `α ∈ signSeqs N` has block count `2 ≤ N`. -/
theorem two_le_of_isHyperbolicPSL_abWord {N : ℕ} {α : ZMod N → ℤ}
    (hα : α ∈ signSeqs N) (hhyp : IsHyperbolicPSL (abWord N α)) : 2 ≤ N := by
  rcases N with _ | n
  · rw [abWord_zero] at hhyp
    exact absurd hhyp not_isHyperbolicPSL_one
  · rcases n with _ | m
    · obtain ⟨i, j, hij⟩ := (isHyperbolicPSL_abWord_iff (le_refl 1) hα).mp hhyp
      exact absurd (congr_arg α (Subsingleton.elim i j)) hij
    · omega

/-! ### Cayley–Hamilton trace recurrence and power preservation of hyperbolicity -/

private lemma sl2_sq_eq_trace_smul_sub_one (M : SL(2, ℤ)) :
    (M : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ) =
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace • (M : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
  have hdet : (M : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := M.prop
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.one_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private def slTracePow (M : SL(2, ℤ)) (n : ℕ) : ℤ :=
  ((M ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace

private lemma slTracePow_zero (M : SL(2, ℤ)) : slTracePow M 0 = 2 := by
  change ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 2
  simp

private lemma slTracePow_one (M : SL(2, ℤ)) :
    slTracePow M 1 = (M : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  change ((M ^ 1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = _
  rw [pow_one]

private lemma slTracePow_add_two (M : SL(2, ℤ)) (n : ℕ) :
    slTracePow M (n + 2) = slTracePow M 1 * slTracePow M (n + 1) - slTracePow M n := by
  set A : Matrix (Fin 2) (Fin 2) ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ)
  have hpow : ∀ m : ℕ, ((M ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = A ^ m :=
    Matrix.SpecialLinearGroup.coe_pow M
  change ((M ^ (n + 2) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
    ((M ^ 1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace *
      ((M ^ (n + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace -
      ((M ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace
  rw [hpow (n + 2), hpow 1, hpow (n + 1), hpow n, pow_one]
  have hmat : A ^ (n + 2) = A.trace • A ^ (n + 1) - A ^ n := by
    calc A ^ (n + 2) = A ^ n * (A * A) := by rw [pow_add, sq]
      _ = A ^ n * (A.trace • A - 1) := by rw [sl2_sq_eq_trace_smul_sub_one M]
      _ = A.trace • (A ^ n * A) - A ^ n := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      _ = A.trace • A ^ (n + 1) - A ^ n := by rw [pow_succ]
  rw [hmat, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

private lemma trace_rec_quad_invariant {t : ℕ → ℤ} (ht0 : t 0 = 2)
    (hrec : ∀ n, t (n + 2) = t 1 * t (n + 1) - t n) (n : ℕ) :
    t (n + 1) ^ 2 - t 1 * t (n + 1) * t n + t n ^ 2 = 4 - t 1 ^ 2 := by
  induction n with
  | zero => rw [ht0]; ring
  | succ m ih =>
    calc t (m + 2) ^ 2 - t 1 * t (m + 2) * t (m + 1) + t (m + 1) ^ 2
        = t (m + 1) ^ 2 - t 1 * t (m + 1) * t m + t m ^ 2 := by rw [hrec m]; ring
      _ = 4 - t 1 ^ 2 := ih

private lemma abs_le_two_of_trace_rec {t : ℕ → ℤ} (ht0 : t 0 = 2)
    (hrec : ∀ n, t (n + 2) = t 1 * t (n + 1) - t n) (hle : |t 1| ≤ 2) (n : ℕ) :
    |t n| ≤ 2 := by
  have hbounds : -2 ≤ t 1 ∧ t 1 ≤ 2 := abs_le.mp hle
  by_cases h2 : t 1 = 2
  · have hconst : ∀ m : ℕ, t m = 2 := fun m ↦ by
      induction m with
      | zero => exact ht0
      | succ m ih =>
        have hinv := trace_rec_quad_invariant ht0 hrec m
        rw [h2, ih] at hinv
        have hsq : (t (m + 1) - 2) ^ 2 = 0 := by linear_combination hinv
        have hsub : t (m + 1) - 2 = 0 := sq_eq_zero_iff.mp hsq
        omega
    rw [hconst n]; simp
  · by_cases hneg2 : t 1 = -2
    · have halt : ∀ m : ℕ, |t m| = 2 := fun m ↦ by
        induction m with
        | zero => simp [ht0]
        | succ m ih =>
          have hinv := trace_rec_quad_invariant ht0 hrec m
          rw [hneg2] at hinv
          have hsq : (t (m + 1) + t m) ^ 2 = 0 := by linear_combination hinv
          have hadd : t (m + 1) = -t m := by have := sq_eq_zero_iff.mp hsq; omega
          rw [hadd, abs_neg, ih]
      rw [halt n]
    · have hmid : -1 ≤ t 1 ∧ t 1 ≤ 1 := by omega
      have hinv := trace_rec_quad_invariant ht0 hrec n
      set c : ℤ := 4 - t 1 ^ 2
      have hc : 3 ≤ c := by simp only [c]; nlinarith
      have h4 : (2 * t (n + 1) - t 1 * t n) ^ 2 + c * (t n ^ 2 - 4) = 0 := by
        simp only [c]; linear_combination 4 * hinv
      have htn_sq : t n ^ 2 ≤ 4 := by
        have hnonneg : 0 ≤ (2 * t (n + 1) - t 1 * t n) ^ 2 := sq_nonneg _
        nlinarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma trace_rec_strict_mono {t : ℕ → ℤ} (ht0 : t 0 = 2)
    (hrec : ∀ n, t (n + 2) = t 1 * t (n + 1) - t n) (hge : 3 ≤ |t 1|) :
    ∀ n : ℕ, 2 ≤ |t n| ∧ |t n| < |t (n + 1)| := fun n ↦ by
  induction n with
  | zero =>
    change 2 ≤ |t 0| ∧ |t 0| < |t 1|
    have habs0 : |t 0| = 2 := by rw [ht0]; rfl
    rw [habs0]
    exact ⟨le_refl 2, by omega⟩
  | succ m ih =>
    rcases ih with ⟨hm_ge, hm_lt⟩
    change 2 ≤ |t (m + 1)| ∧ |t (m + 1)| < |t (m + 2)|
    refine ⟨by omega, ?_⟩
    have hmul : 3 * |t (m + 1)| ≤ |t 1 * t (m + 1)| := by
      rw [abs_mul]
      nlinarith [abs_nonneg (t (m + 1))]
    have htri : |t 1 * t (m + 1)| ≤ |t (m + 2)| + |t m| := by
      calc |t 1 * t (m + 1)|
          = |(t 1 * t (m + 1) - t m) + t m| := by ring_nf
        _ ≤ |t 1 * t (m + 1) - t m| + |t m| := abs_add_le _ _
        _ = |t (m + 2)| + |t m| := by rw [← hrec m]
    omega

/-- In `PSL(2, ℤ)`, for every positive exponent `1 ≤ k`, `γ ^ k` is hyperbolic if and only if `γ`
is hyperbolic. -/
theorem isHyperbolicPSL_pow_iff {γ : PSL(2, ℤ)} {k : ℕ} (hk : 1 ≤ k) :
    IsHyperbolicPSL (γ ^ k) ↔ IsHyperbolicPSL γ := by
  induction γ using QuotientGroup.induction_on with | H M =>
  rw [← QuotientGroup.mk_pow, isHyperbolicPSL_mk_iff_two_lt_abs_trace,
    isHyperbolicPSL_mk_iff_two_lt_abs_trace]
  have hk_tr : ((M ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = slTracePow M k := rfl
  rw [hk_tr, ← slTracePow_one M]
  refine ⟨fun hpow ↦ ?_, fun h1 ↦ ?_⟩
  · by_contra hle
    have habs : |slTracePow M k| ≤ 2 :=
      abs_le_two_of_trace_rec (slTracePow_zero M) (slTracePow_add_two M) (by omega) k
    omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hstep :=
      trace_rec_strict_mono (slTracePow_zero M) (slTracePow_add_two M) (by omega) m
    omega

/-- On `ConjClasses PSL(2, ℤ)`, for every `1 ≤ k`, `conjPow k c` is hyperbolic if and only if `c`
is hyperbolic. -/
theorem isHyperbolicClass_conjPow_iff {c : ConjClasses PSL(2, ℤ)} {k : ℕ} (hk : 1 ≤ k) :
    IsHyperbolicClass (conjPow k c) ↔ IsHyperbolicClass c := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  rw [conjPow_mk, isHyperbolicClass_mk, isHyperbolicClass_mk]
  exact isHyperbolicPSL_pow_iff hk

end Papers.arxiv_2602_19176
