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

public import Papers.arxiv_2605_28489.GivensGates
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Implementation, Sign-Flip Commutation & Uncomputation (`arXiv:2605.28489`)

This module formalizes the circuit-level results of Section 2 (`main.tex:326-391`), the
permutation-up-to-signs circuit of Section 3 (`main.tex:469-511`, `fig:permutation`), and
Appendix A (`main.tex:649-663`) of Felix Rupprecht and Sabine Wölk, *"Faster matrix product state
preparation by exploiting symmetry-induced block-sparsity"* (`arXiv:2605.28489`).

## Main results

- `cyclicShift_conj_even_layer_eq_odd_layer`: decrement/increment cyclic-shift conjugation
  transforming the left layer form (with final block `I`) into the right layer form
  (`main.tex:349-350`).
- `ryRzLayerMat_mul_diagSign`, `ryLayerMatReal_mul_diagSign`, `ryRzLayerProd_comm_diagSign`,
  `ryLayerProdReal_comm_diagSign`: dynamic angle adaptation commuting arbitrary diagonal sign flips
  through `R_y`/`R_z` layer chains (`main.tex:370-375`).
- `layerToffoliComplex_ge`, `layerToffoliComplex_min_attained`, `layerToffoliReal_ge`,
  `layerToffoliReal_min_attained`, `real_unitary_synthesis_speedup_sqrt_two`: analytical
  Toffoli/ancilla trade-off minima and the `√2` speedup for real unitaries
  (`main.tex:342-347, 390`).
- `computational_basis_x_expansion_zero`, `computational_basis_x_expansion_one`,
  `xBasisVec_orthonormal`, `measurement_based_uncomputation_single_qubit`,
  `measurement_based_uncomputation_multi_qubit`: Appendix A (`main.tex:649-663`) `X`-basis
  measurement-based uncomputation.
- `permutation_circuit_up_to_signs`: QROAM + SWAP + `X`-measurement circuit implementing a
  basis-state permutation `P` up to known sign flips (`main.tex:470-478`, `fig:permutation`).
-/

public section

namespace Papers.arxiv_2605_28489

open Matrix Complex

/-! ### Cyclic decrement/increment shift for odd layers (`main.tex:349-350`) -/

/-- Cyclic decrement permutation `j ↦ j - 1 (mod l)` on `Fin l` (`main.tex:349`). -/
def cyclicDecPerm (l : ℕ) : Equiv.Perm (Fin l) where
  toFun j := ⟨if j.val = 0 then l - 1 else j.val - 1, by
    have := j.isLt; split_ifs <;> omega⟩
  invFun j := ⟨if j.val + 1 = l then 0 else j.val + 1, by
    have := j.isLt; split_ifs <;> omega⟩
  left_inv j := by
    apply Fin.ext
    have := j.isLt
    by_cases h : j.val = 0
    · simp [h]; omega
    · have hne : j.val - 1 + 1 ≠ l := by omega
      simp [h, hne]; omega
  right_inv j := by
    apply Fin.ext
    have := j.isLt
    by_cases h : j.val + 1 = l
    · simp [h]; omega
    · simp [h]

theorem cyclicDecPerm_val {l : ℕ} (j : Fin l) :
    (cyclicDecPerm l j).val = if j.val = 0 then l - 1 else j.val - 1 := by
  rfl

/-- **Cyclic-shift layer transformation** (`main.tex:349-350`): for even dimension `2 * m`
(`m ≥ 1`), conjugating an unshifted (left-form) layer whose last `2 × 2` block is `1` by the cyclic
decrement/increment permutation matrices yields the shifted (right-form) layer. -/
theorem cyclicShift_conj_even_layer_eq_odd_layer {m : ℕ} (hm : 1 ≤ m) {R : Type*}
    [CommRing R] [StarRing R]
    (blocks : Fin (layerBlockCount (2 * m) false) → Matrix (Fin 2) (Fin 2) R)
    (hlast : blocks ⟨m - 1, by simp; omega⟩ = 1) :
    (cyclicDecPerm (2 * m)).permMatrix R * alternatingLayer false blocks *
      ((cyclicDecPerm (2 * m)).permMatrix R)ᴴ =
    alternatingLayer true (fun r ↦ blocks ⟨r.val, by
      have hr := r.isLt
      simp only [layerBlockCount_true, layerBlockCount_false] at hr ⊢
      omega⟩) := by
  have hcntF : layerBlockCount (2 * m) false = m := by simp
  have hcntT : layerBlockCount (2 * m) true = m - 1 := by
    simp only [layerBlockCount_true]
    omega
  have hperm_mul : ∀ (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (i j : Fin (2 * m)),
      ((cyclicDecPerm (2 * m)).permMatrix R * M * ((cyclicDecPerm (2 * m)).permMatrix R)ᴴ) i j =
        M (cyclicDecPerm (2 * m) i) (cyclicDecPerm (2 * m) j) := by
    intro M i j
    rw [Matrix.conjTranspose_permMatrix, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply,
      PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq]
    rw [Finset.sum_eq_single (cyclicDecPerm (2 * m) i)]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (cyclicDecPerm (2 * m) j)]
      · simp
      · intro b _ hb
        have hne : (cyclicDecPerm (2 * m)).symm b ≠ j := fun h ↦ by
          apply hb
          simpa using congrArg (cyclicDecPerm (2 * m)) h
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext i j
  rw [hperm_mul, alternatingLayer_apply, alternatingLayer_apply]
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_le, and_self, Nat.sub_zero]
  set di := cyclicDecPerm (2 * m) i
  set dj := cyclicDecPerm (2 * m) j
  have hdi : di.val = if i.val = 0 then 2 * m - 1 else i.val - 1 := cyclicDecPerm_val i
  have hdj : dj.val = if j.val = 0 then 2 * m - 1 else j.val - 1 := cyclicDecPerm_val j
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  by_cases hi0 : i.val = 0
  · have hdi_eq : di.val = 2 * m - 1 := by simp [hdi, hi0]
    have hdiv_i : di.val / 2 = m - 1 := by omega
    have hmod_i : di.val % 2 = 1 := by omega
    have hlt_i : di.val / 2 < layerBlockCount (2 * m) false := by omega
    have hnot : ¬(1 ≤ i.val ∧ 1 ≤ j.val) := by omega
    simp only [hnot, ↓reduceIte]
    by_cases hj0 : j.val = 0
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      simp only [↓reduceIte, hlt_i, ↓reduceDIte]
      have hidx : (⟨dj.val / 2, hlt_i⟩ : Fin (layerBlockCount (2 * m) false)) =
          ⟨m - 1, by simp; omega⟩ := Fin.ext hdiv_i
      rw [hidx, hlast, Matrix.one_apply_eq]
      simp [di, dj]
    · have hne_ij : i ≠ j := fun h ↦ hj0 (h ▸ hi0)
      simp only [hne_ij, ↓reduceIte]
      have hdj_eq : dj.val = j.val - 1 := by simp [hdj, hj0]
      by_cases hjlast : j.val = 2 * m - 1
      · have hdiv_j : dj.val / 2 = m - 1 := by omega
        have hmod_j : dj.val % 2 = 0 := by omega
        have hsame : di.val / 2 = dj.val / 2 := by omega
        simp only [← hsame, ↓reduceIte, hlt_i, ↓reduceDIte]
        have hidx : (⟨di.val / 2, hlt_i⟩ : Fin (layerBlockCount (2 * m) false)) =
            ⟨m - 1, by simp; omega⟩ := Fin.ext hdiv_i
        rw [hidx, hlast]
        exact Matrix.one_apply_ne (fun h ↦ by
          have hv := congrArg Fin.val h; simp only at hv; omega)
      · have hne_div : di.val / 2 ≠ dj.val / 2 := by omega
        simp [hne_div]
  · have hdi_eq : di.val = i.val - 1 := by simp [hdi, hi0]
    by_cases hj0 : j.val = 0
    · have hdj_eq : dj.val = 2 * m - 1 := by simp [hdj, hj0]
      have hnot : ¬(1 ≤ i.val ∧ 1 ≤ j.val) := by omega
      have hne_ij : i ≠ j := fun h ↦ hi0 (h.symm ▸ hj0)
      simp only [hnot, hne_ij, ↓reduceIte]
      by_cases hilast : i.val = 2 * m - 1
      · have hdiv_i : di.val / 2 = m - 1 := by omega
        have hdiv_j : dj.val / 2 = m - 1 := by omega
        have hmod_i : di.val % 2 = 0 := by omega
        have hmod_j : dj.val % 2 = 1 := by omega
        have hlt_i : di.val / 2 < layerBlockCount (2 * m) false := by omega
        have hsame : di.val / 2 = dj.val / 2 := by omega
        simp only [← hsame, ↓reduceIte, hlt_i, ↓reduceDIte]
        have hidx : (⟨di.val / 2, hlt_i⟩ : Fin (layerBlockCount (2 * m) false)) =
            ⟨m - 1, by simp; omega⟩ := Fin.ext hdiv_i
        rw [hidx, hlast]
        exact Matrix.one_apply_ne (fun h ↦ by
          have hv := congrArg Fin.val h; simp only at hv; omega)
      · have hne_div : di.val / 2 ≠ dj.val / 2 := by omega
        simp [hne_div]
    · have hdj_eq : dj.val = j.val - 1 := by simp [hdj, hj0]
      have hge : 1 ≤ i.val ∧ 1 ≤ j.val := by omega
      simp only [hge, and_self, ↓reduceIte, hdi_eq, hdj_eq]
      by_cases hsame : (i.val - 1) / 2 = (j.val - 1) / 2
      · simp only [← hsame, ↓reduceIte]
        by_cases hltT : (i.val - 1) / 2 < layerBlockCount (2 * m) true
        · have hltF : (i.val - 1) / 2 < layerBlockCount (2 * m) false := by omega
          simp only [hltF, hltT, ↓reduceDIte]
        · have hilast : i.val = 2 * m - 1 := by omega
          have hjlast : j.val = 2 * m - 1 := by omega
          have hij : i = j := Fin.ext (by omega)
          subst hij
          have hltF : (i.val - 1) / 2 < layerBlockCount (2 * m) false := by omega
          simp only [hltF, hltT, ↓reduceDIte, ↓reduceIte]
          have hidx : (⟨(i.val - 1) / 2, hltF⟩ : Fin (layerBlockCount (2 * m) false)) =
              ⟨m - 1, by simp; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx, hlast, Matrix.one_apply_eq]
      · simp [hsame]

/-! ### Sign-flip commutation through full `R_y R_z` and real `R_y` layers (`main.tex:370-375`) -/

/-- Commuting an arbitrary diagonal sign matrix `diagSign s` through a parallel `R_y R_z` layer
by dynamically flipping the signs of `R_y` angles according to `s` (`main.tex:370-374`). -/
theorem ryRzLayerMat_mul_diagSign {l : ℕ} {p : Bool}
    (L : RyRzLayerParams l p) (s : Fin l → Bool) :
    let L' : RyRzLayerParams l p :=
      { theta := fun r ↦
          let k := layerBlockStart p r.val
          have hk : k + 1 < l := layerBlockStart_add_one_lt r.isLt
          signVal (R := ℝ) (s ⟨k, by omega⟩) * signVal (R := ℝ) (s ⟨k + 1, hk⟩) * L.theta r
        phi := L.phi }
    ryRzLayerMat L * diagSign (R := ℂ) s = diagSign (R := ℂ) s * ryRzLayerMat L' := by
  intro L'
  set offset := if p then 1 else 0
  have hoff_eq : (if p then 1 else 0) = offset := rfl
  ext i j
  rw [ryRzLayerMat_eq, ryRzLayerMat_eq, diagSign_eq_diagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul, alternatingLayer_apply, alternatingLayer_apply]
  dsimp only
  simp only [hoff_eq]
  by_cases h1 : offset ≤ i.val ∧ offset ≤ j.val
  · simp only [h1, and_self, ↓reduceIte]
    by_cases hsame : (i.val - offset) / 2 = (j.val - offset) / 2
    · simp only [← hsame, ↓reduceIte]
      by_cases hlt : (i.val - offset) / 2 < layerBlockCount l p
      · simp only [hlt, ↓reduceDIte]
        let r : Fin (layerBlockCount l p) := ⟨(i.val - offset) / 2, hlt⟩
        let k := layerBlockStart p r.val
        have hk : k + 1 < l := layerBlockStart_add_one_lt hlt
        have hk_def : k = 2 * ((i.val - offset) / 2) + offset := by
          cases p <;> simp [k, r, offset]
        let a : Fin 2 := ⟨(i.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
        let b : Fin 2 := ⟨(j.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
        let s₀ := s ⟨k, by omega⟩
        let s₁ := s ⟨k + 1, hk⟩
        have hcomm2 : (rotY (L.theta r) * rotZ (L.phi r)) * diagSign (R := ℂ) ![s₀, s₁] =
            diagSign (R := ℂ) ![s₀, s₁] * (rotY (L'.theta r) * rotZ (L'.phi r)) := by
          rw [Matrix.mul_assoc, rotZ_mul_diagSign, ← Matrix.mul_assoc, rotY_mul_diagSign,
            Matrix.mul_assoc]
        have h2 := congrFun (congrFun hcomm2 a) b
        rw [diagSign_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at h2
        have ha_val : (![s₀, s₁] : Fin 2 → Bool) a = s i := by
          rcases Nat.mod_two_eq_zero_or_one (i.val - offset) with hm | hm
          · have ha0 : a = 0 := Fin.ext hm
            have hi0 : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [ha0, hi0, s₀]
          · have ha1 : a = 1 := Fin.ext hm
            have hi1 : i = ⟨k + 1, hk⟩ := Fin.ext (by dsimp only; omega)
            simp [ha1, hi1, s₁]
        have hb_val : (![s₀, s₁] : Fin 2 → Bool) b = s j := by
          rcases Nat.mod_two_eq_zero_or_one (j.val - offset) with hm | hm
          · have hb0 : b = 0 := Fin.ext hm
            have hj0 : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [hb0, hj0, s₀]
          · have hb1 : b = 1 := Fin.ext hm
            have hj1 : j = ⟨k + 1, hk⟩ := Fin.ext (by dsimp only; omega)
            simp [hb1, hj1, s₁]
        simpa [ha_val, hb_val] using h2
      · simp only [hlt, ↓reduceDIte]
        by_cases hij : i = j <;> simp [hij]
    · simp [hsame]
  · simp only [h1, ↓reduceIte]
    by_cases hij : i = j <;> simp [hij]

/-- Real version: commuting an arbitrary diagonal sign matrix `diagSign s` through a parallel real
`R_y` layer (`main.tex:370-374`). -/
theorem ryLayerMatReal_mul_diagSign {l : ℕ} (p : Bool)
    (theta : Fin (layerBlockCount l p) → ℝ) (s : Fin l → Bool) :
    let theta' : Fin (layerBlockCount l p) → ℝ := fun r ↦
      let k := layerBlockStart p r.val
      have hk : k + 1 < l := layerBlockStart_add_one_lt r.isLt
      signVal (R := ℝ) (s ⟨k, by omega⟩) * signVal (R := ℝ) (s ⟨k + 1, hk⟩) * theta r
    ryLayerMatReal p theta * diagSign (R := ℝ) s =
      diagSign (R := ℝ) s * ryLayerMatReal p theta' := by
  intro theta'
  set offset := if p then 1 else 0
  have hoff_eq : (if p then 1 else 0) = offset := rfl
  ext i j
  rw [ryLayerMatReal_eq, ryLayerMatReal_eq, diagSign_eq_diagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul, alternatingLayer_apply, alternatingLayer_apply]
  dsimp only
  simp only [hoff_eq]
  by_cases h1 : offset ≤ i.val ∧ offset ≤ j.val
  · simp only [h1, and_self, ↓reduceIte]
    by_cases hsame : (i.val - offset) / 2 = (j.val - offset) / 2
    · simp only [← hsame, ↓reduceIte]
      by_cases hlt : (i.val - offset) / 2 < layerBlockCount l p
      · simp only [hlt, ↓reduceDIte]
        let r : Fin (layerBlockCount l p) := ⟨(i.val - offset) / 2, hlt⟩
        let k := layerBlockStart p r.val
        have hk : k + 1 < l := layerBlockStart_add_one_lt hlt
        have hk_def : k = 2 * ((i.val - offset) / 2) + offset := by
          cases p <;> simp [k, r, offset]
        let a : Fin 2 := ⟨(i.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
        let b : Fin 2 := ⟨(j.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
        let s₀ := s ⟨k, by omega⟩
        let s₁ := s ⟨k + 1, hk⟩
        have h2 := congrFun (congrFun (rotYReal_mul_diagSign (theta r) s₀ s₁) a) b
        rw [diagSign_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at h2
        have ha_val : (![s₀, s₁] : Fin 2 → Bool) a = s i := by
          rcases Nat.mod_two_eq_zero_or_one (i.val - offset) with hm | hm
          · have ha0 : a = 0 := Fin.ext hm
            have hi0 : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [ha0, hi0, s₀]
          · have ha1 : a = 1 := Fin.ext hm
            have hi1 : i = ⟨k + 1, hk⟩ := Fin.ext (by dsimp only; omega)
            simp [ha1, hi1, s₁]
        have hb_val : (![s₀, s₁] : Fin 2 → Bool) b = s j := by
          rcases Nat.mod_two_eq_zero_or_one (j.val - offset) with hm | hm
          · have hb0 : b = 0 := Fin.ext hm
            have hj0 : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [hb0, hj0, s₀]
          · have hb1 : b = 1 := Fin.ext hm
            have hj1 : j = ⟨k + 1, hk⟩ := Fin.ext (by dsimp only; omega)
            simp [hb1, hj1, s₁]
        simpa [ha_val, hb_val, theta', k] using h2
      · simp only [hlt, ↓reduceDIte]
        by_cases hij : i = j <;> simp [hij]
    · simp [hsame]
  · simp only [h1, ↓reduceIte]
    by_cases hij : i = j <;> simp [hij]

/-- Commuting a diagonal sign matrix `diagSign s` through an entire sequence of `k` alternating
`R_y R_z` layers (`main.tex:370-375`). -/
theorem ryRzLayerProd_comm_diagSign {l k : ℕ} {p0 : Bool}
    (L : (r : Fin k) → RyRzLayerParams l (alternatingParity p0 r.val))
    (s : Fin l → Bool) :
    ∃ L' : (r : Fin k) → RyRzLayerParams l (alternatingParity p0 r.val),
      layerProd k (fun r ↦ ryRzLayerMat (L r)) * diagSign (R := ℂ) s =
        diagSign (R := ℂ) s * layerProd k (fun r ↦ ryRzLayerMat (L' r)) := by
  induction k with
  | zero =>
    exact ⟨fun r ↦ Fin.elim0 r, by simp⟩
  | succ k ih =>
    obtain ⟨L₁', h₁⟩ := ih (fun r ↦ L r.castSucc)
    have htop := ryRzLayerMat_mul_diagSign (L ⟨k, Nat.lt_succ_self k⟩) s
    let Ltop' : RyRzLayerParams l (alternatingParity p0 k) :=
      { theta := fun r ↦
          let pos := layerBlockStart (alternatingParity p0 k) r.val
          have hk : pos + 1 < l := layerBlockStart_add_one_lt r.isLt
          signVal (R := ℝ) (s ⟨pos, by omega⟩) * signVal (R := ℝ) (s ⟨pos + 1, hk⟩) *
            (L ⟨k, Nat.lt_succ_self k⟩).theta r
        phi := (L ⟨k, Nat.lt_succ_self k⟩).phi }
    let L' : (r : Fin (k + 1)) → RyRzLayerParams l (alternatingParity p0 r.val) :=
      fun r ↦ if hr : r.val = k then cast (by rw [hr]) Ltop' else L₁' ⟨r.val, by omega⟩
    refine ⟨L', ?_⟩
    rw [layerProd_succ, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, htop, Matrix.mul_assoc,
      layerProd_succ]
    congr 1
    congr 1
    · simp [L', Ltop']
    · congr 1
      funext r
      have hne : r.val ≠ k := ne_of_lt r.isLt
      simp only [Fin.val_castSucc, L', hne, ↓reduceDIte, Fin.eta]

/-- Real version: commuting a diagonal sign matrix `diagSign s` through an entire sequence of `k`
alternating real `R_y` layers (`main.tex:370-375`). -/
theorem ryLayerProdReal_comm_diagSign {l k : ℕ} {p0 : Bool}
    (theta : (r : Fin k) → Fin (layerBlockCount l (alternatingParity p0 r.val)) → ℝ)
    (s : Fin l → Bool) :
    ∃ theta' : (r : Fin k) → Fin (layerBlockCount l (alternatingParity p0 r.val)) → ℝ,
      layerProd k (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta r)) *
          diagSign (R := ℝ) s =
        diagSign (R := ℝ) s *
          layerProd k (fun r ↦ ryLayerMatReal (alternatingParity p0 r.val) (theta' r)) := by
  induction k with
  | zero =>
    exact ⟨fun r ↦ Fin.elim0 r, by simp⟩
  | succ k ih =>
    obtain ⟨θ₁', h₁⟩ := ih (fun r ↦ theta r.castSucc)
    have htop := ryLayerMatReal_mul_diagSign (alternatingParity p0 k)
      (theta ⟨k, Nat.lt_succ_self k⟩) s
    dsimp only at htop
    let θtop' : Fin (layerBlockCount l (alternatingParity p0 k)) → ℝ := fun r ↦
      let pos := layerBlockStart (alternatingParity p0 k) r.val
      have hk : pos + 1 < l := layerBlockStart_add_one_lt r.isLt
      signVal (R := ℝ) (s ⟨pos, by omega⟩) * signVal (R := ℝ) (s ⟨pos + 1, hk⟩) *
        theta ⟨k, Nat.lt_succ_self k⟩ r
    let theta' : (r : Fin (k + 1)) →
        Fin (layerBlockCount l (alternatingParity p0 r.val)) → ℝ :=
      fun r ↦ if hr : r.val = k then cast (by rw [hr]) θtop' else θ₁' ⟨r.val, by omega⟩
    refine ⟨theta', ?_⟩
    rw [layerProd_succ, Matrix.mul_assoc]
    simp only [Fin.val_castSucc]
    rw [h₁, ← Matrix.mul_assoc, htop, Matrix.mul_assoc, layerProd_succ]
    congr 1
    congr 1
    · simp [theta', θtop']
    · congr 1
      funext r
      have hne : r.val ≠ k := ne_of_lt r.isLt
      simp only [Fin.val_castSucc, theta', hne, ↓reduceDIte, Fin.eta]

/-! ### Analytical Toffoli trade-off optimization and `√2` speedup (`main.tex:342-347, 390`) -/

/-- AM–GM lower bound on the complex single-layer QROAM + rotation Toffoli cost (`main.tex:346`):
`√(4 b l) ≤ l / (2 Λ) + 2 b Λ` for `l, b, Λ > 0`. -/
theorem layerToffoliComplex_ge {l b Λ : ℝ} (hl : 0 < l) (hb : 0 < b) (hΛ : 0 < Λ) :
    Real.sqrt (4 * b * l) ≤ layerToffoliComplex l b Λ := by
  rw [layerToffoliComplex_eq]
  have hsq : 0 ≤ (Real.sqrt (l / (2 * Λ)) - Real.sqrt (2 * b * Λ)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (l / (2 * Λ)) ^ 2 = l / (2 * Λ) := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (2 * b * Λ) ^ 2 = 2 * b * Λ := Real.sq_sqrt (by positivity)
  have hprod : 2 * (Real.sqrt (l / (2 * Λ)) * Real.sqrt (2 * b * Λ)) = Real.sqrt (4 * b * l) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : l / (2 * Λ) * (2 * b * Λ) = b * l := by field_simp
    rw [hmul]
    symm
    have h4 : (4 * b * l : ℝ) = 2 ^ 2 * (b * l) := by ring
    rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [hsq, h1, h2, hprod]

/-- The complex single-layer optimum `√(4 b l)` is attained at `Λ = √(l / (4 b))`
(`main.tex:346`). -/
theorem layerToffoliComplex_min_attained {l b : ℝ} (hl : 0 < l) (hb : 0 < b) :
    layerToffoliComplex l b (Real.sqrt (l / (4 * b))) = Real.sqrt (4 * b * l) := by
  rw [layerToffoliComplex_eq]
  set Λ := Real.sqrt (l / (4 * b))
  have hΛ : 0 < Λ := Real.sqrt_pos.mpr (by positivity)
  have hΛ2 : Λ ^ 2 = l / (4 * b) := Real.sq_sqrt (by positivity)
  have hLHS_pos : 0 ≤ l / (2 * Λ) + 2 * b * Λ := by positivity
  have hsq_eq : (l / (2 * Λ) + 2 * b * Λ) ^ 2 = 4 * b * l := by
    have hΛne : Λ ≠ 0 := ne_of_gt hΛ
    have h1 : (l / (2 * Λ)) ^ 2 = b * l := by
      rw [div_pow, mul_pow, hΛ2]; field_simp; ring
    have h2 : 2 * (l / (2 * Λ)) * (2 * b * Λ) = 2 * b * l := by field_simp
    have h3 : (2 * b * Λ) ^ 2 = b * l := by
      rw [mul_pow, hΛ2]; field_simp; ring
    calc
      (l / (2 * Λ) + 2 * b * Λ) ^ 2
      _ = (l / (2 * Λ)) ^ 2 + 2 * (l / (2 * Λ)) * (2 * b * Λ) + (2 * b * Λ) ^ 2 := by ring
      _ = b * l + 2 * b * l + b * l := by rw [h1, h2, h3]
      _ = 4 * b * l := by ring
  rw [← hsq_eq, Real.sqrt_sq hLHS_pos]

/-- AM–GM lower bound on the real single-layer QROAM + rotation Toffoli cost (`main.tex:347`):
`√(2 b l) ≤ l / (2 Λ) + b Λ` for `l, b, Λ > 0`. -/
theorem layerToffoliReal_ge {l b Λ : ℝ} (hl : 0 < l) (hb : 0 < b) (hΛ : 0 < Λ) :
    Real.sqrt (2 * b * l) ≤ layerToffoliReal l b Λ := by
  rw [layerToffoliReal_eq]
  have hsq : 0 ≤ (Real.sqrt (l / (2 * Λ)) - Real.sqrt (b * Λ)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (l / (2 * Λ)) ^ 2 = l / (2 * Λ) := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (b * Λ) ^ 2 = b * Λ := Real.sq_sqrt (by positivity)
  have hprod : 2 * (Real.sqrt (l / (2 * Λ)) * Real.sqrt (b * Λ)) = Real.sqrt (2 * b * l) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : l / (2 * Λ) * (b * Λ) = b * l / 2 := by field_simp
    rw [hmul]
    symm
    have h2' : (2 * b * l : ℝ) = 2 ^ 2 * (b * l / 2) := by ring
    rw [h2', Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [hsq, h1, h2, hprod]

/-- The real single-layer optimum `√(2 b l)` is attained at `Λ = √(l / (2 b))`
(`main.tex:347`). -/
theorem layerToffoliReal_min_attained {l b : ℝ} (hl : 0 < l) (hb : 0 < b) :
    layerToffoliReal l b (Real.sqrt (l / (2 * b))) = Real.sqrt (2 * b * l) := by
  rw [layerToffoliReal_eq]
  set Λ := Real.sqrt (l / (2 * b))
  have hΛ : 0 < Λ := Real.sqrt_pos.mpr (by positivity)
  have hΛ2 : Λ ^ 2 = l / (2 * b) := Real.sq_sqrt (by positivity)
  have hLHS_pos : 0 ≤ l / (2 * Λ) + b * Λ := by positivity
  have hsq_eq : (l / (2 * Λ) + b * Λ) ^ 2 = 2 * b * l := by
    have hΛne : Λ ≠ 0 := ne_of_gt hΛ
    have h1 : (l / (2 * Λ)) ^ 2 = b * l / 2 := by
      rw [div_pow, mul_pow, hΛ2]; field_simp
    have h2 : 2 * (l / (2 * Λ)) * (b * Λ) = b * l := by field_simp
    have h3 : (b * Λ) ^ 2 = b * l / 2 := by
      rw [mul_pow, hΛ2]; field_simp
    calc
      (l / (2 * Λ) + b * Λ) ^ 2
      _ = (l / (2 * Λ)) ^ 2 + 2 * (l / (2 * Λ)) * (b * Λ) + (b * Λ) ^ 2 := by ring
      _ = b * l / 2 + b * l + b * l / 2 := by rw [h1, h2, h3]
      _ = 2 * b * l := by ring
  rw [← hsq_eq, Real.sqrt_sq hLHS_pos]

/-- **Factor-`√2` real-unitary synthesis speedup** (`main.tex:57, 172, 181, 346-347, 390`):
the ratio of optimal single-layer complex Toffoli cost to real Toffoli cost is exactly `√2`. -/
theorem real_unitary_synthesis_speedup_sqrt_two {l b : ℝ} (hl : 0 < l) (hb : 0 < b) :
    Real.sqrt (4 * b * l) / Real.sqrt (2 * b * l) = Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt (2 * b * l) := Real.sqrt_pos.mpr (by positivity)
  rw [div_eq_iff (ne_of_gt hpos), ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- The overall real unitary synthesis Toffoli bound (`main.tex:384`) never exceeds the complex
bound (`main.tex:380`). -/
theorem totalToffoliReal_le_complex (l b Λ Λ' : ℕ) :
    totalToffoliReal l b Λ Λ' ≤ totalToffoliComplex l b Λ Λ' := by
  rw [totalToffoliReal_eq, totalToffoliComplex_eq]
  have hb : b * Λ ≤ 2 * b * Λ := Nat.mul_le_mul_right Λ (by omega)
  have h1 : l * (Nat.ceil ((l : ℝ) / (2 * Λ)) + b * Λ) ≤
      (l + 1) * (Nat.ceil ((l : ℝ) / (2 * Λ)) + 2 * b * Λ) :=
    Nat.mul_le_mul (Nat.le_succ l) (Nat.add_le_add_left hb _)
  omega

/-! ### Appendix A: Measurement-based uncomputation (`main.tex:649-663`) -/

/-- Single-qubit `X`-eigenstate `|+⟩ = (|0⟩ + |1⟩) / √2` (`main.tex:655`). -/
noncomputable def ketPlus : Fin 2 → ℂ :=
  ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]

/-- Single-qubit `X`-eigenstate `|-⟩ = (|0⟩ - |1⟩) / √2` (`main.tex:655`). -/
noncomputable def ketMinus : Fin 2 → ℂ :=
  ![1 / (Real.sqrt 2 : ℂ), -(1 / (Real.sqrt 2 : ℂ))]

/-- Computational basis expansion `|0⟩ = (|+⟩ + |-⟩) / √2` (`main.tex:655`). -/
theorem computational_basis_x_expansion_zero :
    (![1, 0] : Fin 2 → ℂ) = (1 / (Real.sqrt 2 : ℂ)) • (ketPlus + ketMinus) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i
  fin_cases i <;> simp only [ketPlus, ketMinus, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  · field_simp
    rw [hsq]
    ring
  · ring

/-- Computational basis expansion `|1⟩ = (|+⟩ - |-⟩) / √2` (`main.tex:655`). -/
theorem computational_basis_x_expansion_one :
    (![0, 1] : Fin 2 → ℂ) = (1 / (Real.sqrt 2 : ℂ)) • (ketPlus - ketMinus) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i
  fin_cases i <;> simp only [ketPlus, ketMinus, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  · ring
  · field_simp
    rw [hsq]
    ring

/-- Phase factor `(-1)^{⟨x, y⟩}` where `⟨x, y⟩ = |{j : x j ∧ y j}|` for bitstrings
`x, y : Fin m → Bool`. -/
def bitParitySign {m : ℕ} (x y : Fin m → Bool) : ℂ :=
  ∏ j : Fin m, if x j && y j then (-1 : ℂ) else 1

theorem bitParitySign_eq_pow {m : ℕ} (x y : Fin m → Bool) :
    bitParitySign x y = (-1 : ℂ) ^ (Finset.univ.filter (fun j : Fin m ↦ x j && y j)).card := by
  rw [bitParitySign, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

theorem bitParitySign_eq_signVal_sum {m : ℕ} (x y : Fin m → Bool) :
    bitParitySign x y = (-1 : ℂ) ^ (∑ j : Fin m with x j, if y j then 1 else 0) := by
  rw [bitParitySign_eq_pow]
  congr 1
  rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
  refine congrArg Finset.card ?_
  ext j
  simp [Bool.and_eq_true]

/-- `m`-qubit `X`-basis state `|x⟩_X = 2^{-m/2} ∑_y (-1)^{⟨x, y⟩} |y⟩` (`main.tex:657`). -/
noncomputable def xBasisVec (m : ℕ) (x : Fin m → Bool) : (Fin m → Bool) → ℂ :=
  fun y ↦ (1 / (Real.sqrt 2 : ℂ) ^ m) * bitParitySign x y

/-- The `m`-qubit `X`-basis states are orthonormal in `EuclideanSpace ℂ (Fin m → Bool)`. -/
theorem xBasisVec_orthonormal (m : ℕ) :
    Orthonormal ℂ (fun x : Fin m → Bool ↦ WithLp.toLp 2 (xBasisVec m x)) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hconj : star (1 / (Real.sqrt 2 : ℂ) ^ m) * (1 / (Real.sqrt 2 : ℂ) ^ m) =
      1 / (2 : ℂ) ^ m := by
    simp only [Complex.star_def, map_div₀, map_one, map_pow, Complex.conj_ofReal]
    rw [div_mul_div_comm, one_mul, ← mul_pow, hsq]
  rw [orthonormal_iff_ite]
  intro x₁ x₂
  simp only [PiLp.inner_apply, RCLike.inner_apply, xBasisVec, map_mul]
  have hfactor : ∑ y : Fin m → Bool,
      ((1 / (Real.sqrt 2 : ℂ) ^ m) * bitParitySign x₂ y) *
        ((starRingEnd ℂ) (1 / (Real.sqrt 2 : ℂ) ^ m) * (starRingEnd ℂ) (bitParitySign x₁ y)) =
      (1 / (2 : ℂ) ^ m) *
        ∑ y : Fin m → Bool, (bitParitySign x₂ y * (starRingEnd ℂ) (bitParitySign x₁ y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hconj' : (starRingEnd ℂ) (1 / (Real.sqrt 2 : ℂ) ^ m) * (1 / (Real.sqrt 2 : ℂ) ^ m) =
        1 / (2 : ℂ) ^ m := hconj
    calc
      (1 / (Real.sqrt 2 : ℂ) ^ m) * bitParitySign x₂ y *
          ((starRingEnd ℂ) (1 / (Real.sqrt 2 : ℂ) ^ m) * (starRingEnd ℂ) (bitParitySign x₁ y))
      _ = ((starRingEnd ℂ) (1 / (Real.sqrt 2 : ℂ) ^ m) * (1 / (Real.sqrt 2 : ℂ) ^ m)) *
          (bitParitySign x₂ y * (starRingEnd ℂ) (bitParitySign x₁ y)) := by ring
      _ = (1 / (2 : ℂ) ^ m) * (bitParitySign x₂ y * (starRingEnd ℂ) (bitParitySign x₁ y)) := by
          rw [hconj']
  rw [hfactor]
  have hsum_prod :
      ∑ y : Fin m → Bool, (bitParitySign x₂ y * (starRingEnd ℂ) (bitParitySign x₁ y)) =
        ∏ j : Fin m, ∑ b : Bool,
          (if x₂ j && b then (-1 : ℂ) else 1) * (if x₁ j && b then (-1 : ℂ) else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [bitParitySign, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases x₁ j <;> cases y j <;> simp
  rw [hsum_prod]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [↓reduceIte]
    have hterm : ∀ j : Fin m,
        ∑ b : Bool, (if x₁ j && b then (-1 : ℂ) else 1) *
          (if x₁ j && b then (-1 : ℂ) else 1) = 2 := by
      intro j
      cases x₁ j <;> simp
      norm_num
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0)
    field_simp
  · simp only [hx, ↓reduceIte]
    have hex : ∃ j : Fin m, x₁ j ≠ x₂ j := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hzero :
        ∑ b : Bool, (if x₂ j₀ && b then (-1 : ℂ) else 1) *
          (if x₁ j₀ && b then (-1 : ℂ) else 1) = 0 := by
      cases hx1 : x₁ j₀ <;> cases hx2 : x₂ j₀
      · exact absurd (hx1.trans hx2.symm) hj₀
      · simp
      · simp
      · exact absurd (hx1.trans hx2.symm) hj₀
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, mul_zero]

/-- **Appendix A: Measurement-based uncomputation (multi-qubit)** (`main.tex:654-658`):
for any state `|Ψ⟩ = ∑_k a_k |k⟩ |f(k)⟩_a` on system `K` and `m`-qubit ancilla `Fin m → Bool`,
projecting the ancilla register onto the `X`-basis outcome `|x⟩_X` yields
`2^{-m/2} ∑_k (-1)^{∑_{j : x_j = 1} f_j(k)} a_k |k⟩`, with outcome probability
`2^{-m} ∑_k ‖a_k‖²` (uniform `2^{-m}` for normalized states). -/
theorem measurement_based_uncomputation_multi_qubit {K : Type*} [Fintype K]
    {m : ℕ} (a : K → ℂ) (f : K → Fin m → Bool) (x : Fin m → Bool) :
    let psi : K × (Fin m → Bool) → ℂ := fun p ↦ if p.2 = f p.1 then a p.1 else 0
    let proj : K → ℂ := fun k ↦ ∑ y : Fin m → Bool, star (xBasisVec m x y) * psi (k, y)
    let postState : K → ℂ := fun k ↦
      (-1 : ℂ) ^ (∑ j : Fin m with x j, if f k j then 1 else 0) * a k
    (∀ k : K, proj k = (1 / (Real.sqrt 2 : ℂ) ^ m) * postState k) ∧
    (∑ k : K, ‖proj k‖ ^ 2 = (1 / (2 : ℝ) ^ m) * ∑ k : K, ‖a k‖ ^ 2) := by
  intro psi proj postState
  have hproj : ∀ k : K, proj k = (1 / (Real.sqrt 2 : ℂ) ^ m) * postState k := by
    intro k
    simp only [proj, psi]
    rw [Finset.sum_eq_single (f k)]
    · simp only [↓reduceIte, xBasisVec, Complex.star_def, map_mul, map_div₀, map_one, map_pow,
        Complex.conj_ofReal]
      have hreal : (starRingEnd ℂ) (bitParitySign x (f k)) = bitParitySign x (f k) := by
        rw [bitParitySign_eq_pow]
        simp
      rw [hreal, bitParitySign_eq_signVal_sum, mul_assoc]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ (f k)) h
  refine ⟨hproj, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hproj k, norm_mul, mul_pow]
  have hsign : ‖postState k‖ = ‖a k‖ := by
    simp only [postState, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hcoeff : ‖(1 : ℂ) / (Real.sqrt 2 : ℂ) ^ m‖ ^ 2 = 1 / (2 : ℝ) ^ m := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, ← pow_mul, mul_comm m 2,
      pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsign, hcoeff]

/-- Single-qubit specialization of measurement-based uncomputation (`main.tex:656`):
measuring `|+⟩` (`x 0 = false`) yields `a k`, while measuring `|-⟩` (`x 0 = true`) yields
`(-1)^{f(k)} a k`. -/
theorem measurement_based_uncomputation_single_qubit {K : Type*}
    (a : K → ℂ) (f : K → Bool) (outcomeMinus : Bool) :
    let psi : K × (Fin 1 → Bool) → ℂ := fun p ↦ if p.2 = (fun _ ↦ f p.1) then a p.1 else 0
    let proj : K → ℂ := fun k ↦
      ∑ y : Fin 1 → Bool, star (xBasisVec 1 (fun _ ↦ outcomeMinus) y) * psi (k, y)
    ∀ k : K, proj k = (1 / (Real.sqrt 2 : ℂ)) *
      (if outcomeMinus then (if f k then -a k else a k) else a k) := by
  intro psi proj k
  simp only [proj, psi]
  rw [Finset.sum_eq_single (fun _ ↦ f k)]
  · simp only [↓reduceIte, xBasisVec, pow_one, Complex.star_def, map_mul, map_div₀, map_one,
      Complex.conj_ofReal]
    have hreal : (starRingEnd ℂ) (bitParitySign (fun _ : Fin 1 ↦ outcomeMinus) (fun _ ↦ f k)) =
        bitParitySign (fun _ : Fin 1 ↦ outcomeMinus) (fun _ ↦ f k) := by
      rw [bitParitySign_eq_pow]; simp
    rw [hreal, bitParitySign, Fin.prod_univ_one, mul_assoc]
    cases outcomeMinus <;> cases f k <;> simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 3: Permutation circuit up to sign flips (`main.tex:470-478`, `fig:permutation`) -/

/-- **Permutation circuit up to measurement-determined sign flips** (`main.tex:470-478`,
`fig:permutation`): given any permutation `P` on `v`-qubit basis states `Fin v → Bool`, applying
QROAM (`|k⟩|0⟩ ↦ |k⟩|P k⟩`), swapping system and ancilla (`|k⟩|P k⟩ ↦ |P k⟩|k⟩`), and measuring
the ancilla in the `X`-basis with outcome `x` produces (up to the `2^{-v/2}` normalization factor)
the exact state `j ↦ (-1)^{⟨x, P⁻¹ j⟩} a (P⁻¹ j) = (D_x * (P⁻¹).permMatrix) *ᵥ a`. -/
theorem permutation_circuit_up_to_signs {v : ℕ}
    (P : Equiv.Perm (Fin v → Bool)) (a : (Fin v → Bool) → ℂ) (x : Fin v → Bool) :
    let afterQroamSwap : (Fin v → Bool) × (Fin v → Bool) → ℂ :=
      fun p ↦ if p.2 = P⁻¹ p.1 then a (P⁻¹ p.1) else 0
    let proj : (Fin v → Bool) → ℂ :=
      fun j ↦ ∑ y : Fin v → Bool, star (xBasisVec v x y) * afterQroamSwap (j, y)
    let signFn : (Fin v → Bool) → ℂ :=
      fun j ↦ (-1 : ℂ) ^ (∑ r : Fin v with x r, if P⁻¹ j r then 1 else 0)
    (∀ j : Fin v → Bool,
      proj j = (1 / (Real.sqrt 2 : ℂ) ^ v) *
        ((Matrix.diagonal signFn * (P⁻¹).permMatrix ℂ) *ᵥ a) j) ∧
    (∑ j : Fin v → Bool, ‖proj j‖ ^ 2 = (1 / (2 : ℝ) ^ v) * ∑ k : Fin v → Bool, ‖a k‖ ^ 2) := by
  intro afterQroamSwap proj signFn
  have hmain := measurement_based_uncomputation_multi_qubit (fun j ↦ a (P⁻¹ j)) (fun j ↦ P⁻¹ j) x
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hj := hmain.1 j
    dsimp only at hj
    dsimp only [proj, afterQroamSwap]
    rw [hj]
    congr 1
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.permMatrix_mulVec]
    rfl
  · rw [hmain.2]
    congr 1
    exact Equiv.sum_comp P⁻¹ (fun k ↦ ‖a k‖ ^ 2)

end Papers.arxiv_2605_28489
