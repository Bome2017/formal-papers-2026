module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "Exact
   certification of a positive-order Rényi additivity violation for an explicit channel pair",
   arXiv:2608.17376, https://arxiv.org/abs/2608.17376. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17376.Channels

/-!
# Exact Eigenvalue Floor and Cap Certificates (`arXiv:2608.17376`, Sections 3 and 4)

This module certifies the eight exact positive semidefiniteness inequalities of Section 3
(`main.tex:267-274`) for both CHLMW Choi matrices `choiR` and `choiSbar`, deduces
**Proposition 4** (`prop:floorcap`, `main.tex:279-289`: every output eigenvalue of `𝒩_R(ρ)` and
`𝒩_{S̄}(ρ)` lies in `[301/100000, 2/3]`), and proves the single-channel minimum output Rényi
entropy lower bound `S_p^{min}(𝒩_T) ≥ ln A(p) / (1 - p)` (`eq:A`, `eq:Smin-lower`,
`main.tex:347-359`).

## Proof Method

Because `J_T = (M_T^{-1/2} ⊗ I_B) P_T (M_T^{-1/2} ⊗ I_B)` and partial transpose on `B` commutes
with congruence by `M_T^{-1/2} ⊗ I_B`, choosing `Q_T = (M_T^{-1/2} ⊗ I_B) Q̃_T (M_T^{-1/2} ⊗ I_B)`
reduces all four `choiR` PSD inequalities to exact `12 × 12` Hermitian matrices over `ℤ[ω]` with
zero square roots. Each is certified by an explicit sparse `ℤ[ω]` Cholesky factor `U` together
with a strictly diagonally dominant residual `L² H - D (Uᴴ U)`, verified in the Lean kernel by
`decide`. The four corresponding inequalities for `choiSbar` then follow immediately via the exact
real-orthogonal equivalence `choiSbar = (symUA ⊗ₖ symUB) * choiR * (symUA ⊗ₖ symUB)ᴴ`.
-/

public section

namespace Papers.arxiv_2608_17376

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

section FastPSDChecker

/-- Bijection between `Fin 4 × Fin 3` and `Fin 12` given by `(a, b) ↦ 3a + b`. -/
def fin12Equiv : Fin 4 × Fin 3 ≃ Fin 12 where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩)
  left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
    ext <;> dsimp <;> omega
  right_inv := fun ⟨k, hk⟩ ↦ by
    ext; dsimp; omega

/-- Build a Hermitian `12 × 12` matrix over `ℤ[ω]` from its upper triangle `i ≤ j`. -/
def hermOfUpper (f : Fin 12 → Fin 12 → ZOmega) (i j : Fin 12) : ZOmega :=
  if i.val ≤ j.val then f i j else (f j i).conj

/-- Partial transpose on `Fin 12` (corresponding to `Fin 4 × Fin 3` via `fin12Equiv`). -/
def pt12 (Q : Fin 12 → Fin 12 → ZOmega) (i j : Fin 12) : ZOmega :=
  let a := i.val / 3
  let b := i.val % 3
  let a' := j.val / 3
  let b' := j.val % 3
  Q ⟨3 * a + b', by omega⟩ ⟨3 * a' + b, by omega⟩

/-- Fast integer scalar multiplication in `ℤ[ω]`. -/
def zScale (k : ℤ) (x : ZOmega) : ZOmega :=
  ⟨k * x.rePart, k * x.omPart⟩

/-- Fast `(i, j)` entry of `Uᴴ * U` over `ℤ[ω]` via `Fin.foldl`. -/
def gramEntry12 (U : Fin 12 → Fin 12 → ZOmega) (i j : Fin 12) : ZOmega :=
  Fin.foldl 12 (fun acc k ↦ ZOmega.add acc (ZOmega.mul (U k i).conj (U k j))) ZOmega.zero

/-- Residual entry `lScale² • H i j - hDen • (Uᴴ * U) i j`. -/
def resEntry12 (H U : Fin 12 → Fin 12 → ZOmega) (hDen lScale : ℤ) (i j : Fin 12) : ZOmega :=
  ZOmega.sub (zScale (lScale * lScale) (H i j)) (zScale hDen (gramEntry12 U i j))

/-- Computable exact Hermitian + sparse Cauchy-Schwarz diagonal-dominance predicate on
`resEntry12`: checks `R` is Hermitian with real nonnegative diagonal and
`nnz_i * ∑_{j ≠ i} |R_{ij}|² ≤ R_{ii}²` for every row `i`. -/
abbrev checkResDD12 (H U : Fin 12 → Fin 12 → ZOmega) (hDen lScale : ℤ) : Prop :=
  (∀ i j : Fin 12, resEntry12 H U hDen lScale j i = (resEntry12 H U hDen lScale i j).conj) ∧
  (∀ i : Fin 12, (resEntry12 H U hDen lScale i i).omPart = 0) ∧
  (∀ i : Fin 12, 0 ≤ (resEntry12 H U hDen lScale i i).rePart) ∧
  (∀ i : Fin 12,
    (Fin.foldl 12
      (fun acc j ↦ acc +
        if j ≠ i ∧ resEntry12 H U hDen lScale i j ≠ ZOmega.zero then (1 : ℤ) else 0) 0) *
    (Fin.foldl 12
      (fun acc j ↦ acc + if j = i then (0 : ℤ) else (resEntry12 H U hDen lScale i j).normSq) 0) ≤
      (resEntry12 H U hDen lScale i i).rePart * (resEntry12 H U hDen lScale i i).rePart)

private theorem fin_foldl_add_eq_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    Fin.foldl n (fun acc k ↦ acc + f k) 0 = ∑ k : Fin n, f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]

private theorem zScale_eq_intCast_mul (k : ℤ) (x : ZOmega) :
    zScale k x = (k : ZOmega) * x := by
  cases x with | mk a b =>
  apply ZOmega.ext
  · change k * a = k * a - 0 * b; ring
  · change k * b = k * b + 0 * a - 0 * b; ring

private theorem gramEntry12_eq_sum (U : Fin 12 → Fin 12 → ZOmega) (i j : Fin 12) :
    gramEntry12 U i j = ∑ k : Fin 12, star (U k i) * U k j :=
  fin_foldl_add_eq_sum 12 (fun k ↦ star (U k i) * U k j)

private theorem isHermitian_dotProduct_im_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  have hstar : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    calc
      star (star v ⬝ᵥ (M *ᵥ v))
        = (Mᴴ *ᵥ v) ⬝ᵥ star v := by
            simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum,
              star_mul', Pi.star_apply, star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
            ring
      _ = star v ⬝ᵥ (M *ᵥ v) := by rw [hM.eq, dotProduct_comm]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private theorem sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  have h0 : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have hexp :
      ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
        2 * ((s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 - (∑ a ∈ s, f a) ^ 2) := by
    have h1 :
        ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
          (∑ a ∈ s, ∑ _b ∈ s, (f a) ^ 2) - 2 * (∑ a ∈ s, ∑ b ∈ s, f a * f b) +
            (∑ _a ∈ s, ∑ b ∈ s, (f b) ^ 2) := by
      have hsub : ∀ a b, (f a - f b) ^ 2 = (f a) ^ 2 - 2 * (f a * f b) + (f b) ^ 2 :=
        fun a b ↦ by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1]
    have hA : ∑ a ∈ s, ∑ _b ∈ s, (f a) ^ 2 = (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hB : ∑ _a ∈ s, ∑ b ∈ s, (f b) ^ 2 = (s.card : ℝ) * ∑ b ∈ s, (f b) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    have hC : ∑ a ∈ s, ∑ b ∈ s, f a * f b = (∑ a ∈ s, f a) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hA, hB, hC]
    ring
  linarith

/-- A Hermitian `12 × 12` matrix `R` over `ℤ[ω]` with nonnegative real diagonal satisfying the
sparse Cauchy-Schwarz diagonal-dominance inequality maps to a positive semidefinite complex
matrix. -/
private theorem posSemidef_of_zomega_dd (R : Fin 12 → Fin 12 → ZOmega)
    (hHerm : ∀ i j, R j i = (R i j).conj)
    (hDiag : ∀ i, (R i i).omPart = 0)
    (hDiagNN : ∀ i, 0 ≤ (R i i).rePart)
    (hDD : ∀ i,
      (∑ j : Fin 12, if j ≠ i ∧ R i j ≠ ZOmega.zero then (1 : ℤ) else 0) *
      (∑ j : Fin 12, if j = i then (0 : ℤ) else (R i j).normSq) ≤
        (R i i).rePart * (R i i).rePart) :
    (ZOmega.toComplexHom.mapMatrix (Matrix.of R)).PosSemidef := by
  set M : Matrix (Fin 12) (Fin 12) ℂ := ZOmega.toComplexHom.mapMatrix (Matrix.of R)
  have hMH : M.IsHermitian := by
    ext i j
    simp only [M, Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, ← ZOmega.toComplexHom_star]
    exact congrArg ZOmega.toComplexHom (hHerm j i).symm
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hMH, fun v ↦ ?_⟩
  rw [Complex.le_def]
  refine ⟨?_, ?_⟩
  · -- Nonnegative real part by Gershgorin / AM-GM pairing
    let r : Fin 12 → Fin 12 → ℝ := fun i j ↦ if j = i then 0 else ‖M i j‖
    have hr_nonneg : ∀ i j, 0 ≤ r i j := by
      intro i j; dsimp only [r]; split_ifs <;> positivity
    have hr_symm : ∀ i j, r j i = r i j := by
      intro i j
      dsimp only [r]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp only [h, h', ↓reduceIte]
        have hst : M j i = star (M i j) := by
          have h1 := congrFun (congrFun hMH.eq j) i
          simpa only [Matrix.conjTranspose_apply] using h1.symm
        rw [hst, norm_star]
    have hnorm_le : ∀ i j, j ≠ i → ‖M i j‖ ≤ r i j := by
      intro i j hji
      simp [r, hji]
    have hdiag_val : ∀ i, (M i i) = ((R i i).rePart : ℂ) := by
      intro i
      rw [show M i i = ZOmega.toComplexHom (R i i) from rfl, ZOmega.toComplexHom_apply, hDiag i]
      simp
    have hquad_re :
        (star v ⬝ᵥ (M *ᵥ v)).re =
          (∑ i : Fin 12, ((R i i).rePart : ℝ) * ‖v i‖ ^ 2) +
            ∑ i : Fin 12, ∑ j : Fin 12,
              if j = i then (0 : ℝ) else (star (v i) * M i j * v j).re := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      have hsplit :
          ∑ j : Fin 12, (star (v i) * (M i j * v j)).re =
            (star (v i) * (M i i * v i)).re +
              ∑ j : Fin 12, if j = i then (0 : ℝ) else (star (v i) * M i j * v j).re := by
        have h1 :
            ∑ j : Fin 12, (star (v i) * (M i j * v j)).re =
              ∑ j : Fin 12, ((if j = i then (star (v i) * (M i i * v i)).re else 0) +
                (if j = i then (0 : ℝ) else (star (v i) * M i j * v j).re)) := by
          refine sum_congr rfl fun j _ ↦ ?_
          split_ifs with h
          · subst h; ring
          · rw [zero_add, mul_assoc]
        rw [h1, Finset.sum_add_distrib]
        congr 1
        simp
      rw [hsplit]
      congr 1
      rw [hdiag_val i]
      have hv : star (v i) * (((R i i).rePart : ℂ) * v i) =
          (((R i i).rePart : ℝ) * ‖v i‖ ^ 2 : ℝ) := by
        have hmul : v i * star (v i) = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          star (v i) * (((R i i).rePart : ℂ) * v i)
            = ((R i i).rePart : ℂ) * (v i * star (v i)) := by ring
          _ = ((R i i).rePart : ℂ) * ((‖v i‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
          _ = (((R i i).rePart : ℝ) * ‖v i‖ ^ 2 : ℝ) := by push_cast; rfl
      rw [hv, Complex.ofReal_re]
    have hoff_bound :
        ∑ i : Fin 12, ∑ j : Fin 12,
            (-(if j = i then (0 : ℝ) else (star (v i) * M i j * v j).re)) ≤
          ∑ i : Fin 12, (∑ j : Fin 12, r i j) * ‖v i‖ ^ 2 := by
      calc
        ∑ i : Fin 12, ∑ j : Fin 12,
            (-(if j = i then (0 : ℝ) else (star (v i) * M i j * v j).re))
          ≤ ∑ i : Fin 12, ∑ j : Fin 12, r i j * (‖v i‖ * ‖v j‖) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              by_cases hji : j = i
              · simp [r, hji]
              · simp only [hji, ↓reduceIte]
                have habs : -(star (v i) * M i j * v j).re ≤ ‖star (v i) * M i j * v j‖ :=
                  (neg_le_abs _).trans (Complex.abs_re_le_norm _)
                have hnorm : ‖star (v i) * M i j * v j‖ = ‖M i j‖ * (‖v i‖ * ‖v j‖) := by
                  rw [norm_mul, norm_mul, norm_star]; ring
                rw [hnorm] at habs
                exact habs.trans (mul_le_mul_of_nonneg_right (hnorm_le i j hji) (by positivity))
        _ ≤ ∑ i : Fin 12, ∑ j : Fin 12, r i j * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (hr_nonneg i j)
              nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
        _ = ∑ i : Fin 12, (∑ j : Fin 12, r i j) * ‖v i‖ ^ 2 := by
              have hsplit :
                  ∑ i : Fin 12, ∑ j : Fin 12, r i j * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) =
                    (∑ i : Fin 12, ∑ j : Fin 12, r i j * ‖v i‖ ^ 2 / 2) +
                      (∑ i : Fin 12, ∑ j : Fin 12, r i j * ‖v j‖ ^ 2 / 2) := by
                rw [← Finset.sum_add_distrib]
                refine sum_congr rfl fun i _ ↦ ?_
                rw [← Finset.sum_add_distrib]
                refine sum_congr rfl fun j _ ↦ by ring
              rw [hsplit]
              have hsym :
                  ∑ i : Fin 12, ∑ j : Fin 12, r i j * ‖v j‖ ^ 2 / 2 =
                    ∑ i : Fin 12, ∑ j : Fin 12, r i j * ‖v i‖ ^ 2 / 2 := by
                rw [Finset.sum_comm]
                refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
                rw [hr_symm i j]
              rw [hsym, ← Finset.sum_add_distrib]
              refine sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib, Finset.sum_mul]
              refine sum_congr rfl fun j _ ↦ by ring
    have hdiag_dom :
        ∑ i : Fin 12, (∑ j : Fin 12, r i j) * ‖v i‖ ^ 2 ≤
          ∑ i : Fin 12, ((R i i).rePart : ℝ) * ‖v i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      set S : Finset (Fin 12) := Finset.univ.filter (fun j : Fin 12 ↦ j ≠ i ∧ R i j ≠ ZOmega.zero)
      have hsum_eq : ∑ j : Fin 12, r i j = ∑ j ∈ S, ‖M i j‖ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin 12 ↦ j ≠ i ∧ R i j ≠ ZOmega.zero)]
        have hzero :
            ∑ j ∈ Finset.univ.filter (fun j : Fin 12 ↦ ¬(j ≠ i ∧ R i j ≠ ZOmega.zero)), r i j =
              0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hj
          rcases hj with rfl | hrz
          · simp [r]
          · dsimp only [r]
            split_ifs
            · rfl
            · change ‖ZOmega.toComplexHom (R i j)‖ = 0
              have h0 : ZOmega.toComplexHom ZOmega.zero = 0 := map_zero ZOmega.toComplexHom
              rw [hrz, h0, norm_zero]
        rw [hzero, add_zero]
        refine sum_congr rfl fun j hj ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [r, hj.1]
      have hcard : (S.card : ℝ) =
          ((∑ j : Fin 12, if j ≠ i ∧ R i j ≠ ZOmega.zero then (1 : ℤ) else 0 : ℤ) : ℝ) := by
        have h1 : (S.card : ℤ) =
            ∑ j : Fin 12, if j ≠ i ∧ R i j ≠ ZOmega.zero then (1 : ℤ) else 0 := by
          rw [Finset.sum_boole]
        exact_mod_cast h1
      have hsq_sum : ∑ j ∈ S, ‖M i j‖ ^ 2 ≤
          ((∑ j : Fin 12, if j = i then (0 : ℤ) else (R i j).normSq : ℤ) : ℝ) := by
        push_cast
        have hle : ∑ j ∈ S, ‖M i j‖ ^ 2 ≤
            ∑ j : Fin 12, if j = i then (0 : ℝ) else ‖M i j‖ ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin 12 ↦ j ≠ i ∧ R i j ≠ ZOmega.zero)]
          have hS :
              ∑ j ∈ S, ‖M i j‖ ^ 2 =
                ∑ j ∈ S, if j = i then (0 : ℝ) else ‖M i j‖ ^ 2 := by
            refine sum_congr rfl fun j hj ↦ ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [hj.1]
          rw [hS]
          have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter
              (fun j : Fin 12 ↦ ¬(j ≠ i ∧ R i j ≠ ZOmega.zero)),
              if j = i then (0 : ℝ) else ‖M i j‖ ^ 2 :=
            Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
          linarith
        refine hle.trans (le_of_eq ?_)
        refine sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rfl
        · simpa only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply] using
            ZOmega.norm_sq_toComplexHom (R i j)
      have hcs := sq_sum_le_card_mul_sum_sq_real S (fun j ↦ ‖M i j‖)
      have hddR :
          ((∑ j : Fin 12, if j ≠ i ∧ R i j ≠ ZOmega.zero then (1 : ℤ) else 0 : ℤ) : ℝ) *
          ((∑ j : Fin 12, if j = i then (0 : ℤ) else (R i j).normSq : ℤ) : ℝ) ≤
            ((R i i).rePart : ℝ) * ((R i i).rePart : ℝ) := by
        exact_mod_cast hDD i
      have hsq_le : (∑ j : Fin 12, r i j) ^ 2 ≤ ((R i i).rePart : ℝ) ^ 2 := by
        rw [hsum_eq, pow_two ((R i i).rePart : ℝ)]
        calc
          (∑ j ∈ S, ‖M i j‖) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, ‖M i j‖ ^ 2 := hcs
          _ ≤ (S.card : ℝ) *
              ((∑ j : Fin 12, if j = i then (0 : ℤ) else (R i j).normSq : ℤ) : ℝ) :=
              mul_le_mul_of_nonneg_left hsq_sum (Nat.cast_nonneg _)
          _ = ((∑ j : Fin 12, if j ≠ i ∧ R i j ≠ ZOmega.zero then (1 : ℤ) else 0 : ℤ) : ℝ) *
              ((∑ j : Fin 12, if j = i then (0 : ℤ) else (R i j).normSq : ℤ) : ℝ) := by
              rw [hcard]
          _ ≤ ((R i i).rePart : ℝ) * ((R i i).rePart : ℝ) := hddR
      have hsum_nn : 0 ≤ ∑ j : Fin 12, r i j := Finset.sum_nonneg fun j _ ↦ hr_nonneg i j
      have hdiag_nn : 0 ≤ ((R i i).rePart : ℝ) := by exact_mod_cast hDiagNN i
      nlinarith
    rw [Complex.zero_re, hquad_re]
    have hneg :
        ∑ i : Fin 12, ∑ j : Fin 12,
            (-(if j = i then (0 : ℝ) else (star (v i) * M i j * v j).re)) =
          -(∑ i : Fin 12, ∑ j : Fin 12,
            if j = i then (0 : ℝ) else (star (v i) * M i j * v j).re) := by
      simp [Finset.sum_neg_distrib]
    linarith
  · rw [Complex.zero_im, isHermitian_dotProduct_im_zero hMH v]

/-- Master `ℤ[ω]` Cholesky + diagonal-dominance PSD certificate theorem: if
`checkResDD12 H U hDen lScale` holds with `0 < lScale` and `0 ≤ hDen`, then `H` maps to a positive
semidefinite complex matrix. -/
theorem posSemidef_of_checkResDD12 (H U : Fin 12 → Fin 12 → ZOmega) (hDen lScale : ℤ)
    (hl : 0 < lScale) (hd : 0 ≤ hDen) (hcheck : checkResDD12 H U hDen lScale) :
    (ZOmega.toComplexHom.mapMatrix (Matrix.of H)).PosSemidef := by
  obtain ⟨hHerm, hDiag, hDiagNN, hDD_fold⟩ := hcheck
  have hDD : ∀ i : Fin 12,
      (∑ j : Fin 12, if j ≠ i ∧ resEntry12 H U hDen lScale i j ≠ ZOmega.zero then (1 : ℤ) else 0) *
      (∑ j : Fin 12, if j = i then (0 : ℤ) else (resEntry12 H U hDen lScale i j).normSq) ≤
        (resEntry12 H U hDen lScale i i).rePart * (resEntry12 H U hDen lScale i i).rePart := by
    intro i
    have hf1 := fin_foldl_add_eq_sum 12 (fun j : Fin 12 ↦
      if j ≠ i ∧ resEntry12 H U hDen lScale i j ≠ ZOmega.zero then (1 : ℤ) else 0)
    have hf2 := fin_foldl_add_eq_sum 12 (fun j : Fin 12 ↦
      if j = i then (0 : ℤ) else (resEntry12 H U hDen lScale i j).normSq)
    rw [← hf1, ← hf2]
    exact hDD_fold i
  have hResPSD :
      (ZOmega.toComplexHom.mapMatrix (Matrix.of (resEntry12 H U hDen lScale))).PosSemidef :=
    posSemidef_of_zomega_dd (resEntry12 H U hDen lScale) hHerm hDiag hDiagNN hDD
  have hGramPSD :
      ((hDen : ℝ) • ((ZOmega.toComplexHom.mapMatrix (Matrix.of U))ᴴ *
        ZOmega.toComplexHom.mapMatrix (Matrix.of U))).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast hd)
  have hSumEq :
      ((lScale * lScale : ℤ) : ℝ) • (ZOmega.toComplexHom.mapMatrix (Matrix.of H)) =
        ((hDen : ℝ) • ((ZOmega.toComplexHom.mapMatrix (Matrix.of U))ᴴ *
          ZOmega.toComplexHom.mapMatrix (Matrix.of U))) +
        ZOmega.toComplexHom.mapMatrix (Matrix.of (resEntry12 H U hDen lScale)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      resEntry12, zScale_eq_intCast_mul, gramEntry12_eq_sum]
    have hsub : ZOmega.toComplexHom
        (ZOmega.sub (((lScale * lScale : ℤ) : ZOmega) * H i j)
          ((hDen : ZOmega) * ∑ k : Fin 12, star (U k i) * U k j)) =
        ((lScale * lScale : ℤ) : ℂ) * ZOmega.toComplexHom (H i j) -
        (hDen : ℂ) * ∑ k : Fin 12, star (ZOmega.toComplexHom (U k i)) *
          ZOmega.toComplexHom (U k j) := by
      have hz : ∀ x y : ZOmega, ZOmega.sub x y = x - y := fun _ _ ↦ rfl
      rw [hz, map_sub, map_mul, map_mul, map_intCast, map_intCast, map_sum]
      congr 2
      refine sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, ZOmega.toComplexHom_star]
    rw [hsub]
    push_cast
    ring
  have hScaledPSD :
      (((lScale * lScale : ℤ) : ℝ) •
        (ZOmega.toComplexHom.mapMatrix (Matrix.of H))).PosSemidef := by
    rw [hSumEq]
    exact hGramPSD.add hResPSD
  have hl2pos : (0 : ℝ) < ((lScale * lScale : ℤ) : ℝ) := by
    have : (0 : ℤ) < lScale * lScale := mul_pos hl hl
    exact_mod_cast this
  have hUnscale :
      ZOmega.toComplexHom.mapMatrix (Matrix.of H) =
        (((lScale * lScale : ℤ) : ℝ)⁻¹) •
          (((lScale * lScale : ℤ) : ℝ) • ZOmega.toComplexHom.mapMatrix (Matrix.of H)) := by
    rw [smul_smul, inv_mul_cancel₀ hl2pos.ne', one_smul]
  rw [hUnscale]
  exact hScaledPSD.smul (inv_nonneg.mpr hl2pos.le)

end FastPSDChecker

section WitnessData

/-- Sparse upper-triangular entries of `6 * P_R` indexed by `Fin 12`. -/
def pr6Upper (i j : Fin 12) : ZOmega :=
  match i.val, j.val with
  | 0, 0 => ⟨4, 0⟩
  | 0, 4 => ⟨0, -2⟩
  | 0, 8 => ⟨2, 2⟩
  | 1, 1 => ⟨3, 0⟩
  | 1, 5 => ⟨3, 0⟩
  | 2, 2 => ⟨3, 0⟩
  | 2, 9 => ⟨-3, 0⟩
  | 3, 3 => ⟨2, 0⟩
  | 3, 7 => ⟨0, 2⟩
  | 3, 11 => ⟨-2, -2⟩
  | 4, 4 => ⟨4, 0⟩
  | 4, 8 => ⟨0, -2⟩
  | 5, 5 => ⟨3, 0⟩
  | 6, 6 => ⟨3, 0⟩
  | 6, 10 => ⟨-3, 0⟩
  | 7, 7 => ⟨2, 0⟩
  | 7, 11 => ⟨0, 2⟩
  | 8, 8 => ⟨4, 0⟩
  | 9, 9 => ⟨3, 0⟩
  | 10, 10 => ⟨3, 0⟩
  | 11, 11 => ⟨2, 0⟩
  | _, _ => ⟨0, 0⟩

/-- Sparse `6 * P_R` over `ℤ[ω]` indexed by `Fin 12`. -/
def pr6Mat : Fin 12 → Fin 12 → ZOmega := hermOfUpper pr6Upper

/-- Upper triangle of the congruent floor witness `1000 * Q̃_R^{low}` over `ℤ[ω]`. -/
def qLowUpper (i j : Fin 12) : ZOmega :=
  match i.val, j.val with
  | 0, 0 => ⟨229, 0⟩
  | 0, 11 => ⟨-156, 0⟩
  | 1, 1 => ⟨142, 0⟩
  | 1, 3 => ⟨8, -99⟩
  | 2, 2 => ⟨151, 0⟩
  | 2, 4 => ⟨119, -53⟩
  | 2, 6 => ⟨114, 140⟩
  | 3, 3 => ⟨78, 0⟩
  | 4, 4 => ⟨158, 0⟩
  | 4, 6 => ⟨82, 152⟩
  | 5, 5 => ⟨130, 0⟩
  | 5, 7 => ⟨114, -5⟩
  | 5, 9 => ⟨-159, -68⟩
  | 6, 6 => ⟨113, 0⟩
  | 7, 7 => ⟨109, 0⟩
  | 7, 9 => ⟨-146, -66⟩
  | 8, 8 => ⟨146, 0⟩
  | 8, 10 => ⟨9, 119⟩
  | 9, 9 => ⟨150, 0⟩
  | 10, 10 => ⟨93, 0⟩
  | 11, 11 => ⟨109, 0⟩
  | _, _ => ⟨0, 0⟩

/-- Upper triangle of the congruent cap witness `1000 * Q̃_R^{cap}` over `ℤ[ω]`. -/
def qCapUpper (i j : Fin 12) : ZOmega :=
  match i.val, j.val with
  | 0, 0 => ⟨184, 0⟩
  | 0, 11 => ⟨182, 0⟩
  | 1, 1 => ⟨110, 0⟩
  | 1, 3 => ⟨-21, 91⟩
  | 2, 2 => ⟨143, 0⟩
  | 2, 4 => ⟨-142, -97⟩
  | 2, 6 => ⟨-150, -50⟩
  | 3, 3 => ⟨104, 0⟩
  | 4, 4 => ⟨118, 0⟩
  | 4, 6 => ⟨83, -55⟩
  | 5, 5 => ⟨148, 0⟩
  | 5, 7 => ⟨109, 183⟩
  | 5, 9 => ⟨133, 169⟩
  | 6, 6 => ⟨130, 0⟩
  | 7, 7 => ⟨180, 0⟩
  | 7, 9 => ⟨146, -41⟩
  | 8, 8 => ⟨88, 0⟩
  | 8, 10 => ⟨2, -78⟩
  | 9, 9 => ⟨168, 0⟩
  | 10, 10 => ⟨78, 0⟩
  | 11, 11 => ⟨189, 0⟩
  | _, _ => ⟨0, 0⟩

/-- Upper-triangular Cholesky factor for `H₁ = 6000 (P_R - Q̃_R^{low,Γ} - (3/1000) M_R ⊗ I)`. -/
def uLowP (i j : Fin 12) : ZOmega :=
  match i.val, j.val with
  | 0, 0 => ⟨1315, 0⟩
  | 0, 4 => ⟨-24, -713⟩
  | 0, 8 => ⟨667, 588⟩
  | 1, 1 => ⟨1187, 0⟩
  | 1, 5 => ⟨1284, 179⟩
  | 2, 2 => ⟨1172, 0⟩
  | 2, 9 => ⟨-1174, 0⟩
  | 3, 3 => ⟨1000, 0⟩
  | 3, 7 => ⟨-328, 725⟩
  | 3, 11 => ⟨-697, -1061⟩
  | 4, 4 => ⟨1234, 0⟩
  | 4, 8 => ⟨-402, -1438⟩
  | 5, 5 => ⟨96, 0⟩
  | 6, 6 => ⟨1236, 0⟩
  | 6, 10 => ⟨-1145, 214⟩
  | 7, 7 => ⟨78, 0⟩
  | 7, 11 => ⟨-9, 54⟩
  | 8, 8 => ⟨106, 0⟩
  | 9, 9 => ⟨57, 0⟩
  | 10, 10 => ⟨82, 0⟩
  | 11, 11 => ⟨61, 0⟩
  | _, _ => ⟨0, 0⟩

/-- Upper-triangular Cholesky factor for `H₂ = 600000 (Q̃_R^{low} - (1/100000) M_R ⊗ I)`. -/
def uLowQ (i j : Fin 12) : ZOmega :=
  match i.val, j.val with
  | 0, 0 => ⟨956, 0⟩
  | 0, 11 => ⟨-653, 0⟩
  | 1, 1 => ⟨753, 0⟩
  | 1, 3 => ⟨43, -526⟩
  | 2, 2 => ⟨776, 0⟩
  | 2, 4 => ⟨613, -273⟩
  | 2, 6 => ⟨588, 722⟩
  | 3, 3 => ⟨97, 0⟩
  | 4, 4 => ⟨110, 0⟩
  | 4, 6 => ⟨39, 46⟩
  | 5, 5 => ⟨720, 0⟩
  | 5, 7 => ⟨633, -28⟩
  | 5, 9 => ⟨-883, -378⟩
  | 6, 6 => ⟨82, 0⟩
  | 7, 7 => ⟨122, 0⟩
  | 7, 9 => ⟨-86, -2⟩
  | 8, 8 => ⟨763, 0⟩
  | 8, 10 => ⟨47, 624⟩
  | 9, 9 => ⟨43, 0⟩
  | 10, 10 => ⟨93, 0⟩
  | 11, 11 => ⟨93, 0⟩
  | _, _ => ⟨0, 0⟩

/-- Upper-triangular Cholesky factor for
`H₃ = 9000 ((2/3 - 1/500) M_R ⊗ I - P_R - Q̃_R^{cap,Γ})`. -/
def uCapP (i j : Fin 12) : ZOmega :=
  match i.val, j.val with
  | 0, 0 => ⟨2534, 0⟩
  | 0, 4 => ⟨207, 2391⟩
  | 0, 8 => ⟨-1809, -2795⟩
  | 1, 1 => ⟨3527, 0⟩
  | 1, 5 => ⟨-2538, 688⟩
  | 2, 2 => ⟨3408, 0⟩
  | 2, 9 => ⟨2333, 0⟩
  | 3, 3 => ⟨3740, 0⟩
  | 3, 7 => ⟨-555, -1861⟩
  | 3, 11 => ⟨1339, 1099⟩
  | 4, 4 => ⟨195, 0⟩
  | 4, 8 => ⟨43, 67⟩
  | 5, 5 => ⟨246, 0⟩
  | 6, 6 => ⟨3028, 0⟩
  | 6, 10 => ⟨2923, 339⟩
  | 7, 7 => ⟨3057, 0⟩
  | 7, 11 => ⟨80, -2704⟩
  | 8, 8 => ⟨138, 0⟩
  | 9, 9 => ⟨80, 0⟩
  | 10, 10 => ⟨176, 0⟩
  | 11, 11 => ⟨170, 0⟩
  | _, _ => ⟨0, 0⟩

/-- Upper-triangular Cholesky factor for `H₄ = 3000 (Q̃_R^{cap} - (1/500) M_R ⊗ I)`. -/
def uCapQ (i j : Fin 12) : ZOmega :=
  match i.val, j.val with
  | 0, 0 => ⟨4250, 0⟩
  | 0, 11 => ⟨4283, 0⟩
  | 1, 1 => ⟨3265, 0⟩
  | 1, 3 => ⟨-643, 2787⟩
  | 2, 2 => ⟨3736, 0⟩
  | 2, 4 => ⟨-3801, -2596⟩
  | 2, 6 => ⟨-4015, -1338⟩
  | 3, 3 => ⟨341, 0⟩
  | 4, 4 => ⟨417, 0⟩
  | 4, 6 => ⟨-25, -391⟩
  | 5, 5 => ⟨3807, 0⟩
  | 5, 7 => ⟨2863, 4807⟩
  | 5, 9 => ⟨3494, 4439⟩
  | 6, 6 => ⟨108, 0⟩
  | 7, 7 => ⟨387, 0⟩
  | 7, 9 => ⟨132, -42⟩
  | 8, 8 => ⟨2914, 0⟩
  | 8, 10 => ⟨68, -2677⟩
  | 9, 9 => ⟨311, 0⟩
  | 10, 10 => ⟨416, 0⟩
  | 11, 11 => ⟨532, 0⟩
  | _, _ => ⟨0, 0⟩

/-- Diagonal numerator `6 * (M_R)_{a,a}` indexed by `k : Fin 12` (`a = k / 3`). -/
def mR6_12 (k : Fin 12) : ℤ :=
  match k.val / 3 with
  | 0 => 10
  | 1 => 9
  | 2 => 9
  | _ => 8

/-- Hermitian floor witness `1000 * Q̃_R^{low}` over `ℤ[ω]`. -/
def qLowMat : Fin 12 → Fin 12 → ZOmega := hermOfUpper qLowUpper

/-- Hermitian cap witness `1000 * Q̃_R^{cap}` over `ℤ[ω]`. -/
def qCapMat : Fin 12 → Fin 12 → ZOmega := hermOfUpper qCapUpper

/-- Scaled floor primal residual `6000 (P_R - Q̃_R^{low,Γ} - (3/1000) M_R ⊗ I)`. -/
def hLowP (i j : Fin 12) : ZOmega :=
  let base := ZOmega.sub (zScale 1000 (pr6Mat i j)) (zScale 6 (pt12 qLowMat i j))
  if i = j then ZOmega.sub base ⟨3 * mR6_12 i, 0⟩ else base

/-- Scaled floor dual residual `600000 (Q̃_R^{low} - (1/100000) M_R ⊗ I)`. -/
def hLowQ (i j : Fin 12) : ZOmega :=
  let base := zScale 600 (qLowMat i j)
  if i = j then ZOmega.sub base ⟨mR6_12 i, 0⟩ else base

/-- Scaled cap primal residual `9000 ((2/3 - 1/500) M_R ⊗ I - P_R - Q̃_R^{cap,Γ})`. -/
def hCapP (i j : Fin 12) : ZOmega :=
  let base := ZOmega.sub (zScale (-1500) (pr6Mat i j)) (zScale 9 (pt12 qCapMat i j))
  if i = j then ZOmega.add base ⟨997 * mR6_12 i, 0⟩ else base

/-- Scaled cap dual residual `3000 (Q̃_R^{cap} - (1/500) M_R ⊗ I)`. -/
def hCapQ (i j : Fin 12) : ZOmega :=
  let base := zScale 3 (qCapMat i j)
  if i = j then ZOmega.sub base ⟨mR6_12 i, 0⟩ else base

private theorem pr6Mat_eq_projR6Z_aux :
    ∀ (a : Fin 4) (b : Fin 3) (a' : Fin 4) (b' : Fin 3),
      pr6Mat (fin12Equiv (a, b)) (fin12Equiv (a', b')) = projR6Z (a, b) (a', b') := by
  decide

private theorem pr6Mat_eq_projR6Z (p q : Fin 4 × Fin 3) :
    pr6Mat (fin12Equiv p) (fin12Equiv q) = projR6Z p q :=
  pr6Mat_eq_projR6Z_aux p.1 p.2 q.1 q.2

private theorem check_hLowP : checkResDD12 hLowP uLowP 6000 2000 := by
  decide

private theorem check_hLowQ : checkResDD12 hLowQ uLowQ 600000 2000 := by
  decide

private theorem check_hCapP : checkResDD12 hCapP uCapP 9000 5000 := by
  decide

private theorem check_hCapQ : checkResDD12 hCapQ uCapQ 3000 10000 := by
  decide

end WitnessData

section FloorCapDecompositions

/-- Unnormalized congruent floor witness `Q̃_R^{low}` on `ℂ⁴ ⊗ ℂ³`. -/
noncomputable def qTildeLowR : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  ((1000 : ℂ)⁻¹) • (ZOmega.toComplexHom.mapMatrix (Matrix.of qLowMat)).submatrix
    fin12Equiv fin12Equiv

/-- Unnormalized congruent cap witness `Q̃_R^{cap}` on `ℂ⁴ ⊗ ℂ³`. -/
noncomputable def qTildeCapR : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  ((1000 : ℂ)⁻¹) • (ZOmega.toComplexHom.mapMatrix (Matrix.of qCapMat)).submatrix
    fin12Equiv fin12Equiv

/-- Floor dual witness `Q_R^{low}` for `J_R` (`main.tex:256,268-270`). -/
noncomputable def qLowR : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * qTildeLowR *
    (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))

/-- Floor primal witness `P_R^{low} = J_R - (Q_R^{low})^Γ` (`main.tex:258,268-270`). -/
noncomputable def pLowR : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  choiR - partialTransposeRight qLowR

/-- Cap dual witness `Q_R^{cap}` for `(2/3) I - J_R` (`main.tex:257,271-273`). -/
noncomputable def qCapR : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * qTildeCapR *
    (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))

/-- Cap primal witness `P_R^{cap} = (2/3) I - J_R - (Q_R^{cap})^Γ` (`main.tex:258,271-273`). -/
noncomputable def pCapR : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  (2 / 3 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) - choiR -
    partialTransposeRight qCapR

/-- Floor dual witness `Q_{S̄}^{low}` for `J_{S̄}`, transported by `symUA ⊗ₖ symUB`. -/
noncomputable def qLowSbar : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  (symUA ⊗ₖ symUB) * qLowR * (symUA ⊗ₖ symUB)ᴴ

/-- Floor primal witness `P_{S̄}^{low} = J_{S̄} - (Q_{S̄}^{low})^Γ`. -/
noncomputable def pLowSbar : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  choiSbar - partialTransposeRight qLowSbar

/-- Cap dual witness `Q_{S̄}^{cap}` for `(2/3) I - J_{S̄}`, transported by `symUA ⊗ₖ symUB`. -/
noncomputable def qCapSbar : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  (symUA ⊗ₖ symUB) * qCapR * (symUA ⊗ₖ symUB)ᴴ

/-- Cap primal witness `P_{S̄}^{cap} = (2/3) I - J_{S̄} - (Q_{S̄}^{cap})^Γ`. -/
noncomputable def pCapSbar : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  (2 / 3 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) - choiSbar -
    partialTransposeRight qCapSbar

/-- Diagonal matrix `M_R ⊗ I_3` on `Fin 4 × Fin 3`. -/
private noncomputable def mRKronI : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  Matrix.diagonal fun p : Fin 4 × Fin 3 ↦ (wR p.1 : ℂ)

private theorem invSqrt_conj_mRKronI :
    (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * mRKronI *
      (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    invSqrtMarginalR_apply, mRKronI, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single b']
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, mul_one]
          by_cases h : (a, b) = (a', b')
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            simp only [↓reduceIte]
            have hw : 0 < wR a := wR_pos a
            have hsq : ((Real.sqrt (wR a) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne'
            calc
              ((Real.sqrt (wR a))⁻¹ : ℂ) * (wR a : ℂ) * ((Real.sqrt (wR a))⁻¹ : ℂ)
                = (wR a : ℂ) / ((Real.sqrt (wR a) : ℂ) * (Real.sqrt (wR a) : ℂ)) := by
                    field_simp [hsq]
              _ = (wR a : ℂ) / (wR a : ℂ) := by
                    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw.le]
              _ = 1 := div_self (Complex.ofReal_ne_zero.mpr hw.ne')
          · simp [h]
        · intro v _ hv; simp [Ne.symm hv]
        · intro hm; exact (hm (Finset.mem_univ b)).elim
      · intro u _ hu; simp [Ne.symm hu]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    · intro y _ hy; simp [hy]
    · intro hm; exact (hm (Finset.mem_univ b')).elim
  · intro x _ hx; simp [hx]
  · intro hm; exact (hm (Finset.mem_univ a')).elim

private theorem invSqrt_conj_psd {A : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ}
    (hA : A.PosSemidef) :
    ((invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * A *
      (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))).PosSemidef := by
  have hH : (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ =
      invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, invSqrtMarginalR_isHermitian.eq, Matrix.conjTranspose_one]
  have hEq :
      (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * A *
          (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ * A *
          (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [hH]
  rw [hEq]
  exact hA.conjTranspose_mul_mul_same _

private theorem mR6_12_eq_wR (p : Fin 4 × Fin 3) :
    ((mR6_12 (fin12Equiv p) : ℤ) : ℂ) = (6 : ℂ) * (wR p.1 : ℂ) := by
  rcases p with ⟨a, b⟩
  have hdiv : (fin12Equiv (a, b)).val / 3 = a.val := by
    change (3 * a.val + b.val) / 3 = a.val
    omega
  simp only [mR6_12, hdiv, wR_eq]
  fin_cases a <;> norm_num

private theorem pt12_apply_fin12 (Q : Fin 12 → Fin 12 → ZOmega) (p q : Fin 4 × Fin 3) :
    pt12 Q (fin12Equiv p) (fin12Equiv q) = Q (fin12Equiv (p.1, q.2)) (fin12Equiv (q.1, p.2)) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  have ha : (fin12Equiv (a, b)).val / 3 = a.val := by change (3 * a.val + b.val) / 3 = a.val; omega
  have hb : (fin12Equiv (a, b)).val % 3 = b.val := by change (3 * a.val + b.val) % 3 = b.val; omega
  have ha' : (fin12Equiv (a', b')).val / 3 = a'.val := by
    change (3 * a'.val + b'.val) / 3 = a'.val; omega
  have hb' : (fin12Equiv (a', b')).val % 3 = b'.val := by
    change (3 * a'.val + b'.val) % 3 = b'.val; omega
  simp only [pt12, ha, hb, ha', hb']
  rfl

/-- Exact floor decomposition identity `J_R = P_R^{low} + (Q_R^{low})^Γ` (`main.tex:268`). -/
theorem choiR_eq_low_decomp : choiR = pLowR + partialTransposeRight qLowR := by
  simp [pLowR]

/-- Exact floor primal positivity `P_R^{low} ⪰ (3/1000) I` (`main.tex:269`). -/
theorem pLowR_posSemidef :
    (pLowR - (3 / 1000 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef := by
  have h12 : (ZOmega.toComplexHom.mapMatrix (Matrix.of hLowP)).PosSemidef :=
    posSemidef_of_checkResDD12 hLowP uLowP 6000 2000 (by norm_num) (by norm_num) check_hLowP
  have hA : (projR - partialTransposeRight qTildeLowR - (3 / 1000 : ℂ) • mRKronI).PosSemidef := by
    have hEq :
        projR - partialTransposeRight qTildeLowR - (3 / 1000 : ℂ) • mRKronI =
          ((6000 : ℝ)⁻¹) • (ZOmega.toComplexHom.mapMatrix (Matrix.of hLowP)).submatrix
            fin12Equiv fin12Equiv := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      rw [projR_eq_inv_six_smul_projR6Z]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        partialTransposeRight_apply, qTildeLowR, mRKronI, Matrix.diagonal_apply,
        hLowP, pt12_apply_fin12]
      rw [← pr6Mat_eq_projR6Z (a, b) (a', b')]
      by_cases hpq : (a, b) = (a', b')
      · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        simp only [↓reduceIte]
        have heq1 :
            ZOmega.toComplexHom (ZOmega.sub (ZOmega.sub (zScale 1000 (pr6Mat (fin12Equiv (a, b))
              (fin12Equiv (a, b)))) (zScale 6 (qLowMat (fin12Equiv (a, b)) (fin12Equiv (a, b)))))
              ⟨3 * mR6_12 (fin12Equiv (a, b)), 0⟩) =
              1000 * ZOmega.toComplexHom (pr6Mat (fin12Equiv (a, b)) (fin12Equiv (a, b))) -
              6 * ZOmega.toComplexHom (qLowMat (fin12Equiv (a, b)) (fin12Equiv (a, b))) -
              3 * ((mR6_12 (fin12Equiv (a, b)) : ℤ) : ℂ) := by
          have hz : (⟨3 * mR6_12 (fin12Equiv (a, b)), 0⟩ : ZOmega) =
              ((3 * mR6_12 (fin12Equiv (a, b)) : ℤ) : ZOmega) := rfl
          change ZOmega.toComplexHom ((zScale 1000 (pr6Mat (fin12Equiv (a, b))
              (fin12Equiv (a, b))) -
              zScale 6 (qLowMat (fin12Equiv (a, b)) (fin12Equiv (a, b)))) -
              ⟨3 * mR6_12 (fin12Equiv (a, b)), 0⟩) = _
          rw [zScale_eq_intCast_mul, zScale_eq_intCast_mul, hz]
          simp only [map_sub, map_mul, map_intCast]
          push_cast; ring
        rw [heq1, mR6_12_eq_wR (a, b)]
        push_cast; ring
      · have hne : fin12Equiv (a, b) ≠ fin12Equiv (a', b') := fun h ↦ hpq (fin12Equiv.injective h)
        simp only [hpq, hne, ↓reduceIte, mul_zero, sub_zero]
        have heq1 :
            ZOmega.toComplexHom (ZOmega.sub (zScale 1000 (pr6Mat (fin12Equiv (a, b))
              (fin12Equiv (a', b'))))
              (zScale 6 (qLowMat (fin12Equiv (a, b')) (fin12Equiv (a', b))))) =
              1000 * ZOmega.toComplexHom (pr6Mat (fin12Equiv (a, b)) (fin12Equiv (a', b'))) -
              6 * ZOmega.toComplexHom (qLowMat (fin12Equiv (a, b')) (fin12Equiv (a', b))) := by
          change ZOmega.toComplexHom (zScale 1000 (pr6Mat (fin12Equiv (a, b))
              (fin12Equiv (a', b'))) -
              zScale 6 (qLowMat (fin12Equiv (a, b')) (fin12Equiv (a', b)))) = _
          rw [zScale_eq_intCast_mul, zScale_eq_intCast_mul]
          simp only [map_sub, map_mul, map_intCast]
          push_cast; ring
        rw [heq1]
        push_cast; ring
    rw [hEq]
    exact (h12.submatrix fin12Equiv).smul (by norm_num)
  have hCong :
      pLowR - (3 / 1000 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) =
        (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          (projR - partialTransposeRight qTildeLowR - (3 / 1000 : ℂ) • mRKronI) *
          (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [pLowR, qLowR, partialTransposeRight_kronecker_one_mul_mul, choiR_eq_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, invSqrt_conj_mRKronI]
  rw [hCong]
  exact invSqrt_conj_psd hA

/-- Exact floor dual positivity `Q_R^{low} ⪰ (1/100000) I` (`main.tex:270`). -/
theorem qLowR_posSemidef :
    (qLowR - (1 / 100000 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef := by
  have h12 : (ZOmega.toComplexHom.mapMatrix (Matrix.of hLowQ)).PosSemidef :=
    posSemidef_of_checkResDD12 hLowQ uLowQ 600000 2000 (by norm_num) (by norm_num) check_hLowQ
  have hA : (qTildeLowR - (1 / 100000 : ℂ) • mRKronI).PosSemidef := by
    have hEq :
        qTildeLowR - (1 / 100000 : ℂ) • mRKronI =
          ((600000 : ℝ)⁻¹) • (ZOmega.toComplexHom.mapMatrix (Matrix.of hLowQ)).submatrix
            fin12Equiv fin12Equiv := by
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        qTildeLowR, mRKronI, Matrix.diagonal_apply, hLowQ]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte]
        have heq1 :
            ZOmega.toComplexHom (ZOmega.sub (zScale 600 (qLowMat (fin12Equiv p) (fin12Equiv p)))
              ⟨mR6_12 (fin12Equiv p), 0⟩) =
              600 * ZOmega.toComplexHom (qLowMat (fin12Equiv p) (fin12Equiv p)) -
              ((mR6_12 (fin12Equiv p) : ℤ) : ℂ) := by
          have hz : (⟨mR6_12 (fin12Equiv p), 0⟩ : ZOmega) =
              ((mR6_12 (fin12Equiv p) : ℤ) : ZOmega) := rfl
          change ZOmega.toComplexHom (zScale 600 (qLowMat (fin12Equiv p) (fin12Equiv p)) -
              ⟨mR6_12 (fin12Equiv p), 0⟩) = _
          rw [zScale_eq_intCast_mul, hz]
          simp only [map_sub, map_mul, map_intCast]
          push_cast; ring
        rw [heq1, mR6_12_eq_wR p]
        push_cast; ring
      · have hne : fin12Equiv p ≠ fin12Equiv q := fun h ↦ hpq (fin12Equiv.injective h)
        simp only [hpq, hne, ↓reduceIte, mul_zero, sub_zero]
        rw [zScale_eq_intCast_mul]
        simp only [map_mul, map_intCast]
        push_cast; ring
    rw [hEq]
    exact (h12.submatrix fin12Equiv).smul (by norm_num)
  have hCong :
      qLowR - (1 / 100000 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) =
        (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          (qTildeLowR - (1 / 100000 : ℂ) • mRKronI) *
          (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [qLowR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      invSqrt_conj_mRKronI]
  rw [hCong]
  exact invSqrt_conj_psd hA

/-- Exact cap decomposition identity `(2/3) I - J_R = P_R^{cap} + (Q_R^{cap})^Γ`
(`main.tex:271`). -/
theorem choiR_eq_cap_decomp :
    (2 / 3 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) - choiR =
      pCapR + partialTransposeRight qCapR := by
  simp [pCapR]

/-- Exact cap primal positivity `P_R^{cap} ⪰ (1/500) I` (`main.tex:272`). -/
theorem pCapR_posSemidef :
    (pCapR - (1 / 500 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef := by
  have h12 : (ZOmega.toComplexHom.mapMatrix (Matrix.of hCapP)).PosSemidef :=
    posSemidef_of_checkResDD12 hCapP uCapP 9000 5000 (by norm_num) (by norm_num) check_hCapP
  have hA :
      ((2 / 3 - 1 / 500 : ℂ) • mRKronI - projR - partialTransposeRight qTildeCapR).PosSemidef := by
    have hEq :
        (2 / 3 - 1 / 500 : ℂ) • mRKronI - projR - partialTransposeRight qTildeCapR =
          ((9000 : ℝ)⁻¹) • (ZOmega.toComplexHom.mapMatrix (Matrix.of hCapP)).submatrix
            fin12Equiv fin12Equiv := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      rw [projR_eq_inv_six_smul_projR6Z]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        partialTransposeRight_apply, qTildeCapR, mRKronI, Matrix.diagonal_apply,
        hCapP, pt12_apply_fin12]
      rw [← pr6Mat_eq_projR6Z (a, b) (a', b')]
      by_cases hpq : (a, b) = (a', b')
      · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        simp only [↓reduceIte]
        have heq1 :
            ZOmega.toComplexHom (ZOmega.add (ZOmega.sub (zScale (-1500)
              (pr6Mat (fin12Equiv (a, b)) (fin12Equiv (a, b))))
              (zScale 9 (qCapMat (fin12Equiv (a, b)) (fin12Equiv (a, b)))))
              ⟨997 * mR6_12 (fin12Equiv (a, b)), 0⟩) =
              -1500 * ZOmega.toComplexHom (pr6Mat (fin12Equiv (a, b)) (fin12Equiv (a, b))) -
              9 * ZOmega.toComplexHom (qCapMat (fin12Equiv (a, b)) (fin12Equiv (a, b))) +
              997 * ((mR6_12 (fin12Equiv (a, b)) : ℤ) : ℂ) := by
          have hz : (⟨997 * mR6_12 (fin12Equiv (a, b)), 0⟩ : ZOmega) =
              ((997 * mR6_12 (fin12Equiv (a, b)) : ℤ) : ZOmega) := rfl
          change ZOmega.toComplexHom ((zScale (-1500) (pr6Mat (fin12Equiv (a, b))
              (fin12Equiv (a, b))) -
              zScale 9 (qCapMat (fin12Equiv (a, b)) (fin12Equiv (a, b)))) +
              ⟨997 * mR6_12 (fin12Equiv (a, b)), 0⟩) = _
          rw [zScale_eq_intCast_mul, zScale_eq_intCast_mul, hz]
          simp only [map_add, map_sub, map_mul, map_intCast]
          push_cast; ring
        rw [heq1, mR6_12_eq_wR (a, b)]
        push_cast; ring
      · have hne : fin12Equiv (a, b) ≠ fin12Equiv (a', b') := fun h ↦ hpq (fin12Equiv.injective h)
        simp only [hpq, hne, ↓reduceIte, mul_zero, zero_sub]
        have heq1 :
            ZOmega.toComplexHom (ZOmega.sub (zScale (-1500)
              (pr6Mat (fin12Equiv (a, b)) (fin12Equiv (a', b'))))
              (zScale 9 (qCapMat (fin12Equiv (a, b')) (fin12Equiv (a', b))))) =
              -1500 * ZOmega.toComplexHom (pr6Mat (fin12Equiv (a, b)) (fin12Equiv (a', b'))) -
              9 * ZOmega.toComplexHom (qCapMat (fin12Equiv (a, b')) (fin12Equiv (a', b))) := by
          change ZOmega.toComplexHom (zScale (-1500) (pr6Mat (fin12Equiv (a, b))
              (fin12Equiv (a', b'))) -
              zScale 9 (qCapMat (fin12Equiv (a, b')) (fin12Equiv (a', b)))) = _
          rw [zScale_eq_intCast_mul, zScale_eq_intCast_mul]
          simp only [map_sub, map_mul, map_intCast]
          push_cast; ring
        rw [heq1]
        push_cast; ring
    rw [hEq]
    exact (h12.submatrix fin12Equiv).smul (by norm_num)
  have hCong :
      pCapR - (1 / 500 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) =
        (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          ((2 / 3 - 1 / 500 : ℂ) • mRKronI - projR - partialTransposeRight qTildeCapR) *
          (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [pCapR, qCapR, partialTransposeRight_kronecker_one_mul_mul, choiR_eq_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, invSqrt_conj_mRKronI, sub_smul]
    abel
  rw [hCong]
  exact invSqrt_conj_psd hA

/-- Exact cap dual positivity `Q_R^{cap} ⪰ (1/500) I` (`main.tex:273`). -/
theorem qCapR_posSemidef :
    (qCapR - (1 / 500 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef := by
  have h12 : (ZOmega.toComplexHom.mapMatrix (Matrix.of hCapQ)).PosSemidef :=
    posSemidef_of_checkResDD12 hCapQ uCapQ 3000 10000 (by norm_num) (by norm_num) check_hCapQ
  have hA : (qTildeCapR - (1 / 500 : ℂ) • mRKronI).PosSemidef := by
    have hEq :
        qTildeCapR - (1 / 500 : ℂ) • mRKronI =
          ((3000 : ℝ)⁻¹) • (ZOmega.toComplexHom.mapMatrix (Matrix.of hCapQ)).submatrix
            fin12Equiv fin12Equiv := by
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        qTildeCapR, mRKronI, Matrix.diagonal_apply, hCapQ]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte]
        have heq1 :
            ZOmega.toComplexHom (ZOmega.sub (zScale 3 (qCapMat (fin12Equiv p) (fin12Equiv p)))
              ⟨mR6_12 (fin12Equiv p), 0⟩) =
              3 * ZOmega.toComplexHom (qCapMat (fin12Equiv p) (fin12Equiv p)) -
              ((mR6_12 (fin12Equiv p) : ℤ) : ℂ) := by
          have hz : (⟨mR6_12 (fin12Equiv p), 0⟩ : ZOmega) =
              ((mR6_12 (fin12Equiv p) : ℤ) : ZOmega) := rfl
          change ZOmega.toComplexHom (zScale 3 (qCapMat (fin12Equiv p) (fin12Equiv p)) -
              ⟨mR6_12 (fin12Equiv p), 0⟩) = _
          rw [zScale_eq_intCast_mul, hz]
          simp only [map_sub, map_mul, map_intCast]
          push_cast; ring
        rw [heq1, mR6_12_eq_wR p]
        push_cast; ring
      · have hne : fin12Equiv p ≠ fin12Equiv q := fun h ↦ hpq (fin12Equiv.injective h)
        simp only [hpq, hne, ↓reduceIte, mul_zero, sub_zero]
        rw [zScale_eq_intCast_mul]
        simp only [map_mul, map_intCast]
        push_cast; ring
    rw [hEq]
    exact (h12.submatrix fin12Equiv).smul (by norm_num)
  have hCong :
      qCapR - (1 / 500 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) =
        (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          (qTildeCapR - (1 / 500 : ℂ) • mRKronI) *
          (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [qCapR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      invSqrt_conj_mRKronI]
  rw [hCong]
  exact invSqrt_conj_psd hA

private theorem conj_symU_sub_smul_psd {A : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ} {c : ℂ}
    (hA : (A - c • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef) :
    ((symUA ⊗ₖ symUB) * A * (symUA ⊗ₖ symUB)ᴴ -
      c • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef := by
  have hEq :
      (symUA ⊗ₖ symUB) * A * (symUA ⊗ₖ symUB)ᴴ -
          c • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) =
        (symUA ⊗ₖ symUB) * (A - c • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)) *
          (symUA ⊗ₖ symUB)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      symU_mul_conjTranspose]
  rw [hEq]
  exact hA.mul_mul_conjTranspose_same _

/-- Exact floor decomposition identity `J_{S̄} = P_{S̄}^{low} + (Q_{S̄}^{low})^Γ`. -/
theorem choiSbar_eq_low_decomp : choiSbar = pLowSbar + partialTransposeRight qLowSbar := by
  simp [pLowSbar]

/-- Exact floor primal positivity `P_{S̄}^{low} ⪰ (3/1000) I`. -/
theorem pLowSbar_posSemidef :
    (pLowSbar - (3 / 1000 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef := by
  have hEq : pLowSbar = (symUA ⊗ₖ symUB) * pLowR * (symUA ⊗ₖ symUB)ᴴ := by
    rw [pLowSbar, choiSbar_eq_conj_choiR, qLowSbar, partialTransposeRight_conj_symU, pLowR,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [hEq]
  exact conj_symU_sub_smul_psd pLowR_posSemidef

/-- Exact floor dual positivity `Q_{S̄}^{low} ⪰ (1/100000) I`. -/
theorem qLowSbar_posSemidef :
    (qLowSbar - (1 / 100000 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef := by
  rw [qLowSbar]
  exact conj_symU_sub_smul_psd qLowR_posSemidef

/-- Exact cap decomposition identity `(2/3) I - J_{S̄} = P_{S̄}^{cap} + (Q_{S̄}^{cap})^Γ`. -/
theorem choiSbar_eq_cap_decomp :
    (2 / 3 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) - choiSbar =
      pCapSbar + partialTransposeRight qCapSbar := by
  simp [pCapSbar]

/-- Exact cap primal positivity `P_{S̄}^{cap} ⪰ (1/500) I`. -/
theorem pCapSbar_posSemidef :
    (pCapSbar - (1 / 500 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef := by
  have hEq : pCapSbar = (symUA ⊗ₖ symUB) * pCapR * (symUA ⊗ₖ symUB)ᴴ := by
    rw [pCapSbar, choiSbar_eq_conj_choiR, qCapSbar, partialTransposeRight_conj_symU, pCapR,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, symU_mul_conjTranspose]
  rw [hEq]
  exact conj_symU_sub_smul_psd pCapR_posSemidef

/-- Exact cap dual positivity `Q_{S̄}^{cap} ⪰ (1/500) I`. -/
theorem qCapSbar_posSemidef :
    (qCapSbar - (1 / 500 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef := by
  rw [qCapSbar]
  exact conj_symU_sub_smul_psd qCapR_posSemidef

end FloorCapDecompositions

section PropositionFloorCapAndSingleBound

/-- Floor constant `ℓ = 3/1000 + 1/100000 = 301/100000` (`main.tex:285`). -/
noncomputable abbrev eigFloor : ℝ := 301 / 100000

/-- Cap constant `u = 2/3` (`main.tex:287`). -/
noncomputable abbrev eigCap : ℝ := 2 / 3

private theorem pure_bounds_of_certs {J PL QL PC QC : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ}
    (hLow : J = PL + partialTransposeRight QL)
    (hPL : (PL - (3 / 1000 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef)
    (hQL : (QL - (1 / 100000 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef)
    (hCap : (2 / 3 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) - J =
      PC + partialTransposeRight QC)
    (hPC : (PC - (1 / 500 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef)
    (hQC : (QC - (1 / 500 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)).PosSemidef)
    (φ : EuclideanSpace ℂ (Fin 4)) (y : EuclideanSpace ℂ (Fin 3))
    (hφ : ‖φ‖ = 1) (hy : ‖y‖ = 1) :
    eigFloor ≤ (inner ℂ y ((choiChannel J (pureState φ)).toEuclideanLin y)).re ∧
      (inner ℂ y ((choiChannel J (pureState φ)).toEuclideanLin y)).re ≤ eigCap := by
  let x := vecConj φ
  have hx : ‖x‖ = 1 := by rw [norm_vecConj, hφ]
  have hprod : inner ℂ (vecProd x y) (J.toEuclideanLin (vecProd x y)) =
      inner ℂ y ((choiChannel J (pureState φ)).toEuclideanLin y) := by
    have h := product_expectation_eq_channel_element J x y
    simpa only [x, vecConj_vecConj] using h
  constructor
  · have h := product_expectation_ge_of_decomp (α := (3 / 1000 : ℝ)) (β := (1 / 100000 : ℝ))
      hLow (by simpa using hPL) (by simpa using hQL) hx hy
    rw [hprod] at h
    dsimp only [eigFloor]
    linarith
  · have h := product_expectation_ge_of_decomp (α := (1 / 500 : ℝ)) (β := (1 / 500 : ℝ))
      hCap (by simpa using hPC) (by simpa using hQC) hx hy
    have hsub :
        inner ℂ (vecProd x y)
            ((((2 / 3 : ℂ) • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) - J).toEuclideanLin)
              (vecProd x y)) =
          (2 / 3 : ℂ) - inner ℂ (vecProd x y) (J.toEuclideanLin (vecProd x y)) := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_smul, LinearMap.smul_apply,
        inner_smul_right]
      have h1 : (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ).toEuclideanLin (vecProd x y) =
          vecProd x y := by
        ext p
        change ((1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) *ᵥ (vecProd x y).ofLp) p = _
        rw [Matrix.one_mulVec]
      rw [h1, inner_self_eq_norm_sq_to_K, norm_vecProd, hx, hy]
      simp
    rw [hsub, hprod, Complex.sub_re] at h
    have h23 : ((2 / 3 : ℂ)).re = (2 / 3 : ℝ) := by norm_num
    rw [h23] at h
    dsimp only [eigCap]
    linarith

/-- **Proposition 4** (`prop:floorcap`, `main.tex:279-289`) for `𝒩_R`: for every input density
matrix `ρ`, every eigenvalue of `𝒩_R(ρ)` lies in `[301/100000, 2/3]`. -/
theorem prop_floorcap_R {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : IsDensityMatrix ρ) (j : Fin 3) :
    eigFloor ≤ (channelR_isDensityMatrix hρ).posSemidef.isHermitian.eigenvalues j ∧
      (channelR_isDensityMatrix hρ).posSemidef.isHermitian.eigenvalues j ≤ eigCap :=
  eigenvalues_mem_Icc_of_pure_bounds choiR_posSemidef
    (fun φ y hφ hy ↦ (pure_bounds_of_certs choiR_eq_low_decomp pLowR_posSemidef qLowR_posSemidef
      choiR_eq_cap_decomp pCapR_posSemidef qCapR_posSemidef φ y hφ hy).1)
    (fun φ y hφ hy ↦ (pure_bounds_of_certs choiR_eq_low_decomp pLowR_posSemidef qLowR_posSemidef
      choiR_eq_cap_decomp pCapR_posSemidef qCapR_posSemidef φ y hφ hy).2)
    hρ j

/-- **Proposition 4** (`prop:floorcap`, `main.tex:279-289`) for `𝒩_{S̄}`: for every input density
matrix `ρ`, every eigenvalue of `𝒩_{S̄}(ρ)` lies in `[301/100000, 2/3]`. -/
theorem prop_floorcap_Sbar {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : IsDensityMatrix ρ) (j : Fin 3) :
    eigFloor ≤ (channelSbar_isDensityMatrix hρ).posSemidef.isHermitian.eigenvalues j ∧
      (channelSbar_isDensityMatrix hρ).posSemidef.isHermitian.eigenvalues j ≤ eigCap :=
  eigenvalues_mem_Icc_of_pure_bounds choiSbar_posSemidef
    (fun φ y hφ hy ↦ (pure_bounds_of_certs choiSbar_eq_low_decomp pLowSbar_posSemidef
      qLowSbar_posSemidef choiSbar_eq_cap_decomp pCapSbar_posSemidef qCapSbar_posSemidef
      φ y hφ hy).1)
    (fun φ y hφ hy ↦ (pure_bounds_of_certs choiSbar_eq_low_decomp pLowSbar_posSemidef
      qLowSbar_posSemidef choiSbar_eq_cap_decomp pCapSbar_posSemidef qCapSbar_posSemidef
      φ y hφ hy).2)
    hρ j

/-- The single-channel envelope function
`A(p) = (2/3)^p + (99097/300000)^p + (301/100000)^p` (`eq:A`, `main.tex:348-350`). -/
noncomputable def A (p : ℝ) : ℝ :=
  (2 / 3 : ℝ) ^ p + (99097 / 300000 : ℝ) ^ p + (301 / 100000 : ℝ) ^ p

/-- Explicit formula for `A p`. -/
theorem A_eq (p : ℝ) :
    A p = (2 / 3 : ℝ) ^ p + (99097 / 300000 : ℝ) ^ p + (301 / 100000 : ℝ) ^ p := by rfl

/-- `A(p)` is strictly positive for all `p : ℝ`. -/
theorem A_pos (p : ℝ) : 0 < A p := by
  unfold A
  positivity

/-- Uniform trace-power lower bound `A(p) ≤ Re Tr(𝒩_R(ρ)^p)` for `0 < p < 1` (`main.tex:355`). -/
theorem trace_rpow_channelR_ge_A {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : IsDensityMatrix ρ)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    A p ≤ (((channelR ρ) ^ p).trace).re := by
  have hmid : (1 - eigCap - eigFloor : ℝ) = 99097 / 300000 := by norm_num [eigCap, eigFloor]
  have h := trace_rpow_ge_of_eigenvalue_bounds_fin3 (channelR_isDensityMatrix hρ) hp₀ hp₁
    (by norm_num [eigFloor]) (by norm_num [eigCap, eigFloor]) (prop_floorcap_R hρ)
  simpa only [A, eigCap, eigFloor, hmid] using h

/-- Uniform trace-power lower bound `A(p) ≤ Re Tr(𝒩_{S̄}(ρ)^p)` for `0 < p < 1`
(`main.tex:355`). -/
theorem trace_rpow_channelSbar_ge_A {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : IsDensityMatrix ρ)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    A p ≤ (((channelSbar ρ) ^ p).trace).re := by
  have hmid : (1 - eigCap - eigFloor : ℝ) = 99097 / 300000 := by norm_num [eigCap, eigFloor]
  have h := trace_rpow_ge_of_eigenvalue_bounds_fin3 (channelSbar_isDensityMatrix hρ) hp₀ hp₁
    (by norm_num [eigFloor]) (by norm_num [eigCap, eigFloor]) (prop_floorcap_Sbar hρ)
  simpa only [A, eigCap, eigFloor, hmid] using h

/-- Single-channel lower bound `ln(A(p)) / (1 - p) ≤ S_p^{min}(𝒩_R)` (`eq:Smin-lower`,
`main.tex:358`). -/
theorem minOutputRenyiEntropy_channelR_ge {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Real.log (A p) / (1 - p) ≤ minOutputRenyiEntropy p channelR := by
  refine minOutputRenyiEntropy_ge_of_forall fun ρ hρ ↦ ?_
  exact renyiEntropy_ge_of_trace_rpow_ge hp₁ (A_pos p) (trace_rpow_channelR_ge_A hρ hp₀ hp₁)

/-- Single-channel lower bound `ln(A(p)) / (1 - p) ≤ S_p^{min}(𝒩_{S̄})` (`eq:Smin-lower`,
`main.tex:358`). -/
theorem minOutputRenyiEntropy_channelSbar_ge {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Real.log (A p) / (1 - p) ≤ minOutputRenyiEntropy p channelSbar := by
  refine minOutputRenyiEntropy_ge_of_forall fun ρ hρ ↦ ?_
  exact renyiEntropy_ge_of_trace_rpow_ge hp₁ (A_pos p) (trace_rpow_channelSbar_ge_A hρ hp₀ hp₁)

end PropositionFloorCapAndSingleBound

end Papers.arxiv_2608_17376
