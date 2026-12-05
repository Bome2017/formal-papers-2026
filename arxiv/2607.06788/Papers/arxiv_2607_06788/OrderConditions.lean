module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Calvo, Juan I. Montijano, Luis Rández, "On the order of Runge Kutta methods reusing last
stage", arXiv:2607.06788, https://arxiv.org/abs/2607.06788. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import Papers.arxiv_2607_06788.ComposedMethods

/-!
# RKRLS Algebraic Order Conditions and Perturbation Matrix Lemmas

Algebraic order theory for RKRLS methods: `ButcherTableau.IsRKRLSOrder`, composed-tableau order
equivalences (`1`–`5`), `ButcherTableau.rkrlsPerturbMatrix` annihilation lemmas (with repaired
fourth condition and counterexample), full algebraic characterizations up to order `4`, sufficient
order-`5` conditions, two-step (`n₁ ≠ n₂`) equivalence criteria, and concrete witnesses.

## Main declarations
- `ButcherTableau.IsRKRLSOrder`, `isRKRLSOrder_def`, `isRKRLSOrder_iff`, `IsRKRLSOrder.mono`,
  `isRKRLSOrder_zero_iff`, `IsRKRLSOrder.isOrder_rkrlsComposedTableau`.
- `isOrder_one_composedTableau_iff` .. `isOrder_five_composedTableau`.
- `vecMul_rkrlsPerturbMatrix_eq_zero`, `weights_rkrlsComposed_vecMul_rkrlsPerturbMatrix_eq_zero`,
  `weights_mul_nodes_rkrlsComposed_vecMul_rkrlsPerturbMatrix_eq_zero`,
  `rkrlsPerturbMatrix_mulVec_nodes_apply`, `rkrlsPerturbMatrix_mulVec_nodes_eq_zero`,
  `weights_mul_composed_vecMul_rkrlsPerturbMatrix_eq_zero`,
  `rkrlsPerturbMatrix_mulVec_composed_nodes_apply`,
  `rkrlsPerturbMatrix_mulVec_composed_nodes_block_zero`,
  `rkrlsPerturbMatrix_mulVec_composed_nodes_eq_zero`.
- `isRKRLSOrder_one_iff` .. `isRKRLSOrder_four_iff`, `isRKRLSOrder_five_of`,
  `isRKRLSOrder_two_of_rkrlsComposed`, `isRKRLSOrder_two_of_rkrlsComposed_two`,
  `isRKRLSOrder_three_of_rkrlsComposed_ne`, `isRKRLSOrder_three_of_rkrlsComposed_two_three`,
  `isRKRLSOrder_four_of_rkrlsComposed_ne`, `isRKRLSOrder_four_of_rkrlsComposed_three_four`.
- `heunTableau_isRKRLSOrder_two`, `not_heunTableau_isRKRLSOrder_three`,
  `classicRK4Tableau_isRKRLSOrder_three`, `not_classicRK4Tableau_isRKRLSOrder_four`,
  `exists_rkrlsOrder_four_tableau`, `exists_rkrlsPerturbMatrix_mulVec_composed_nodes_ne_zero`.

## Source correspondence
- `RK_ReusedStageV4.tex`:
  - `\label{def1}`, `\label{orderconditions}`: `IsRKRLSOrder`,
    `isOrder_one_composedTableau_iff` .. `isOrder_five_composedTableau`.
  - `\label{matrizm}`, `\label{lema2}`: perturbation matrix annihilation lemmas and
    counterexample `exists_rkrlsPerturbMatrix_mulVec_composed_nodes_ne_zero`.
  - `\label{orderthm}`, `\label{order4}`: `isRKRLSOrder_one_iff` ..
    `isRKRLSOrder_five_of`, two-step equivalence criteria, and concrete witnesses.

## Formalization Notes
- `\label{lema2}` item 4 asserts `M^{(n)} A^{(n)} c^{(n)} = 0` from `(a - b)^T A c = 0` alone;
  block `I` (`1 ≤ I < n`) stage `0` equals `((I - 1) (a - b)^T c + (a - b)^T A c) / n ^ 3`, so
  `n ≥ 3` also requires `a^T c = 1 / 2` (`n ≤ 2` needs only `(a - b)^T A c = 0`).
- Proof of `\label{orderthm}` item 4 displays `n = 3` coefficients at `n = 2`, writes `13 / 351`
  for `13 / 324`, and omits `{b^{(n)}}^T (M^{(n)})^2 c^{(n)}` (zero once `b_0 (a^T c - 1/2) = 0`);
  item 5 cites item 4 rather than item 3 of `\label{lema2}` for `{b^{(n)}}^T A^{(n)} M^{(n)}`.
-/

@[expose] public section
namespace Papers.arxiv_2607_06788
open _root_.ButcherTree _root_.ButcherTableau
open scoped Matrix
namespace ButcherTableau
section RKRLSOrderDef
variable {s : ℕ}
/-- A Butcher tableau `T` has algebraic RKRLS order `p` if every `n`-step composed RKRLS tableau
`rkrlsComposedTableau T n` (`2 ≤ n`) satisfies `IsOrder p`. -/
def IsRKRLSOrder (T : ButcherTableau s) (p : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → (rkrlsComposedTableau T n).IsOrder p
lemma isRKRLSOrder_def (T : ButcherTableau s) (p : ℕ) :
    IsRKRLSOrder T p = (∀ n : ℕ, 2 ≤ n → (rkrlsComposedTableau T n).IsOrder p) := rfl
@[simp, grind =] lemma isRKRLSOrder_iff {T : ButcherTableau s} {p : ℕ} :
    IsRKRLSOrder T p ↔ ∀ n : ℕ, 2 ≤ n → (rkrlsComposedTableau T n).IsOrder p := Iff.rfl
/-- Downward monotonicity of `ButcherTableau.IsRKRLSOrder`. -/
theorem IsRKRLSOrder.mono {T : ButcherTableau s} {p q : ℕ} (h : IsRKRLSOrder T q) (hpq : p ≤ q) :
    IsRKRLSOrder T p := fun n hn ↦ (h n hn).mono hpq
/-- Extracting `(rkrlsComposedTableau T n).IsOrder p` for `2 ≤ n` from `IsRKRLSOrder T p`. -/
theorem IsRKRLSOrder.isOrder_rkrlsComposedTableau {T : ButcherTableau s} {p : ℕ}
    (h : IsRKRLSOrder T p) {n : ℕ} (hn : 2 ≤ n) : (rkrlsComposedTableau T n).IsOrder p := h n hn
/-- Algebraic RKRLS order `0` holds unconditionally for every Butcher tableau. -/
theorem isRKRLSOrder_zero_iff (T : ButcherTableau s) : IsRKRLSOrder T 0 ↔ True := by
  simp only [isRKRLSOrder_iff, iff_true]; exact fun n _ ↦ (isOrder_zero_iff _).mpr trivial

end RKRLSOrderDef

section BlockHelpers
private lemma divNat_fpe {n s : ℕ} (I : Fin n) (si : Fin s) :
    (finProdFinEquiv (I, si)).divNat = I := (Prod.ext_iff.mp (finProdFinEquiv.left_inv (I, si))).1
private lemma modNat_fpe {n s : ℕ} (I : Fin n) (si : Fin s) :
    (finProdFinEquiv (I, si)).modNat = si := (Prod.ext_iff.mp (finProdFinEquiv.left_inv (I, si))).2
private lemma sum_fin_mul {n s : ℕ} (g : Fin (n * s) → ℝ) :
    (∑ i : Fin (n * s), g i) = ∑ I : Fin n, ∑ si : Fin s, g (finProdFinEquiv (I, si)) := by
  rw [← Fintype.sum_prod_type']; exact (Equiv.sum_comp finProdFinEquiv g).symm
private lemma fpe_zero {n s : ℕ} [NeZero s] (k : Fin n) : finProdFinEquiv (k, (0 : Fin s)) =
    ⟨k.1 * s, Nat.mul_lt_mul_of_pos_right k.isLt (NeZero.pos s)⟩ := by
  ext; let x := finProdFinEquiv (k, (0 : Fin s))
  have hd : x.divNat.1 * s + x.modNat.1 = x.1 := Nat.div_add_mod' x.1 s
  rw [← hd, divNat_fpe, modNat_fpe, Fin.val_zero, add_zero]
private lemma rw_weights_eq {s : ℕ} (T : ButcherTableau s) (n : ℕ) :
    (rkrlsComposedTableau T n).weights = (composedTableau T n).weights := by
  ext i; rw [rkrlsComposedTableau_weights_apply, composedTableau_weights_apply]
private lemma rw_nodes_eq {s : ℕ} (T : ButcherTableau s) (n : ℕ) :
    (rkrlsComposedTableau T n).nodes = (composedTableau T n).nodes := by
  ext i; rw [rkrlsComposedTableau_nodes_apply, composedTableau_nodes_apply]
private lemma ite_div_r (p : Prop) [Decidable p] (a c : ℝ) :
    (if p then a / c else 0) = (if p then a else 0) / c := by split_ifs <;> simp
private lemma sum_fin_lt_eq {n : ℕ} (k : Fin n) (f : ℕ → ℝ) :
    (∑ J : Fin n, if J < k then f J.1 else 0) = ∑ J ∈ Finset.range k.1, f J := by
  simp_rw [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun J ↦ if J < k.1 then f J else 0) n, ← Finset.sum_filter]
  have hf : (Finset.range n).filter (· < k.1) = Finset.range k.1 := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans h k.isLt, h⟩⟩
  rw [hf]
private lemma sum_fin_gt_c {n : ℕ} (k : Fin n) (c : ℝ) :
    (∑ J : Fin n, if k < J then c else 0) = ((n - 1 - k.1 : ℕ) : ℝ) * c := by
  simp_rw [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun J ↦ if k.1 < J then c else 0) n, ← Finset.sum_filter]
  have hf : (Finset.range n).filter (k.1 < ·) = Finset.Ico (k.1 + 1) n := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hf, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show n - (k.1 + 1) = n - 1 - k.1 by omega]
private lemma sum_fin_pred_c {n : ℕ} (c : ℝ) :
    (∑ J : Fin n, if J.1 + 1 < n then c else 0) = ((n - 1 : ℕ) : ℝ) * c := by
  cases n with | zero => simp | succ m => rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
private lemma sum_stage0_pos {n s : ℕ} [NeZero s] (x : ℝ) :
    (∑ i : Fin (n * s), if 0 < i.divNat.1 ∧ i.modNat.1 = 0 then x else 0) =
      ((n - 1 : ℕ) : ℝ) * x := by
  rw [sum_fin_mul]
  have hi : ∀ J : Fin n, (∑ si : Fin s, if 0 < (finProdFinEquiv (J, si)).divNat.1 ∧
        (finProdFinEquiv (J, si)).modNat.1 = 0 then x else 0) = if 0 < J.1 then x else 0 :=
    fun J ↦ by
      simp only [divNat_fpe, modNat_fpe]; rw [Finset.sum_eq_single (0 : Fin s)]
      · simp
      · intro b _ hb; simp [show b.1 ≠ 0 from fun h ↦ hb (Fin.ext h)]
      · intro hm; exact (hm (Finset.mem_univ 0)).elim
  simp_rw [hi]; cases n with | zero => simp | succ m => rw [Fin.sum_univ_succ]; simp
private lemma sum_fin_div_pow {n s m : ℕ} (F : ℕ → Fin s → ℝ) :
    (∑ i : Fin (n * s), F i.divNat.1 i.modNat / (n : ℝ) ^ m) =
      (∑ J ∈ Finset.range n, ∑ sj : Fin s, F J sj) / (n : ℝ) ^ m := by
  rw [sum_fin_mul]; simp only [divNat_fpe, modNat_fpe, ← Finset.sum_div]
  rw [← Fin.sum_univ_eq_sum_range (fun J ↦ ∑ sj : Fin s, F J sj) n]
private lemma sum_w_mul_c {s : ℕ} (w f : Fin s → ℝ) (k : ℝ) :
    (∑ j : Fin s, w j * (k * f j)) = k * (∑ j, w j * f j) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_poly2 {s : ℕ} (w v₀ v₁ v₂ : Fin s → ℝ) (J : ℝ) :
    (∑ sj : Fin s, w sj * (J ^ 2 * v₂ sj + J * v₁ sj + v₀ sj)) =
      J ^ 2 * (∑ sj, w sj * v₂ sj) + J * (∑ sj, w sj * v₁ sj) + (∑ sj, w sj * v₀ sj) := by
  have h : ∀ sj, w sj * (J ^ 2 * v₂ sj + J * v₁ sj + v₀ sj) =
      J ^ 2 * (w sj * v₂ sj) + J * (w sj * v₁ sj) + w sj * v₀ sj := fun _ ↦ by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
private lemma sum_poly3 {s : ℕ} (w v₀ v₁ v₂ v₃ : Fin s → ℝ) (J : ℝ) :
    (∑ sj : Fin s, w sj * (J ^ 3 * v₃ sj + J ^ 2 * v₂ sj + J * v₁ sj + v₀ sj)) =
      J ^ 3 * (∑ sj, w sj * v₃ sj) + J ^ 2 * (∑ sj, w sj * v₂ sj) +
        J * (∑ sj, w sj * v₁ sj) + (∑ sj, w sj * v₀ sj) := by
  have h : ∀ sj, w sj * (J ^ 3 * v₃ sj + J ^ 2 * v₂ sj + J * v₁ sj + v₀ sj) =
      J ^ 3 * (w sj * v₃ sj) + J ^ 2 * (w sj * v₂ sj) + J * (w sj * v₁ sj) + w sj * v₀ sj :=
    fun _ ↦ by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
private lemma sum_pow_sub (n m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ J : ℕ, f J = (((J + 1 : ℕ) : ℝ) ^ m - (J : ℝ) ^ m) / (m : ℝ)) (hm : 1 ≤ m) :
    (∑ J ∈ Finset.range n, f J) = (n : ℝ) ^ m / (m : ℝ) := by
  simp_rw [hf, ← Finset.sum_div, Finset.sum_range_sub (fun k ↦ (k : ℝ) ^ m) n]
  simp [Nat.ne_of_gt hm]
private lemma sum_sub_mul_pow_diff (n m : ℕ) (hm : 1 ≤ m) :
    (∑ J ∈ Finset.range n, ((n - 1 - J : ℕ) : ℝ) * (((J + 1 : ℕ) : ℝ) ^ m - (J : ℝ) ^ m)) =
      ∑ J ∈ Finset.range n, (J : ℝ) ^ m := by
  let g : ℕ → ℝ := fun k ↦ ((n : ℝ) - (k : ℝ)) * (k : ℝ) ^ m
  have ht : (∑ J ∈ Finset.range n, (g (J + 1) - g J)) = 0 := by
    rw [Finset.sum_range_sub g n]; simp [g, Nat.ne_of_gt hm]
  have hid : ∀ J ∈ Finset.range n, ((n - 1 - J : ℕ) : ℝ) * (((J + 1 : ℕ) : ℝ) ^ m -
      (J : ℝ) ^ m) = (g (J + 1) - g J) + (J : ℝ) ^ m := fun J hJ ↦ by
    have hJn : J + 1 ≤ n := Finset.mem_range.mp hJ
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only [g]; push_cast; ring
  rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, ht, zero_add]
private lemma solve_two_step {n₁ n₂ k : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hne : n₁ ≠ n₂)
    {X Y : ℝ} (h1 : X / (n₁ : ℝ) ^ k + ((n₁ - 1 : ℕ) : ℝ) / (n₁ : ℝ) ^ (k + 1) * Y = 0)
    (h2 : X / (n₂ : ℝ) ^ k + ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) ^ (k + 1) * Y = 0) :
    X = 0 ∧ Y = 0 := by
  have hc : ∀ m : ℕ, 1 ≤ m → X / (m : ℝ) ^ k + ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ (k + 1) * Y = 0 →
      (m : ℝ) * X + ((m : ℝ) - 1) * Y = 0 := fun m hm h ↦ by
    have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp : (m : ℝ) ^ k ≠ 0 := pow_ne_zero k hmr
    have hm' := congrArg (· * (m : ℝ) ^ (k + 1)) h
    rw [zero_mul, add_mul, Nat.cast_sub hm, Nat.cast_one, pow_succ] at hm'
    have e1 : X / (m : ℝ) ^ k * ((m : ℝ) ^ k * (m : ℝ)) = (m : ℝ) * X := by field_simp [hp, hmr]
    have e2 : ((m : ℝ) - 1) / ((m : ℝ) ^ k * (m : ℝ)) * Y * ((m : ℝ) ^ k * (m : ℝ)) =
        ((m : ℝ) - 1) * Y := by field_simp [hp, hmr]
    linarith
  have h1' := hc n₁ hn₁ h1; have h2' := hc n₂ hn₂ h2
  have hd : (n₁ : ℝ) - (n₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  have hX0 : ((n₁ : ℝ) - (n₂ : ℝ)) * X = 0 := by
    linear_combination ((n₁ : ℝ) - 1) * h2' - ((n₂ : ℝ) - 1) * h1'
  have hY0 : ((n₂ : ℝ) - (n₁ : ℝ)) * Y = 0 := by
    linear_combination (n₁ : ℝ) * h2' - (n₂ : ℝ) * h1'
  exact ⟨(mul_eq_zero.mp hX0).resolve_left hd,
    (mul_eq_zero.mp hY0).resolve_left (fun h ↦ hd (by linarith))⟩
end BlockHelpers

section ComposedOrderEquiv
variable {s : ℕ}

private lemma sum_w_mulVec {m : ℕ} (T : ButcherTableau m) (v : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, T.weights i * T.matrix i j * v j) =
      ∑ i : Fin m, T.weights i * (T.matrix *ᵥ v) i :=
  Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
private lemma sum_w_vecMul {m : ℕ} (T : ButcherTableau m) (v : Fin m → ℝ) :
    (∑ i : Fin m, T.weights i * (T.matrix *ᵥ v) i) =
      ∑ j : Fin m, (T.weights ᵥ* T.matrix) j * v j := Matrix.dotProduct_mulVec T.weights T.matrix v
private lemma c_mulVec (T : ButcherTableau s) (n : ℕ) (v : Fin (n * s) → ℝ) (i : Fin (n * s)) :
    ((composedTableau T n).matrix *ᵥ v) i =
      ((∑ K : Fin n, if K < i.divNat then ∑ sk, T.weights sk * v (finProdFinEquiv (K, sk)) else 0)
        + ∑ sk, T.matrix i.modNat sk * v (finProdFinEquiv (i.divNat, sk))) / (n : ℝ) := by
  simp only [Matrix.mulVec, dotProduct]; rw [sum_fin_mul]
  have hb : ∀ K : Fin n, (∑ sk, (composedTableau T n).matrix i (finProdFinEquiv (K, sk)) *
        v (finProdFinEquiv (K, sk))) =
      (if K < i.divNat then (∑ sk, T.weights sk * v (finProdFinEquiv (K, sk))) / n else 0) +
        (if K = i.divNat then (∑ sk, T.matrix i.modNat sk * v (finProdFinEquiv (K, sk))) / n
          else 0) := fun K ↦ by
    simp_rw [composedTableau_matrix_apply, divNat_fpe, modNat_fpe]
    by_cases hlt : K < i.divNat
    · simp_rw [ite_eq_left hlt, ite_eq_right hlt.ne, add_zero, div_mul_eq_mul_div, ← Finset.sum_div]
    · by_cases heq : K = i.divNat
      · simp_rw [ite_eq_right hlt, ite_eq_left heq, zero_add, div_mul_eq_mul_div, ← Finset.sum_div]
      · simp_rw [ite_eq_right hlt, ite_eq_right heq, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [hb, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun K _ ↦ ite_div_r (K < i.divNat) _ _, ← Finset.sum_div, ← add_div]
private lemma c_mulVec_c {T : ButcherTableau s} (ho2 : T.IsOrderTwo) (hnc : T.IsNodeConsistent)
    (n : ℕ) (i : Fin (n * s)) :
    ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes) i =
      ((i.divNat.1 : ℝ) ^ 2 / 2 + (i.divNat.1 : ℝ) * T.nodes i.modNat +
        (T.matrix *ᵥ T.nodes) i.modNat) / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.divNat.isLt; omega)
  rw [c_mulVec]
  have hlt : ∀ K : Fin n, (∑ sk, T.weights sk * (composedTableau T n).nodes
      (finProdFinEquiv (K, sk))) = ((K.1 : ℝ) + 1 / 2) / (n : ℝ) := fun K ↦ by
    simp only [composedTableau_nodes_apply, divNat_fpe, modNat_fpe, mul_div_assoc',
      ← Finset.sum_div, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      isOrderOne_iff.mp ho2.isOrderOne, (isOrderTwo_iff.mp ho2).2, one_mul]
  have hcur : (∑ sk, T.matrix i.modNat sk * (composedTableau T n).nodes
      (finProdFinEquiv (i.divNat, sk))) =
      ((i.divNat.1 : ℝ) * T.nodes i.modNat + (T.matrix *ᵥ T.nodes) i.modNat) / (n : ℝ) := by
    simp only [composedTableau_nodes_apply, divNat_fpe, modNat_fpe, mul_div_assoc',
      ← Finset.sum_div, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← isNodeConsistent_iff.mp hnc i.modNat]
    congr 1; rw [mul_comm]; rfl
  have hrg : (∑ K : Fin n, if K < i.divNat then ((K.1 : ℝ) + 1 / 2) / (n : ℝ) else 0) =
      ((i.divNat.1 : ℝ) ^ 2 / 2) / (n : ℝ) := by
    rw [Finset.sum_congr rfl fun K _ ↦ ite_div_r (K < i.divNat) _ _, ← Finset.sum_div,
      sum_fin_lt_eq i.divNat (fun K ↦ (K : ℝ) + 1 / 2),
      sum_pow_sub _ 2 _ (fun J ↦ by push_cast; ring) (by omega)]; norm_num
  simp_rw [hlt]; rw [hrg, hcur]; field_simp [hn0]; ring
private lemma c_mulVec_quad {T : ButcherTableau s} (ho1 : T.IsOrderOne) (hnc : T.IsNodeConsistent)
    (n : ℕ) (v : Fin (n * s) → ℝ) (g₀ g₁ : Fin s → ℝ) (a : ℝ)
    (hv : ∀ J : Fin n, ∀ sj : Fin s, v (finProdFinEquiv (J, sj)) =
      ((J.1 : ℝ) ^ 2 * a + (J.1 : ℝ) * g₁ sj + g₀ sj) / (n : ℝ) ^ 2)
    (hg1 : (∑ sj, T.weights sj * g₁ sj) = a) (hg0 : (∑ sj, T.weights sj * g₀ sj) = a / 3)
    (i : Fin (n * s)) : ((composedTableau T n).matrix *ᵥ v) i =
      ((i.divNat.1 : ℝ) ^ 3 * (a / 3) + (i.divNat.1 : ℝ) ^ 2 * a * T.nodes i.modNat +
        (i.divNat.1 : ℝ) * (T.matrix *ᵥ g₁) i.modNat + (T.matrix *ᵥ g₀) i.modNat) / (n : ℝ) ^ 3 :=
  by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.divNat.isLt; omega)
    rw [c_mulVec]
    have hlt : ∀ K : Fin n, (∑ sk, T.weights sk * v (finProdFinEquiv (K, sk))) =
        (a * ((K.1 : ℝ) ^ 2 + (K.1 : ℝ) + 1 / 3)) / (n : ℝ) ^ 2 := fun K ↦ by
      simp_rw [hv K, mul_div_assoc', ← Finset.sum_div]
      rw [sum_poly2 T.weights g₀ g₁ (fun _ ↦ a) (K.1 : ℝ), hg0, hg1, ← Finset.sum_mul,
        isOrderOne_iff.mp ho1]; congr 1; ring
    have hcur : (∑ sk, T.matrix i.modNat sk * v (finProdFinEquiv (i.divNat, sk))) =
        ((i.divNat.1 : ℝ) ^ 2 * a * T.nodes i.modNat + (i.divNat.1 : ℝ) *
          (T.matrix *ᵥ g₁) i.modNat + (T.matrix *ᵥ g₀) i.modNat) / (n : ℝ) ^ 2 := by
      simp_rw [hv i.divNat, mul_div_assoc', ← Finset.sum_div]
      rw [sum_poly2 (T.matrix i.modNat) g₀ g₁ (fun _ ↦ a) (i.divNat.1 : ℝ), ← Finset.sum_mul,
        ← isNodeConsistent_iff.mp hnc i.modNat]; simp only [Matrix.mulVec, dotProduct]; ring
    have hrg : (∑ K : Fin n, if K < i.divNat then
          (a * ((K.1 : ℝ) ^ 2 + (K.1 : ℝ) + 1 / 3)) / (n : ℝ) ^ 2 else 0) =
        (a * ((i.divNat.1 : ℝ) ^ 3 / 3)) / (n : ℝ) ^ 2 := by
      rw [Finset.sum_congr rfl fun K _ ↦ ite_div_r (K < i.divNat) _ _, ← Finset.sum_div,
        sum_fin_lt_eq i.divNat (fun K ↦ a * ((K : ℝ) ^ 2 + (K : ℝ) + 1 / 3)), ← Finset.mul_sum,
        sum_pow_sub _ 3 _ (fun J ↦ by push_cast; ring) (by omega)]; norm_num
    simp_rw [hlt]; rw [hrg, hcur]; field_simp [hn0]; ring
private lemma c_mulVec_c2 {T : ButcherTableau s} (ho3 : T.IsOrderThree) (hnc : T.IsNodeConsistent)
    (n : ℕ) (i : Fin (n * s)) :
    ((composedTableau T n).matrix *ᵥ (fun j ↦ (composedTableau T n).nodes j ^ 2)) i =
      ((i.divNat.1 : ℝ) ^ 3 / 3 + (i.divNat.1 : ℝ) ^ 2 * T.nodes i.modNat +
        2 * (i.divNat.1 : ℝ) * (T.matrix *ᵥ T.nodes) i.modNat +
        (T.matrix *ᵥ (fun k ↦ T.nodes k ^ 2)) i.modNat) / (n : ℝ) ^ 3 := by
  have hq := c_mulVec_quad ho3.isOrderOne hnc n (fun j ↦ (composedTableau T n).nodes j ^ 2)
    (fun k ↦ T.nodes k ^ 2) (fun k ↦ 2 * T.nodes k) 1
    (fun J sj ↦ by simp [composedTableau_nodes_apply, divNat_fpe, modNat_fpe]; ring)
    (by rw [sum_w_mul_c, (isOrderTwo_iff.mp ho3.isOrderTwo).2]; norm_num)
    (by rw [(isOrderThree_iff.mp ho3).2.1]) i
  have hlin : (T.matrix *ᵥ (fun k ↦ 2 * T.nodes k)) i.modNat = 2 * (T.matrix *ᵥ T.nodes) i.modNat :=
    by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  rw [hq, hlin]; ring
private lemma c_mulVec_Ac {T : ButcherTableau s} (ho3 : T.IsOrderThree) (hnc : T.IsNodeConsistent)
    (n : ℕ) (i : Fin (n * s)) :
    ((composedTableau T n).matrix *ᵥ
        ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes)) i =
      ((i.divNat.1 : ℝ) ^ 3 / 6 + (i.divNat.1 : ℝ) ^ 2 / 2 * T.nodes i.modNat +
        (i.divNat.1 : ℝ) * (T.matrix *ᵥ T.nodes) i.modNat +
        (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i.modNat) / (n : ℝ) ^ 3 := by
  have hq := c_mulVec_quad ho3.isOrderOne hnc n
    ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes) (T.matrix *ᵥ T.nodes) T.nodes
    (1 / 2) (fun J sj ↦ by rw [c_mulVec_c ho3.isOrderTwo hnc, divNat_fpe, modNat_fpe]; ring)
    (by rw [(isOrderTwo_iff.mp ho3.isOrderTwo).2])
    (by rw [← sum_w_mulVec, (isOrderThree_iff.mp ho3).2.2]; norm_num) i
  rw [hq]; ring
private lemma w_vecMul_c (T : ButcherTableau s) (n : ℕ) (i : Fin (n * s)) :
    ((composedTableau T n).weights ᵥ* (composedTableau T n).matrix) i =
      (((n - 1 - i.divNat.1 : ℕ) : ℝ) * (∑ sj : Fin s, T.weights sj) * T.weights i.modNat +
        (T.weights ᵥ* T.matrix) i.modNat) / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.divNat.isLt; omega)
  change (∑ j, (composedTableau T n).weights j * (composedTableau T n).matrix j i) = _
  rw [sum_fin_mul]
  have hb : ∀ J : Fin n, (∑ sj, (composedTableau T n).weights (finProdFinEquiv (J, sj)) *
        (composedTableau T n).matrix (finProdFinEquiv (J, sj)) i) =
      (if i.divNat < J then ((∑ sj, T.weights sj) * T.weights i.modNat) / (n : ℝ) ^ 2 else 0) +
        (if J = i.divNat then (T.weights ᵥ* T.matrix) i.modNat / (n : ℝ) ^ 2 else 0) :=
    fun J ↦ by
      simp_rw [composedTableau_weights_apply, composedTableau_matrix_apply, divNat_fpe, modNat_fpe]
      by_cases hlt : i.divNat < J
      · rw [ite_eq_left hlt, ite_eq_right hlt.ne', add_zero]
        simp_rw [ite_eq_left hlt, div_mul_div_comm, ← sq, ← Finset.sum_div, ← Finset.sum_mul]
      · by_cases heq : J = i.divNat
        · subst heq; rw [ite_eq_right hlt, ite_eq_left rfl, zero_add]
          have ht : ∀ sj, T.weights sj / ↑n * (if i.divNat < i.divNat then T.weights i.modNat / ↑n
              else if i.divNat = i.divNat then T.matrix sj i.modNat / ↑n else 0) =
              T.weights sj * T.matrix sj i.modNat / (n : ℝ) ^ 2 := fun sj ↦ by
            rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]; ring
          rw [Finset.sum_congr rfl fun sj _ ↦ ht sj, ← Finset.sum_div]; rfl
        · rw [ite_eq_right hlt, ite_eq_right heq, add_zero]
          refine Finset.sum_eq_zero fun sj _ ↦ ?_
          rw [ite_eq_right hlt, ite_eq_right (fun h ↦ heq h.symm), mul_zero]
  simp_rw [hb, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun J _ ↦ ite_div_r (i.divNat < J) _ _, ← Finset.sum_div,
    sum_fin_gt_c i.divNat ((∑ sj, T.weights sj) * T.weights i.modNat)]; field_simp [hn0]
private lemma c_sum_tele (T : ButcherTableau s) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (c₀ X : ℝ) (f : Fin (n * s) → ℝ) (F : ℕ → Fin s → ℝ)
    (hf : ∀ i : Fin (n * s), f i = F i.divNat.1 i.modNat / (n : ℝ) ^ (m - 1))
    (hF : ∀ J ∈ Finset.range n, (∑ sj : Fin s, T.weights sj * F J sj) =
      c₀ * (((J + 1 : ℕ) : ℝ) ^ m - (J : ℝ) ^ m) + (X - c₀)) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i * f i) =
      c₀ + (X - c₀) / (n : ℝ) ^ (m - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ i, (composedTableau T n).weights i * f i =
      (T.weights i.modNat * F i.divNat.1 i.modNat) / (n : ℝ) ^ m := fun i ↦ by
    rw [composedTableau_weights_apply, hf, div_mul_div_comm, ← pow_succ', Nat.sub_add_cancel hm]
  rw [Finset.sum_congr rfl fun i _ ↦ hrew i, sum_fin_div_pow (fun J sj ↦ T.weights sj * F J sj),
    Finset.sum_congr rfl hF, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub (fun k ↦ (k : ℝ) ^ m) n, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_zero, zero_pow (by omega), sub_zero,
    show (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm]]
  field_simp [hn0, pow_ne_zero (m - 1) hn0]
private lemma c_sum_poly2 (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (c₀ : ℝ)
    (f : Fin (n * s) → ℝ) (v₀ v₁ v₂ : Fin s → ℝ)
    (hf : ∀ i : Fin (n * s), f i = ((i.divNat.1 : ℝ) ^ 2 * v₂ i.modNat +
      (i.divNat.1 : ℝ) * v₁ i.modNat + v₀ i.modNat) / (n : ℝ) ^ 2)
    (h2 : (∑ sj, T.weights sj * v₂ sj) = 3 * c₀) (h1 : (∑ sj, T.weights sj * v₁ sj) = 3 * c₀) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i * f i) =
      c₀ + ((∑ sj, T.weights sj * v₀ sj) - c₀) / (n : ℝ) ^ 2 :=
  c_sum_tele T hn (by omega : 1 ≤ 3) c₀ _ f (fun J sj ↦ (J : ℝ) ^ 2 * v₂ sj +
    (J : ℝ) * v₁ sj + v₀ sj) hf (fun J _ ↦ by rw [sum_poly2, h1, h2]; push_cast; ring)
private lemma c_sum_poly3 (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (c₀ : ℝ)
    (f : Fin (n * s) → ℝ) (v₀ v₁ v₂ v₃ : Fin s → ℝ)
    (hf : ∀ i : Fin (n * s), f i = ((i.divNat.1 : ℝ) ^ 3 * v₃ i.modNat +
      (i.divNat.1 : ℝ) ^ 2 * v₂ i.modNat + (i.divNat.1 : ℝ) * v₁ i.modNat + v₀ i.modNat) /
      (n : ℝ) ^ 3)
    (h3 : (∑ sj, T.weights sj * v₃ sj) = 4 * c₀) (h2 : (∑ sj, T.weights sj * v₂ sj) = 6 * c₀)
    (h1 : (∑ sj, T.weights sj * v₁ sj) = 4 * c₀) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i * f i) =
      c₀ + ((∑ sj, T.weights sj * v₀ sj) - c₀) / (n : ℝ) ^ 3 :=
  c_sum_tele T hn (by omega : 1 ≤ 4) c₀ _ f (fun J sj ↦ (J : ℝ) ^ 3 * v₃ sj +
    (J : ℝ) ^ 2 * v₂ sj + (J : ℝ) * v₁ sj + v₀ sj) hf
    (fun J _ ↦ by rw [sum_poly3, h1, h2, h3]; push_cast; ring)
/-- For `1 ≤ n`, `composedTableau T n` has Butcher-tree order `1` iff `T` has order `1`. -/
theorem isOrder_one_composedTableau_iff {T : ButcherTableau s} {n : ℕ} (hn : 1 ≤ n) :
    (composedTableau T n).IsOrder 1 ↔ T.IsOrder 1 := by
  rw [isOrder_one_iff_isOrderOne, isOrder_one_iff_isOrderOne, isOrderOne_iff, isOrderOne_iff,
    sum_fin_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [composedTableau_weights_apply, modNat_fpe, ← Finset.sum_div, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]; rw [mul_div_cancel_left₀ _ hn0]
private lemma c_sum_bc (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (ho1 : T.IsOrderOne) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i * (composedTableau T n).nodes i) =
      1 / 2 + ((∑ j : Fin s, T.weights j * T.nodes j) - 1 / 2) / (n : ℝ) := by
  have h := c_sum_tele T hn (by omega : 1 ≤ 2) (1 / 2) (∑ j, T.weights j * T.nodes j)
    (composedTableau T n).nodes (fun J sj ↦ (J : ℝ) + T.nodes sj)
    (fun i ↦ by rw [composedTableau_nodes_apply]; norm_num)
    (fun J _ ↦ by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      isOrderOne_iff.mp ho1, one_mul]; push_cast; ring)
  simpa using h
/-- For `1 ≤ n` and node-consistent `T`, `composedTableau T n` has order `2` iff `T` has order
`2`. -/
theorem isOrder_two_composedTableau_iff {T : ButcherTableau s} {n : ℕ} (hn : 1 ≤ n)
    (hnc : T.IsNodeConsistent) : (composedTableau T n).IsOrder 2 ↔ T.IsOrder 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ho1 := (isOrder_one_iff_isOrderOne T).mp
      ((isOrder_one_composedTableau_iff hn).mp (h.mono (by omega)))
    have h2C := (isOrder_two_iff_isOrderTwo (isNodeConsistent_composedTableau hnc ho1 hn)).mp h
    rw [isOrder_two_iff_isOrderTwo hnc, isOrderTwo_iff]; refine ⟨ho1, ?_⟩
    have heq := (isOrderTwo_iff.mp h2C).2; rw [c_sum_bc T hn ho1] at heq
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (add_eq_left.mp heq)).resolve_right
      (Nat.cast_ne_zero.mpr (by omega)))
  · have ho2 := (isOrder_two_iff_isOrderTwo hnc).mp h
    rw [isOrder_two_iff_isOrderTwo (isNodeConsistent_composedTableau hnc ho2.isOrderOne hn),
      isOrderTwo_iff]; refine ⟨isOrderOne_composedTableau ho2.isOrderOne hn, ?_⟩
    rw [c_sum_bc T hn ho2.isOrderOne, (isOrderTwo_iff.mp ho2).2]; norm_num
private lemma c_sum_bc2 (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (ho2 : T.IsOrderTwo) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i * (composedTableau T n).nodes i ^ 2) =
      1 / 3 + ((∑ j : Fin s, T.weights j * T.nodes j ^ 2) - 1 / 3) / (n : ℝ) ^ 2 :=
  c_sum_poly2 T hn (1 / 3) _ (fun k ↦ T.nodes k ^ 2) (fun k ↦ 2 * T.nodes k) (fun _ ↦ 1)
    (fun i ↦ by rw [composedTableau_nodes_apply]; ring)
    (by simp [isOrderOne_iff.mp ho2.isOrderOne])
    (by rw [sum_w_mul_c, (isOrderTwo_iff.mp ho2).2]; norm_num)
private lemma c_sum_bAc (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (ho2 : T.IsOrderTwo)
    (hnc : T.IsNodeConsistent) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i *
        ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes) i) =
      1 / 6 + ((∑ j : Fin s, T.weights j * (T.matrix *ᵥ T.nodes) j) - 1 / 6) / (n : ℝ) ^ 2 :=
  c_sum_poly2 T hn (1 / 6) _ (T.matrix *ᵥ T.nodes) T.nodes (fun _ ↦ 1 / 2)
    (fun i ↦ by rw [c_mulVec_c ho2 hnc]; ring)
    (by simp_rw [← Finset.sum_mul, isOrderOne_iff.mp ho2.isOrderOne]; norm_num)
    (by rw [(isOrderTwo_iff.mp ho2).2]; norm_num)
/-- For `1 ≤ n` and node-consistent `T`, `composedTableau T n` has order `3` iff `T` has order
`3`. -/
theorem isOrder_three_composedTableau_iff {T : ButcherTableau s} {n : ℕ} (hn : 1 ≤ n)
    (hnc : T.IsNodeConsistent) : (composedTableau T n).IsOrder 3 ↔ T.IsOrder 3 := by
  have hp2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ho2 := (isOrder_two_iff_isOrderTwo hnc).mp
      ((isOrder_two_composedTableau_iff hn hnc).mp (h.mono (by omega)))
    have h3C := (isOrder_three_iff_isOrderThree
      (isNodeConsistent_composedTableau hnc ho2.isOrderOne hn)).mp h
    rw [isOrder_three_iff_isOrderThree hnc, isOrderThree_iff]; refine ⟨ho2, ?_, ?_⟩
    · have hsq := (isOrderThree_iff.mp h3C).2.1; rw [c_sum_bc2 T hn ho2] at hsq
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hp2)
    · have ht := (isOrderThree_iff.mp h3C).2.2; rw [sum_w_mulVec, c_sum_bAc T hn ho2 hnc] at ht
      rw [sum_w_mulVec]; exact sub_eq_zero.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hp2)
  · have ho3 := (isOrder_three_iff_isOrderThree hnc).mp h
    have hncC := isNodeConsistent_composedTableau hnc ho3.isOrderOne hn
    rw [isOrder_three_iff_isOrderThree hncC, isOrderThree_iff]
    refine ⟨(isOrder_two_iff_isOrderTwo hncC).mp ((isOrder_two_composedTableau_iff hn hnc).mpr
      ((isOrder_two_iff_isOrderTwo hnc).mpr ho3.isOrderTwo)), ?_, ?_⟩
    · rw [c_sum_bc2 T hn ho3.isOrderTwo, (isOrderThree_iff.mp ho3).2.1]; norm_num
    · rw [sum_w_mulVec, c_sum_bAc T hn ho3.isOrderTwo hnc, ← sum_w_mulVec,
        (isOrderThree_iff.mp ho3).2.2]; norm_num
private lemma c_sum_bc3 (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (ho3 : T.IsOrderThree) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i * (composedTableau T n).nodes i ^ 3) =
      1 / 4 + ((∑ j : Fin s, T.weights j * T.nodes j ^ 3) - 1 / 4) / (n : ℝ) ^ 3 :=
  c_sum_poly3 T hn (1 / 4) _ (fun k ↦ T.nodes k ^ 3) (fun k ↦ 3 * T.nodes k ^ 2)
    (fun k ↦ 3 * T.nodes k) (fun _ ↦ 1) (fun i ↦ by rw [composedTableau_nodes_apply]; ring)
    (by simp [isOrderOne_iff.mp ho3.isOrderOne])
    (by rw [sum_w_mul_c, (isOrderTwo_iff.mp ho3.isOrderTwo).2]; norm_num)
    (by rw [sum_w_mul_c, (isOrderThree_iff.mp ho3).2.1]; norm_num)
private lemma c_sum_bAc2 (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (ho3 : T.IsOrderThree)
    (hnc : T.IsNodeConsistent) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i *
        ((composedTableau T n).matrix *ᵥ (fun j ↦ (composedTableau T n).nodes j ^ 2)) i) =
      1 / 12 + ((∑ j : Fin s, T.weights j * (T.matrix *ᵥ (fun k ↦ T.nodes k ^ 2)) j) - 1 / 12) /
          (n : ℝ) ^ 3 :=
  c_sum_poly3 T hn (1 / 12) _ (T.matrix *ᵥ (fun k ↦ T.nodes k ^ 2))
    (fun k ↦ 2 * (T.matrix *ᵥ T.nodes) k) T.nodes (fun _ ↦ 1 / 3)
    (fun i ↦ by rw [c_mulVec_c2 ho3 hnc]; ring)
    (by simp_rw [← Finset.sum_mul, isOrderOne_iff.mp ho3.isOrderOne]; norm_num)
    (by rw [(isOrderTwo_iff.mp ho3.isOrderTwo).2]; norm_num)
    (by rw [sum_w_mul_c, ← sum_w_mulVec, (isOrderThree_iff.mp ho3).2.2]; norm_num)
private lemma c_sum_bcAc (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (ho3 : T.IsOrderThree)
    (hnc : T.IsNodeConsistent) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i * (composedTableau T n).nodes i *
        ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes) i) =
      1 / 8 + ((∑ j : Fin s, T.weights j * T.nodes j * (T.matrix *ᵥ T.nodes) j) - 1 / 8) /
        (n : ℝ) ^ 3 := by
  have h3 : (∑ sj, T.weights sj * (T.matrix *ᵥ T.nodes) sj) = 1 / 6 := by
    rw [← sum_w_mulVec]; exact (isOrderThree_iff.mp ho3).2.2
  simp_rw [mul_assoc]
  simpa [← mul_assoc] using c_sum_poly3 T hn (1 / 8) (fun i ↦ (composedTableau T n).nodes i *
      ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes) i)
    (fun k ↦ T.nodes k * (T.matrix *ᵥ T.nodes) k) (fun k ↦ T.nodes k ^ 2 + (T.matrix *ᵥ T.nodes) k)
    (fun k ↦ 3 / 2 * T.nodes k) (fun _ ↦ 1 / 2)
    (fun i ↦ by rw [composedTableau_nodes_apply, c_mulVec_c ho3.isOrderTwo hnc]; ring)
    (by simp_rw [← Finset.sum_mul, isOrderOne_iff.mp ho3.isOrderOne]; norm_num)
    (by rw [sum_w_mul_c, (isOrderTwo_iff.mp ho3.isOrderTwo).2]; norm_num)
    (by simp_rw [mul_add, Finset.sum_add_distrib, (isOrderThree_iff.mp ho3).2.1, h3]; norm_num)
private lemma c_sum_bA2c (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (ho3 : T.IsOrderThree)
    (hnc : T.IsNodeConsistent) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i * ((composedTableau T n).matrix *ᵥ
          ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes)) i) =
      1 / 24 + ((∑ j : Fin s, T.weights j * (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) j) - 1 / 24) /
          (n : ℝ) ^ 3 :=
  c_sum_poly3 T hn (1 / 24) _ (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) (T.matrix *ᵥ T.nodes)
    (fun k ↦ 1 / 2 * T.nodes k) (fun _ ↦ 1 / 6)
    (fun i ↦ by rw [c_mulVec_Ac ho3 hnc]; ring)
    (by simp_rw [← Finset.sum_mul, isOrderOne_iff.mp ho3.isOrderOne]; norm_num)
    (by rw [sum_w_mul_c, (isOrderTwo_iff.mp ho3.isOrderTwo).2]; norm_num)
    (by rw [← sum_w_mulVec, (isOrderThree_iff.mp ho3).2.2]; norm_num)
/-- For `1 ≤ n` and node-consistent `T`, `composedTableau T n` has order `4` iff `T` has order
`4`. -/
theorem isOrder_four_composedTableau_iff {T : ButcherTableau s} {n : ℕ} (hn : 1 ≤ n)
    (hnc : T.IsNodeConsistent) : (composedTableau T n).IsOrder 4 ↔ T.IsOrder 4 := by
  have hp3 : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ho3 := (isOrder_three_iff_isOrderThree hnc).mp
      ((isOrder_three_composedTableau_iff hn hnc).mp (h.mono (by omega)))
    have h4C := (isOrder_four_iff (isNodeConsistent_composedTableau hnc ho3.isOrderOne hn)).mp h
    rw [isOrder_four_iff hnc]; refine ⟨ho3, ?_, ?_, ?_, ?_⟩
    · have h1 := h4C.2.1; rw [c_sum_bc3 T hn ho3] at h1
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hp3)
    · have h2 := h4C.2.2.1; rw [c_sum_bAc2 T hn ho3 hnc] at h2
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hp3)
    · have h3 := h4C.2.2.2.1; rw [c_sum_bcAc T hn ho3 hnc] at h3
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hp3)
    · have h4 := h4C.2.2.2.2; rw [c_sum_bA2c T hn ho3 hnc] at h4
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hp3)
  · have ho4 := (isOrder_four_iff hnc).mp h; have ho3 := ho4.1
    have hncC := isNodeConsistent_composedTableau hnc ho3.isOrderOne hn
    rw [isOrder_four_iff hncC]
    refine ⟨(isOrder_three_iff_isOrderThree hncC).mp ((isOrder_three_composedTableau_iff hn hnc).mpr
      ((isOrder_three_iff_isOrderThree hnc).mpr ho3)), ?_, ?_, ?_, ?_⟩
    · rw [c_sum_bc3 T hn ho3, ho4.2.1]; norm_num
    · rw [c_sum_bAc2 T hn ho3 hnc, ho4.2.2.1]; norm_num
    · rw [c_sum_bcAc T hn ho3 hnc, ho4.2.2.2.1]; norm_num
    · rw [c_sum_bA2c T hn ho3 hnc, ho4.2.2.2.2]; norm_num
private lemma order5_dir (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (c₀ : ℝ)
    (f : Fin (n * s) → ℝ) (v₀ v₁ v₂ v₃ v₄ : Fin s → ℝ)
    (hf : ∀ i : Fin (n * s), f i = ((i.divNat.1 : ℝ) ^ 4 * v₄ i.modNat +
      (i.divNat.1 : ℝ) ^ 3 * v₃ i.modNat + (i.divNat.1 : ℝ) ^ 2 * v₂ i.modNat +
      (i.divNat.1 : ℝ) * v₁ i.modNat + v₀ i.modNat) / (n : ℝ) ^ 4)
    (h4 : (∑ sj, T.weights sj * v₄ sj) = 5 * c₀) (h3 : (∑ sj, T.weights sj * v₃ sj) = 10 * c₀)
    (h2 : (∑ sj, T.weights sj * v₂ sj) = 10 * c₀) (h1 : (∑ sj, T.weights sj * v₁ sj) = 5 * c₀)
    (h0 : (∑ sj, T.weights sj * v₀ sj) = c₀) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i * f i) = c₀ := by
  have hs4 : ∀ J : ℝ, (∑ sj, T.weights sj * (J ^ 4 * v₄ sj + J ^ 3 * v₃ sj + J ^ 2 * v₂ sj +
      J * v₁ sj + v₀ sj)) = J ^ 4 * (5 * c₀) + J ^ 3 * (10 * c₀) + J ^ 2 * (10 * c₀) +
      J * (5 * c₀) + c₀ := fun J ↦ by
    have hs : ∀ sj, T.weights sj * (J ^ 4 * v₄ sj + J ^ 3 * v₃ sj + J ^ 2 * v₂ sj + J * v₁ sj +
        v₀ sj) = J ^ 4 * (T.weights sj * v₄ sj) + J ^ 3 * (T.weights sj * v₃ sj) +
        J ^ 2 * (T.weights sj * v₂ sj) + J * (T.weights sj * v₁ sj) +
        T.weights sj * v₀ sj := fun _ ↦ by ring
    simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2, h3, h4]
  simpa using c_sum_tele T hn (by omega : 1 ≤ 5) c₀ c₀ f (fun J sj ↦ (J : ℝ) ^ 4 * v₄ sj +
    (J : ℝ) ^ 3 * v₃ sj + (J : ℝ) ^ 2 * v₂ sj + (J : ℝ) * v₁ sj + v₀ sj) hf
    (fun J _ ↦ by rw [hs4 (J : ℝ)]; push_cast; ring)
private lemma order5_vec (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n) (ho1 : T.IsOrderOne)
    (c₀ : ℝ) (f : Fin (n * s) → ℝ) (v₀ v₁ v₂ v₃ : Fin s → ℝ)
    (hf : ∀ i : Fin (n * s), f i = ((i.divNat.1 : ℝ) ^ 3 * v₃ i.modNat +
      (i.divNat.1 : ℝ) ^ 2 * v₂ i.modNat + (i.divNat.1 : ℝ) * v₁ i.modNat + v₀ i.modNat) /
      (n : ℝ) ^ 3)
    (hb3 : (∑ sj, T.weights sj * v₃ sj) = c₀) (hb2 : (∑ sj, T.weights sj * v₂ sj) = 3 / 2 * c₀)
    (hb1 : (∑ sj, T.weights sj * v₁ sj) = c₀) (hb0 : (∑ sj, T.weights sj * v₀ sj) = c₀ / 4)
    (hA3 : (∑ sj, (T.weights ᵥ* T.matrix) sj * v₃ sj) = c₀ / 2)
    (hA2 : (∑ sj, (T.weights ᵥ* T.matrix) sj * v₂ sj) = c₀ / 2)
    (hA1 : (∑ sj, (T.weights ᵥ* T.matrix) sj * v₁ sj) = c₀ / 4)
    (hA0 : (∑ sj, (T.weights ᵥ* T.matrix) sj * v₀ sj) = c₀ / 20) :
    (∑ i : Fin (n * s), (composedTableau T n).weights i * ((composedTableau T n).matrix *ᵥ f) i) =
      c₀ / 20 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_w_vecMul]
  have hrew : ∀ i, ((composedTableau T n).weights ᵥ* (composedTableau T n).matrix) i * f i =
      (((n - 1 - i.divNat.1 : ℕ) : ℝ) * T.weights i.modNat + (T.weights ᵥ* T.matrix) i.modNat) *
        ((i.divNat.1 : ℝ) ^ 3 * v₃ i.modNat + (i.divNat.1 : ℝ) ^ 2 * v₂ i.modNat +
          (i.divNat.1 : ℝ) * v₁ i.modNat + v₀ i.modNat) / (n : ℝ) ^ 5 := fun i ↦ by
    rw [w_vecMul_c, isOrderOne_iff.mp ho1, mul_one, hf]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hrew i, sum_fin_div_pow (fun J sj ↦
    (((n - 1 - J : ℕ) : ℝ) * T.weights sj + (T.weights ᵥ* T.matrix) sj) *
      ((J : ℝ) ^ 3 * v₃ sj + (J : ℝ) ^ 2 * v₂ sj + (J : ℝ) * v₁ sj + v₀ sj))]
  have hinner : ∀ J ∈ Finset.range n, (∑ sj, (((n - 1 - J : ℕ) : ℝ) * T.weights sj +
      (T.weights ᵥ* T.matrix) sj) * ((J : ℝ) ^ 3 * v₃ sj + (J : ℝ) ^ 2 * v₂ sj +
        (J : ℝ) * v₁ sj + v₀ sj)) = c₀ / 4 * (((n - 1 - J : ℕ) : ℝ) *
      (((J + 1 : ℕ) : ℝ) ^ 4 - (J : ℝ) ^ 4)) + c₀ * ((J : ℝ) ^ 3 / 2 + (J : ℝ) ^ 2 / 2 +
      (J : ℝ) / 4 + 1 / 20) := fun J _ ↦ by
    have hs1 : ∀ sj, (((n - 1 - J : ℕ) : ℝ) * T.weights sj + (T.weights ᵥ* T.matrix) sj) *
        ((J : ℝ) ^ 3 * v₃ sj + (J : ℝ) ^ 2 * v₂ sj + (J : ℝ) * v₁ sj + v₀ sj) =
        ((n - 1 - J : ℕ) : ℝ) * (T.weights sj * ((J : ℝ) ^ 3 * v₃ sj + (J : ℝ) ^ 2 * v₂ sj +
          (J : ℝ) * v₁ sj + v₀ sj)) + (T.weights ᵥ* T.matrix) sj * ((J : ℝ) ^ 3 * v₃ sj +
          (J : ℝ) ^ 2 * v₂ sj + (J : ℝ) * v₁ sj + v₀ sj) := fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun sj _ ↦ hs1 sj, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_poly3, sum_poly3, hb0, hb1, hb2, hb3, hA0, hA1, hA2, hA3]; push_cast; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sub_mul_pow_diff n 4 (by omega), Finset.mul_sum, ← Finset.sum_add_distrib]
  have ht : ∀ J : ℕ, c₀ / 4 * (J : ℝ) ^ 4 + c₀ * ((J : ℝ) ^ 3 / 2 + (J : ℝ) ^ 2 / 2 +
        (J : ℝ) / 4 + 1 / 20) = c₀ / 20 * (((J + 1 : ℕ) : ℝ) ^ 5 - (J : ℝ) ^ 5) :=
    fun _ ↦ by push_cast; ring
  simp_rw [ht, ← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ (k : ℝ) ^ 5) n, Nat.cast_zero,
    zero_pow (by decide : 5 ≠ 0), sub_zero]; field_simp [hn0]

/-- For `1 ≤ n` and node-consistent `T`, `composedTableau T n` has order `5` whenever `T` has
order `5`. -/
theorem isOrder_five_composedTableau {T : ButcherTableau s} {n : ℕ} (hn : 1 ≤ n)
    (hnc : T.IsNodeConsistent) (ho5 : T.IsOrder 5) : (composedTableau T n).IsOrder 5 := by
  have ho5' := (isOrder_five_iff hnc).mp ho5; have ho4 := (isOrder_four_iff hnc).mp ho5'.1
  have ho3 := ho4.1; have ho2 := ho3.isOrderTwo; have ho1 := ho2.isOrderOne
  have hb1 : (∑ sj, T.weights sj) = 1 := isOrderOne_iff.mp ho1
  have hbc : (∑ sj, T.weights sj * T.nodes sj) = 1 / 2 := (isOrderTwo_iff.mp ho2).2
  have hbc2 : (∑ sj, T.weights sj * T.nodes sj ^ 2) = 1 / 3 := (isOrderThree_iff.mp ho3).2.1
  have hbAc : (∑ sj, T.weights sj * (T.matrix *ᵥ T.nodes) sj) = 1 / 6 := by
    rw [← sum_w_mulVec]; exact (isOrderThree_iff.mp ho3).2.2
  have hbc3 := ho4.2.1; have hbAc2 := ho4.2.2.1; have hbcAc := ho4.2.2.2.1
  have hbA2c := ho4.2.2.2.2
  have hbA : ∀ v : Fin s → ℝ, (∑ sj, (T.weights ᵥ* T.matrix) sj * v sj) =
      ∑ sj, T.weights sj * (T.matrix *ᵥ v) sj := fun v ↦ (sum_w_vecMul T v).symm
  have hbA0 : (∑ sj, (T.weights ᵥ* T.matrix) sj) = 1 / 2 := by
    have h1 := hbA (fun _ ↦ 1)
    have hAv : ∀ sj, (T.matrix *ᵥ (fun _ ↦ (1 : ℝ))) sj = T.nodes sj := fun sj ↦ by
      simp [Matrix.mulVec, dotProduct, isNodeConsistent_iff.mp hnc sj]
    simp_rw [mul_one, hAv] at h1; simpa [hbc] using h1
  have hcst : ∀ (w : Fin s → ℝ) (c : ℝ), (∑ sj, w sj * c) = (∑ sj, w sj) * c :=
    fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have had : ∀ w f g : Fin s → ℝ, (∑ sj, w sj * (f sj + g sj)) =
      (∑ sj, w sj * f sj) + ∑ sj, w sj * g sj := fun _ _ _ ↦ by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have h2Ac : (T.matrix *ᵥ fun sj ↦ 2 * (T.matrix *ᵥ T.nodes) sj) =
      fun sj ↦ 2 * (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) sj := by
    ext sj; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have hwK : ∀ c : ℝ, (∑ sj, T.weights sj * c) = c := fun c ↦ by rw [hcst, hb1, one_mul]
  have hAK : ∀ c : ℝ, (∑ sj, (T.weights ᵥ* T.matrix) sj * c) = c / 2 := fun c ↦ by
    rw [hcst, hbA0]; ring
  have hw_c : ∀ k : ℝ, (∑ sj, T.weights sj * (k * T.nodes sj)) = k / 2 := fun k ↦ by
    rw [sum_w_mul_c, hbc]; ring
  have hw_c2 : ∀ k : ℝ, (∑ sj, T.weights sj * (k * T.nodes sj ^ 2)) = k / 3 := fun k ↦ by
    rw [sum_w_mul_c, hbc2]; ring
  have hw_c3 : ∀ k : ℝ, (∑ sj, T.weights sj * (k * T.nodes sj ^ 3)) = k / 4 := fun k ↦ by
    rw [sum_w_mul_c, hbc3]; ring
  have hw_Ac : ∀ k : ℝ, (∑ sj, T.weights sj * (k * (T.matrix *ᵥ T.nodes) sj)) = k / 6 := fun k ↦ by
    rw [sum_w_mul_c, hbAc]; ring
  rw [isOrder_five_iff (isNodeConsistent_composedTableau hnc ho1 hn)]
  refine ⟨(isOrder_four_composedTableau_iff hn hnc).mpr ho5'.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact order5_dir T hn (1 / 5) _ (fun k ↦ T.nodes k ^ 4) (fun k ↦ 4 * T.nodes k ^ 3)
      (fun k ↦ 6 * T.nodes k ^ 2) (fun k ↦ 4 * T.nodes k) (fun _ ↦ 1)
      (fun i ↦ by rw [composedTableau_nodes_apply]; ring)
      (by rw [hwK]; norm_num) (by rw [hw_c]; norm_num) (by rw [hw_c2]; norm_num)
      (by rw [hw_c3]; norm_num) ho5'.2.1
  · simp_rw [mul_assoc]
    exact order5_dir T hn (1 / 10) _ (fun k ↦ T.nodes k ^ 2 * (T.matrix *ᵥ T.nodes) k)
      (fun k ↦ T.nodes k ^ 3 + 2 * (T.nodes k * (T.matrix *ᵥ T.nodes) k))
      (fun k ↦ 5 / 2 * T.nodes k ^ 2 + (T.matrix *ᵥ T.nodes) k) (fun k ↦ 2 * T.nodes k)
      (fun _ ↦ 1 / 2) (fun i ↦ by rw [composedTableau_nodes_apply, c_mulVec_c ho2 hnc]; ring)
      (by rw [hwK]; norm_num) (by rw [hw_c]; norm_num) (by rw [had, hw_c2, hbAc]; norm_num)
      (by rw [had, sum_w_mul_c, hbc3]; simp_rw [← mul_assoc]; rw [hbcAc]; norm_num)
      (by simp_rw [← mul_assoc]; exact ho5'.2.2.1)
  · exact order5_dir T hn (1 / 20) _ (fun k ↦ (T.matrix *ᵥ T.nodes) k ^ 2)
      (fun k ↦ 2 * (T.nodes k * (T.matrix *ᵥ T.nodes) k))
      (fun k ↦ T.nodes k ^ 2 + (T.matrix *ᵥ T.nodes) k) T.nodes (fun _ ↦ 1 / 4)
      (fun i ↦ by rw [c_mulVec_c ho2 hnc]; ring) (by rw [hwK]; norm_num) (by rw [hbc]; norm_num)
      (by rw [had, hbc2, hbAc]; norm_num)
      (by rw [sum_w_mul_c]; simp_rw [← mul_assoc]; rw [hbcAc]; norm_num) ho5'.2.2.2.1
  · simp_rw [mul_assoc]
    exact order5_dir T hn (1 / 15) _ (fun k ↦ T.nodes k * (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) k)
      (fun k ↦ 2 * (T.nodes k * (T.matrix *ᵥ T.nodes) k) + (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) k)
      (fun k ↦ T.nodes k ^ 2 + 2 * (T.matrix *ᵥ T.nodes) k) (fun k ↦ 4 / 3 * T.nodes k)
      (fun _ ↦ 1 / 3) (fun i ↦ by rw [composedTableau_nodes_apply, c_mulVec_c2 ho3 hnc]; ring)
      (by rw [hwK]; norm_num) (by rw [hw_c]; norm_num) (by rw [had, hbc2, hw_Ac]; norm_num)
      (by rw [had, sum_w_mul_c]; simp_rw [← mul_assoc]; rw [hbcAc, hbAc2]; norm_num)
      (by simp_rw [← mul_assoc]; exact ho5'.2.2.2.2.1)
  · simp_rw [mul_assoc]
    exact order5_dir T hn (1 / 30) _ (fun k ↦ T.nodes k * (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) k)
      (fun k ↦ T.nodes k * (T.matrix *ᵥ T.nodes) k + (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) k)
      (fun k ↦ 1 / 2 * T.nodes k ^ 2 + (T.matrix *ᵥ T.nodes) k) (fun k ↦ 2 / 3 * T.nodes k)
      (fun _ ↦ 1 / 6) (fun i ↦ by rw [composedTableau_nodes_apply, c_mulVec_Ac ho3 hnc]; ring)
      (by rw [hwK]; norm_num) (by rw [hw_c]; norm_num) (by rw [had, hw_c2, hbAc]; norm_num)
      (by rw [had]; simp_rw [← mul_assoc]; rw [hbcAc, hbA2c]; norm_num)
      (by simp_rw [← mul_assoc]; exact ho5'.2.2.2.2.2.1)
  · exact order5_vec T hn ho1 1 _ (fun k ↦ T.nodes k ^ 3) (fun k ↦ 3 * T.nodes k ^ 2)
      (fun k ↦ 3 * T.nodes k) (fun _ ↦ 1) (fun i ↦ by rw [composedTableau_nodes_apply]; ring)
      (by rw [hwK]) (by rw [hw_c]; norm_num) (by rw [hw_c2]; norm_num) (by rw [hbc3])
      (by rw [hAK]) (by rw [sum_w_mul_c, hbA, hbAc]; norm_num)
      (by rw [sum_w_mul_c, hbA, hbAc2]; norm_num) (by rw [hbA, ho5'.2.2.2.2.2.2.1])
  · rw [show (1 / 40 : ℝ) = (1 / 2) / 20 by norm_num]
    exact order5_vec T hn ho1 (1 / 2) _ (fun k ↦ T.nodes k * (T.matrix *ᵥ T.nodes) k)
      (fun k ↦ T.nodes k ^ 2 + (T.matrix *ᵥ T.nodes) k) (fun k ↦ 3 / 2 * T.nodes k) (fun _ ↦ 1 / 2)
      (fun i ↦ by rw [composedTableau_nodes_apply, c_mulVec_c ho2 hnc]; ring)
      (by rw [hwK]) (by rw [hw_c]; norm_num) (by rw [had, hbc2, hbAc]; norm_num)
      (by simp_rw [← mul_assoc]; rw [hbcAc]; norm_num) (by rw [hAK])
      (by rw [sum_w_mul_c, hbA, hbAc]; norm_num) (by rw [had, hbA, hbA, hbAc2, hbA2c]; norm_num)
      (by rw [hbA, ho5'.2.2.2.2.2.2.2.1]; norm_num)
  · rw [show (1 / 60 : ℝ) = (1 / 3) / 20 by norm_num]
    exact order5_vec T hn ho1 (1 / 3) _ (T.matrix *ᵥ (fun k ↦ T.nodes k ^ 2))
      (fun k ↦ 2 * (T.matrix *ᵥ T.nodes) k) T.nodes (fun _ ↦ 1 / 3)
      (fun i ↦ by rw [c_mulVec_c2 ho3 hnc n i]; ring) (by rw [hwK]) (by rw [hbc]; norm_num)
      (by rw [hw_Ac]; norm_num) (by rw [hbAc2]; norm_num) (by rw [hAK])
      (by rw [hbA, hbAc]; norm_num) (by rw [hbA, h2Ac, sum_w_mul_c, hbA2c]; norm_num)
      (by rw [hbA, ho5'.2.2.2.2.2.2.2.2.1]; norm_num)
  · rw [show (1 / 120 : ℝ) = (1 / 6) / 20 by norm_num]
    exact order5_vec T hn ho1 (1 / 6) _ (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) (T.matrix *ᵥ T.nodes)
      (fun k ↦ 1 / 2 * T.nodes k) (fun _ ↦ 1 / 6)
      (fun i ↦ by rw [c_mulVec_Ac ho3 hnc n i]; ring) (by rw [hwK]) (by rw [hw_c]; norm_num)
      (by rw [hbAc]) (by rw [hbA2c]; norm_num) (by rw [hAK])
      (by rw [sum_w_mul_c, hbA, hbAc]; norm_num) (by rw [hbA, hbA2c]; norm_num)
      (by rw [hbA, ho5'.2.2.2.2.2.2.2.2.2]; norm_num)

end ComposedOrderEquiv

section PerturbationMatrix
variable {s : ℕ}

private lemma m_mulVec_apply (T : ButcherTableau s) (n : ℕ) (v : Fin (n * s) → ℝ)
    (i : Fin (n * s)) : (rkrlsPerturbMatrix T n *ᵥ v) i =
      if 0 < i.divNat.1 ∧ i.modNat.1 = 0 then (∑ sj, (lastRowVec T sj - T.weights sj) *
        v (finProdFinEquiv (⟨i.divNat.1 - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.divNat.isLt⟩, sj))) / (n : ℝ) else 0 := by
  simp only [Matrix.mulVec, dotProduct]; rw [sum_fin_mul]
  by_cases hc : 0 < i.divNat.1 ∧ i.modNat.1 = 0
  · rw [ite_eq_left hc]
    let J₀ : Fin n := ⟨i.divNat.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.divNat.isLt⟩
    have hi : ∀ J : Fin n, (∑ sj, rkrlsPerturbMatrix T n i (finProdFinEquiv (J, sj)) *
          v (finProdFinEquiv (J, sj))) = if J = J₀ then (∑ sj, (lastRowVec T sj - T.weights sj) *
          v (finProdFinEquiv (J₀, sj))) / (n : ℝ) else 0 := fun J ↦ by
      simp_rw [rkrlsPerturbMatrix_apply, divNat_fpe, modNat_fpe, rkrlsBlockM_apply]
      by_cases hJ : J = J₀
      · have hJ1 : J.1 + 1 = i.divNat.1 := by
          have : J.1 = i.divNat.1 - 1 := congrArg Fin.val hJ; have := hc.1; omega
        rw [ite_eq_left hJ]; simp_rw [ite_eq_left hJ1, ite_eq_left hc.2, div_mul_eq_mul_div,
          ← Finset.sum_div, hJ]
      · have hJ1 : J.1 + 1 ≠ i.divNat.1 := fun h ↦
          hJ (Fin.ext (by change J.1 = i.divNat.1 - 1; have := hc.1; omega))
        rw [ite_eq_right hJ]; simp_rw [ite_eq_right hJ1, zero_mul, Finset.sum_const_zero]
    simp_rw [hi, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]; rfl
  · rw [ite_eq_right hc]; refine Finset.sum_eq_zero fun J _ ↦ Finset.sum_eq_zero fun sj _ ↦ ?_
    rw [rkrlsPerturbMatrix_apply, divNat_fpe, modNat_fpe, rkrlsBlockM_apply]
    by_cases hJ : J.1 + 1 = i.divNat.1
    · rw [ite_eq_left hJ, ite_eq_right (fun h ↦ hc ⟨by omega, h⟩), zero_div, zero_mul]
    · rw [ite_eq_right hJ, zero_mul]
variable [NeZero s]
private lemma sum_sub_lin3 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (ho2 : T.IsOrderTwo)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1) (a b : ℝ) (g : Fin s → ℝ) :
    (∑ sj : Fin s, (lastRowVec T sj - T.weights sj) * (a + b * T.nodes sj + g sj)) =
      b * (dotProduct (lastRowVec T) T.nodes - 1 / 2) + dotProduct (lastRowVec T - T.weights) g
    := by
  have ha1 : (∑ sj, lastRowVec T sj) = 1 := by
    rw [sum_lastRowVec_of_isNodeConsistent hnc (NeZero.pos s), hcs]
  have hb1 : (∑ sj, T.weights sj) = 1 := isOrderOne_iff.mp ho2.isOrderOne
  have hx : ∀ sj, (lastRowVec T sj - T.weights sj) * (a + b * T.nodes sj + g sj) =
      a * (lastRowVec T sj - T.weights sj) + b * (lastRowVec T sj * T.nodes sj -
        T.weights sj * T.nodes sj) + (lastRowVec T - T.weights) sj * g sj := fun sj ↦ by
    simp [Pi.sub_apply]; ring
  simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ha1, hb1,
    sub_self, mul_zero, zero_add, (isOrderTwo_iff.mp ho2).2]; rfl
/-- Annihilation from the left: any vector `v : Fin (n * s) → ℝ` vanishing on stage `0` of every
block `k ≥ 1` satisfies `v ᵥ* rkrlsPerturbMatrix T n = 0`. -/
theorem vecMul_rkrlsPerturbMatrix_eq_zero (T : ButcherTableau s) {n : ℕ} {v : Fin (n * s) → ℝ}
    (hv : ∀ k : Fin n, 0 < k.1 →
      v ⟨k.1 * s, Nat.mul_lt_mul_of_pos_right k.isLt (NeZero.pos s)⟩ = 0) :
    v ᵥ* rkrlsPerturbMatrix T n = 0 := by
  ext j; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [rkrlsPerturbMatrix_apply, rkrlsBlockM_apply]
  by_cases hblock : j.divNat.1 + 1 = i.divNat.1
  · rw [ite_eq_left hblock]
    by_cases hmod : i.modNat.1 = 0
    · have hi : i = ⟨i.divNat.1 * s,
          Nat.mul_lt_mul_of_pos_right i.divNat.isLt (NeZero.pos s)⟩ := by
        ext; have hd : i.divNat.1 * s + i.modNat.1 = i.1 := Nat.div_add_mod' i.1 s
        rw [← hd, hmod, add_zero]
      rw [hi, hv i.divNat (by omega), zero_mul]
    · rw [ite_eq_right hmod, zero_div, mul_zero]
  · rw [ite_eq_right hblock, mul_zero]
private lemma bg_vecMul_m {T : ButcherTableau s} (n : ℕ) (hw0 : T.weights 0 = 0)
    (g : Fin (n * s) → ℝ) :
    (fun i ↦ (rkrlsComposedTableau T n).weights i * g i) ᵥ* rkrlsPerturbMatrix T n = 0 :=
  vecMul_rkrlsPerturbMatrix_eq_zero T fun k _ ↦ by
    rw [← fpe_zero k, rkrlsComposedTableau_weights_apply, modNat_fpe, hw0, zero_div, zero_mul]
/-- When `T.weights 0 = 0`, `(rkrlsComposedTableau T n).weights ᵥ* rkrlsPerturbMatrix T n = 0`. -/
theorem weights_rkrlsComposed_vecMul_rkrlsPerturbMatrix_eq_zero {T : ButcherTableau s} (n : ℕ)
    (hw0 : T.weights 0 = 0) : (rkrlsComposedTableau T n).weights ᵥ* rkrlsPerturbMatrix T n = 0 := by
  have hw : (fun i ↦ (rkrlsComposedTableau T n).weights i * 1) =
      (rkrlsComposedTableau T n).weights := by ext i; simp
  rw [← hw]; exact bg_vecMul_m n hw0 (fun _ ↦ 1)
/-- When `T.weights 0 = 0`, `(fun i ↦ b^{(n)}_i * c^{(n)}_i) ᵥ* rkrlsPerturbMatrix T n = 0`. -/
theorem weights_mul_nodes_rkrlsComposed_vecMul_rkrlsPerturbMatrix_eq_zero {T : ButcherTableau s}
    (n : ℕ) (hw0 : T.weights 0 = 0) :
    (fun i ↦ (rkrlsComposedTableau T n).weights i * (rkrlsComposedTableau T n).nodes i) ᵥ*
        rkrlsPerturbMatrix T n = 0 := bg_vecMul_m n hw0 (rkrlsComposedTableau T n).nodes
/-- Exact componentwise formula for `rkrlsPerturbMatrix T n *ᵥ (rkrlsComposedTableau T n).nodes`
under `T.IsOrderTwo`, `T.IsNodeConsistent`, and `T.nodes ⟨s - 1, _⟩ = 1`. -/
theorem rkrlsPerturbMatrix_mulVec_nodes_apply {T : ButcherTableau s} (n : ℕ) (ho2 : T.IsOrderTwo)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (i : Fin (n * s)) : (rkrlsPerturbMatrix T n *ᵥ (rkrlsComposedTableau T n).nodes) i =
      if 0 < i.divNat.1 ∧ i.modNat.1 = 0 then
        (dotProduct (lastRowVec T) T.nodes - 1 / 2) / (n : ℝ) ^ 2 else 0 := by
  rw [m_mulVec_apply]
  by_cases hc : 0 < i.divNat.1 ∧ i.modNat.1 = 0
  · rw [ite_eq_left hc, ite_eq_left hc]
    simp only [rkrlsComposedTableau_nodes_apply, divNat_fpe, modNat_fpe, mul_div_assoc',
      ← Finset.sum_div]
    have hsum := sum_sub_lin3 hnc ho2 hcs ((i.divNat.1 - 1 : ℕ) : ℝ) 1 0
    simp only [one_mul, Pi.zero_apply, dotProduct_zero, add_zero] at hsum; rw [hsum, div_div, ← sq]
  · rw [ite_eq_right hc, ite_eq_right hc]
/-- If `T.IsOrderTwo`, `T.IsNodeConsistent`, `T.nodes ⟨s - 1, _⟩ = 1`, and
`dotProduct (lastRowVec T) T.nodes = 1 / 2`, then
`rkrlsPerturbMatrix T n *ᵥ (rkrlsComposedTableau T n).nodes = 0`. -/
theorem rkrlsPerturbMatrix_mulVec_nodes_eq_zero {T : ButcherTableau s} (n : ℕ) (ho2 : T.IsOrderTwo)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (hac : dotProduct (lastRowVec T) T.nodes = 1 / 2) :
    rkrlsPerturbMatrix T n *ᵥ (rkrlsComposedTableau T n).nodes = 0 := by
  ext i; rw [rkrlsPerturbMatrix_mulVec_nodes_apply n ho2 hnc hcs i, hac]; simp
/-- If `T.weights 0 = 0` and `(T.weights ᵥ* T.matrix) 0 = 0`, then
`((composedTableau T n).weights ᵥ* (composedTableau T n).matrix) ᵥ* rkrlsPerturbMatrix T n = 0`. -/
theorem weights_mul_composed_vecMul_rkrlsPerturbMatrix_eq_zero {T : ButcherTableau s} (n : ℕ)
    (hw0 : T.weights 0 = 0) (hwA0 : (T.weights ᵥ* T.matrix) 0 = 0) :
    ((composedTableau T n).weights ᵥ* (composedTableau T n).matrix) ᵥ*
        rkrlsPerturbMatrix T n = 0 :=
  vecMul_rkrlsPerturbMatrix_eq_zero T fun k _ ↦ by
    rw [← fpe_zero k, w_vecMul_c, modNat_fpe, hw0, hwA0, mul_zero, add_zero, zero_div]
/-- Exact componentwise formula for
`rkrlsPerturbMatrix T n *ᵥ ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes)` under
`T.IsOrderTwo`, `T.IsNodeConsistent`, and `T.nodes ⟨s - 1, _⟩ = 1`. -/
theorem rkrlsPerturbMatrix_mulVec_composed_nodes_apply {T : ButcherTableau s} (n : ℕ)
    (ho2 : T.IsOrderTwo) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1) (i : Fin (n * s)) :
    (rkrlsPerturbMatrix T n *ᵥ
        ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes)) i =
      if 0 < i.divNat.1 ∧ i.modNat.1 = 0 then
        (((i.divNat.1 - 1 : ℕ) : ℝ) * dotProduct (lastRowVec T - T.weights) T.nodes +
          dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes)) / (n : ℝ) ^ 3 else 0 := by
  rw [m_mulVec_apply]
  by_cases hc : 0 < i.divNat.1 ∧ i.modNat.1 = 0
  · rw [ite_eq_left hc, ite_eq_left hc]
    simp_rw [c_mulVec_c ho2 hnc, divNat_fpe, modNat_fpe, mul_div_assoc', ← Finset.sum_div]
    have hsum := sum_sub_lin3 hnc ho2 hcs (((i.divNat.1 - 1 : ℕ) : ℝ) ^ 2 / 2)
      ((i.divNat.1 - 1 : ℕ) : ℝ) (T.matrix *ᵥ T.nodes)
    have hdiff : dotProduct (lastRowVec T) T.nodes - 1 / 2 =
        dotProduct (lastRowVec T - T.weights) T.nodes := by
      simp [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, (isOrderTwo_iff.mp ho2).2]
    rw [hsum, hdiff]; ring
  · rw [ite_eq_right hc, ite_eq_right hc]
/-- Block-`I` (`1 ≤ I.1`), stage-`0` evaluation of
`rkrlsPerturbMatrix T n *ᵥ ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes)`. -/
theorem rkrlsPerturbMatrix_mulVec_composed_nodes_block_zero {T : ButcherTableau s} (n : ℕ)
    (ho2 : T.IsOrderTwo) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    {I : Fin n} (hI : 1 ≤ I.1) :
    (rkrlsPerturbMatrix T n *ᵥ ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes))
        ⟨I.1 * s, Nat.mul_lt_mul_of_pos_right I.isLt (NeZero.pos s)⟩ =
      (((I.1 - 1 : ℕ) : ℝ) * dotProduct (lastRowVec T - T.weights) T.nodes +
        dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes)) / (n : ℝ) ^ 3 := by
  rw [← fpe_zero I, rkrlsPerturbMatrix_mulVec_composed_nodes_apply n ho2 hnc hcs, divNat_fpe,
    modNat_fpe, Fin.val_zero, ite_eq_left ⟨hI, rfl⟩]
/-- Repaired fourth perturbation annihilation condition: under `T.IsOrderTwo`,
`T.IsNodeConsistent`, and `T.nodes ⟨s - 1, _⟩ = 1`, if
`dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes) = 0` and either
`dotProduct (lastRowVec T) T.nodes = 1 / 2` or `n ≤ 2`, then
`rkrlsPerturbMatrix T n *ᵥ ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes) = 0`. -/
theorem rkrlsPerturbMatrix_mulVec_composed_nodes_eq_zero {T : ButcherTableau s} (n : ℕ)
    (ho2 : T.IsOrderTwo) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (haAc : dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes) = 0)
    (hac : dotProduct (lastRowVec T) T.nodes = 1 / 2 ∨ n ≤ 2) :
    rkrlsPerturbMatrix T n *ᵥ
        ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes) = 0 := by
  ext i
  rw [rkrlsPerturbMatrix_mulVec_composed_nodes_apply n ho2 hnc hcs i, haAc, add_zero, Pi.zero_apply]
  by_cases hc : 0 < i.divNat.1 ∧ i.modNat.1 = 0
  · rw [ite_eq_left hc]
    rcases hac with hac | hn2
    · have hdiff : dotProduct (lastRowVec T - T.weights) T.nodes = 0 := by
        calc dotProduct (lastRowVec T - T.weights) T.nodes
            = dotProduct (lastRowVec T) T.nodes - dotProduct T.weights T.nodes := by
              simp [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
          _ = 1 / 2 - 1 / 2 := by rw [hac]; exact congrArg (1 / 2 - ·) (isOrderTwo_iff.mp ho2).2
          _ = 0 := sub_self _
      rw [hdiff, mul_zero, zero_div]
    · have hi1 : i.divNat.1 = 1 := by have := i.divNat.isLt; omega
      rw [hi1]; simp
  · rw [ite_eq_right hc]
end PerturbationMatrix

section RKRLSOrderCharacterization
variable {s : ℕ}

private lemma b_rkrls_vecMul_m (T : ButcherTableau s) [NeZero s] (n : ℕ) (j : Fin (n * s)) :
    ((rkrlsComposedTableau T n).weights ᵥ* rkrlsPerturbMatrix T n) j =
      if j.divNat.1 + 1 < n then
        T.weights 0 * (lastRowVec T j.modNat - T.weights j.modNat) / (n : ℝ) ^ 2 else 0 := by
  simp only [Matrix.vecMul, dotProduct]; rw [sum_fin_mul]
  by_cases hj : j.divNat.1 + 1 < n
  · rw [ite_eq_left hj]; let I₀ : Fin n := ⟨j.divNat.1 + 1, hj⟩
    have hb : ∀ I : Fin n, (∑ si, (rkrlsComposedTableau T n).weights (finProdFinEquiv (I, si)) *
          rkrlsPerturbMatrix T n (finProdFinEquiv (I, si)) j) =
        if I = I₀ then T.weights 0 * (lastRowVec T j.modNat - T.weights j.modNat) / (n : ℝ) ^ 2
        else 0 := fun I ↦ by
      by_cases hI : I = I₀
      · rw [ite_eq_left hI]; subst hI; rw [Finset.sum_eq_single (0 : Fin s)]
        · rw [rkrlsComposedTableau_weights_apply, rkrlsPerturbMatrix_apply, divNat_fpe, modNat_fpe,
            rkrlsBlockM_apply, Fin.val_zero, ite_eq_left rfl, ite_eq_left rfl]; ring
        · intro b _ hb; rw [rkrlsPerturbMatrix_apply, modNat_fpe, rkrlsBlockM_apply]
          have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
          rw [ite_eq_right hb0, zero_div, ite_self, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ 0)).elim
      · rw [ite_eq_right hI]; refine Finset.sum_eq_zero fun si _ ↦ ?_
        rw [rkrlsPerturbMatrix_apply, divNat_fpe, ite_eq_right (fun h ↦ hI (Fin.ext h.symm)),
          mul_zero]
    simp_rw [hb, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  · rw [ite_eq_right hj]; refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun si _ ↦ ?_
    rw [rkrlsPerturbMatrix_apply, divNat_fpe, ite_eq_right (fun h ↦ by have := I.isLt; omega),
      mul_zero]
private lemma b_m_dot {T : ButcherTableau s} [NeZero s] (n : ℕ) (v : Fin (n * s) → ℝ) :
    (∑ i : Fin (n * s), (rkrlsComposedTableau T n).weights i * (rkrlsPerturbMatrix T n *ᵥ v) i) =
      (∑ J : Fin n, if J.1 + 1 < n then ∑ sj : Fin s,
        T.weights 0 * (lastRowVec T sj - T.weights sj) * v (finProdFinEquiv (J, sj)) else 0) /
        (n : ℝ) ^ 2 := by
  change (rkrlsComposedTableau T n).weights ⬝ᵥ (rkrlsPerturbMatrix T n *ᵥ v) = _
  rw [Matrix.dotProduct_mulVec]; simp only [dotProduct]; rw [sum_fin_mul]
  have hi : ∀ J : Fin n, (∑ sj, ((rkrlsComposedTableau T n).weights ᵥ* rkrlsPerturbMatrix T n)
        (finProdFinEquiv (J, sj)) * v (finProdFinEquiv (J, sj))) =
      (if J.1 + 1 < n then ∑ sj, T.weights 0 * (lastRowVec T sj - T.weights sj) *
        v (finProdFinEquiv (J, sj)) else 0) / (n : ℝ) ^ 2 := fun J ↦ by
    simp_rw [b_rkrls_vecMul_m, divNat_fpe, modNat_fpe]
    by_cases hJ : J.1 + 1 < n
    · simp_rw [ite_eq_left hJ, div_mul_eq_mul_div, ← Finset.sum_div]
    · simp_rw [ite_eq_right hJ, zero_mul, Finset.sum_const_zero, zero_div]
  simp_rw [hi, ← Finset.sum_div]
private lemma b_m_lin {T : ButcherTableau s} [NeZero s] (n m : ℕ) (ho2 : T.IsOrderTwo)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (hwc : T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2) = 0) (v : Fin (n * s) → ℝ)
    (a b : ℕ → ℝ) (g : Fin s → ℝ) (hv : ∀ J : Fin n, ∀ sj : Fin s,
      v (finProdFinEquiv (J, sj)) = (a J.1 + b J.1 * T.nodes sj + g sj) / (n : ℝ) ^ m) :
    (∑ i : Fin (n * s), (rkrlsComposedTableau T n).weights i * (rkrlsPerturbMatrix T n *ᵥ v) i) =
      ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ (m + 2) *
        (T.weights 0 * dotProduct (lastRowVec T - T.weights) g) := by
  rw [b_m_dot]
  have hb : ∀ J : Fin n, (∑ sj, T.weights 0 * (lastRowVec T sj - T.weights sj) *
        v (finProdFinEquiv (J, sj))) =
      (T.weights 0 * dotProduct (lastRowVec T - T.weights) g) / (n : ℝ) ^ m := fun J ↦ by
    simp_rw [hv J, mul_div_assoc', ← Finset.sum_div, mul_assoc, ← Finset.mul_sum,
      sum_sub_lin3 hnc ho2 hcs (a J.1) (b J.1) g]
    rw [show T.weights 0 * (b J.1 * (dotProduct (lastRowVec T) T.nodes - 1 / 2) +
        dotProduct (lastRowVec T - T.weights) g) = b J.1 * (T.weights 0 * (dotProduct (lastRowVec T)
        T.nodes - 1 / 2)) + T.weights 0 * dotProduct (lastRowVec T - T.weights) g by ring,
      hwc, mul_zero, zero_add]
  simp_rw [hb, sum_fin_pred_c]; rw [pow_add]; ring
private lemma b_m_c {T : ButcherTableau s} [NeZero s] {n : ℕ} (ho2 : T.IsOrderTwo)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1) :
    (∑ i : Fin (n * s), (rkrlsComposedTableau T n).weights i *
        (rkrlsPerturbMatrix T n *ᵥ (rkrlsComposedTableau T n).nodes) i) =
      ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 3 * T.weights 0 *
        (dotProduct (lastRowVec T) T.nodes - 1 / 2) := by
  rw [b_m_dot]
  have hb : ∀ J : Fin n, (∑ sj, T.weights 0 * (lastRowVec T sj - T.weights sj) *
        (rkrlsComposedTableau T n).nodes (finProdFinEquiv (J, sj))) =
      (T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2)) / (n : ℝ) := fun J ↦ by
    simp only [rkrlsComposedTableau_nodes_apply, divNat_fpe, modNat_fpe, mul_div_assoc',
      ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
    have hsum := sum_sub_lin3 hnc ho2 hcs (J.1 : ℝ) 1 0
    simp only [one_mul, Pi.zero_apply, dotProduct_zero, add_zero] at hsum; rw [hsum]
  simp_rw [hb, sum_fin_pred_c]; ring
private lemma b_rA_split (T : ButcherTableau s) (n : ℕ) (g v : Fin (n * s) → ℝ) :
    (∑ i : Fin (n * s), (rkrlsComposedTableau T n).weights i * g i *
        ((rkrlsComposedTableau T n).matrix *ᵥ v) i) =
      (∑ i : Fin (n * s), (composedTableau T n).weights i * g i *
        ((composedTableau T n).matrix *ᵥ v) i) +
      (∑ i : Fin (n * s), (rkrlsComposedTableau T n).weights i * g i *
        (rkrlsPerturbMatrix T n *ᵥ v) i) := by
  simp_rw [rkrlsComposedTableau_matrix_eq_add, Matrix.add_mulVec, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, rw_weights_eq]
private lemma b_rA_split1 (T : ButcherTableau s) (n : ℕ) (v : Fin (n * s) → ℝ) :
    (∑ i : Fin (n * s), (rkrlsComposedTableau T n).weights i *
        ((rkrlsComposedTableau T n).matrix *ᵥ v) i) =
      (∑ i : Fin (n * s), (composedTableau T n).weights i * ((composedTableau T n).matrix *ᵥ v) i)
      + (∑ i : Fin (n * s), (rkrlsComposedTableau T n).weights i * (rkrlsPerturbMatrix T n *ᵥ v) i)
    := by simpa using b_rA_split T n (fun _ ↦ 1) v
private lemma r_o2_iff {T : ButcherTableau s} [NeZero s] {n : ℕ} (hn : 1 ≤ n)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1) :
    (rkrlsComposedTableau T n).IsOrder 2 ↔ T.IsOrder 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ho1 : T.IsOrderOne := by
      have h1R := (isOrder_one_iff_isOrderOne _).mp (h.mono (by omega))
      rw [isOrderOne_iff, rw_weights_eq] at h1R
      exact (isOrder_one_iff_isOrderOne T).mp ((isOrder_one_composedTableau_iff hn).mp
        ((isOrder_one_iff_isOrderOne _).mpr h1R))
    have h2C : (composedTableau T n).IsOrderTwo := by
      simpa [isOrderTwo_iff, rw_weights_eq, rw_nodes_eq] using (isOrder_two_iff_isOrderTwo
        (isNodeConsistent_rkrlsComposedTableau hnc ho1 (NeZero.pos s) hcs hn)).mp h
    exact (isOrder_two_composedTableau_iff hn hnc).mp
      ((isOrder_two_iff_isOrderTwo (isNodeConsistent_composedTableau hnc ho1 hn)).mpr h2C)
  · have ho2 := (isOrder_two_iff_isOrderTwo hnc).mp h
    rw [isOrder_two_iff_isOrderTwo
      (isNodeConsistent_rkrlsComposedTableau hnc ho2.isOrderOne (NeZero.pos s) hcs hn)]
    simpa [isOrderTwo_iff, rw_weights_eq, rw_nodes_eq] using
      (isOrder_two_iff_isOrderTwo (isNodeConsistent_composedTableau hnc ho2.isOrderOne hn)).mp
        ((isOrder_two_composedTableau_iff hn hnc).mpr h)
private lemma r_o3_iff {T : ButcherTableau s} [NeZero s] {n : ℕ} (hn : 1 ≤ n)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1) :
    (rkrlsComposedTableau T n).IsOrder 3 ↔
      T.IsOrderTwo ∧ (∑ i : Fin s, T.weights i * T.nodes i ^ 2) = 1 / 3 ∧
        ((∑ i : Fin s, T.weights i * (T.matrix *ᵥ T.nodes) i) - 1 / 6) / (n : ℝ) ^ 2 +
          ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 3 *
            (T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2)) = 0 := by
  have hp2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  constructor
  · intro h
    have ho2 := (isOrder_two_iff_isOrderTwo hnc).mp ((r_o2_iff hn hnc hcs).mp (h.mono (by omega)))
    have h3R := (isOrder_three_iff_isOrderThree
      (isNodeConsistent_rkrlsComposedTableau hnc ho2.isOrderOne (NeZero.pos s) hcs hn)).mp h
    refine ⟨ho2, ?_, ?_⟩
    · have hsq := (isOrderThree_iff.mp h3R).2.1
      rw [rw_weights_eq, rw_nodes_eq, c_sum_bc2 T hn ho2] at hsq
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hp2)
    · have ht := (isOrderThree_iff.mp h3R).2.2
      rw [sum_w_mulVec, b_rA_split1, rw_nodes_eq, c_sum_bAc T hn ho2 hnc, ← rw_nodes_eq,
        b_m_c ho2 hnc hcs] at ht; linarith
  · rintro ⟨ho2, hbc2, hEq⟩
    have hncR := isNodeConsistent_rkrlsComposedTableau hnc ho2.isOrderOne (NeZero.pos s) hcs hn
    rw [isOrder_three_iff_isOrderThree hncR, isOrderThree_iff]
    refine ⟨(isOrder_two_iff_isOrderTwo hncR).mp ((r_o2_iff hn hnc hcs).mpr
      ((isOrder_two_iff_isOrderTwo hnc).mpr ho2)), ?_, ?_⟩
    · rw [rw_weights_eq, rw_nodes_eq, c_sum_bc2 T hn ho2, hbc2]; norm_num
    · rw [sum_w_mulVec, b_rA_split1, rw_nodes_eq, c_sum_bAc T hn ho2 hnc, ← rw_nodes_eq,
        b_m_c ho2 hnc hcs]; linarith
private lemma bA_m_c {T : ButcherTableau s} [NeZero s] {n : ℕ} (ho2 : T.IsOrderTwo)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (hwc : T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2) = 0) :
    (∑ i : Fin (n * s), (rkrlsComposedTableau T n).weights i * ((composedTableau T n).matrix *ᵥ
        (rkrlsPerturbMatrix T n *ᵥ (rkrlsComposedTableau T n).nodes)) i) =
      ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 4 *
        ((T.weights ᵥ* T.matrix) 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2)) := by
  rw [rw_weights_eq, sum_w_vecMul]
  have hb1 : (∑ sj : Fin s, T.weights sj) = 1 := isOrderOne_iff.mp ho2.isOrderOne
  have ht : ∀ j : Fin (n * s), ((composedTableau T n).weights ᵥ* (composedTableau T n).matrix) j *
        (rkrlsPerturbMatrix T n *ᵥ (rkrlsComposedTableau T n).nodes) j =
      if 0 < j.divNat.1 ∧ j.modNat.1 = 0 then
        ((T.weights ᵥ* T.matrix) 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2)) / (n : ℝ) ^ 4
      else 0 := fun j ↦ by
    rw [rkrlsPerturbMatrix_mulVec_nodes_apply n ho2 hnc hcs j]
    by_cases hc : 0 < j.divNat.1 ∧ j.modNat.1 = 0
    · rw [ite_eq_left hc, ite_eq_left hc, w_vecMul_c, hb1, mul_one,
        show j.modNat = 0 from Fin.ext hc.2]
      rw [show (((n - 1 - j.divNat.1 : ℕ) : ℝ) * T.weights 0 + (T.weights ᵥ* T.matrix) 0) /
          (n : ℝ) ^ 2 * ((dotProduct (lastRowVec T) T.nodes - 1 / 2) / (n : ℝ) ^ 2) =
        (((n - 1 - j.divNat.1 : ℕ) : ℝ) * (T.weights 0 *
            (dotProduct (lastRowVec T) T.nodes - 1 / 2)) +
          (T.weights ᵥ* T.matrix) 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2)) / (n : ℝ) ^ 4
        by ring, hwc, mul_zero, zero_add]
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
  simp_rw [ht, sum_stage0_pos]; ring
private lemma b_m2_c {T : ButcherTableau s} [NeZero s] {n : ℕ} (ho2 : T.IsOrderTwo)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (hwc : T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2) = 0) :
    (∑ i : Fin (n * s), (rkrlsComposedTableau T n).weights i * (rkrlsPerturbMatrix T n *ᵥ
        (rkrlsPerturbMatrix T n *ᵥ (rkrlsComposedTableau T n).nodes)) i) = 0 := by
  rw [b_m_dot, div_eq_zero_iff]; refine Or.inl (Finset.sum_eq_zero fun J _ ↦ ?_)
  by_cases hJ : J.1 + 1 < n
  · rw [ite_eq_left hJ, Finset.sum_eq_single (0 : Fin s)]
    · rw [rkrlsPerturbMatrix_mulVec_nodes_apply n ho2 hnc hcs, divNat_fpe, modNat_fpe, Fin.val_zero]
      by_cases hJ0 : 0 < J.1
      · rw [ite_eq_left ⟨hJ0, rfl⟩,
          show T.weights 0 * (lastRowVec T 0 - T.weights 0) * ((dotProduct (lastRowVec T) T.nodes -
            1 / 2) / (n : ℝ) ^ 2) = ((lastRowVec T 0 - T.weights 0) / (n : ℝ) ^ 2) *
            (T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2)) by ring, hwc, mul_zero]
      · rw [ite_eq_right (fun h ↦ hJ0 h.1), mul_zero]
    · intro b _ hb; rw [rkrlsPerturbMatrix_mulVec_nodes_apply n ho2 hnc hcs, divNat_fpe, modNat_fpe,
        ite_eq_right (fun h ↦ hb (Fin.ext h.2)), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ 0)).elim
  · rw [ite_eq_right hJ]

private lemma r_o4_of3 {T : ButcherTableau s} [NeZero s] {n : ℕ} (hn : 1 ≤ n)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (ho3T : T.IsOrder 3) (hwc : T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2) = 0) :
    (rkrlsComposedTableau T n).IsOrder 4 ↔
      (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
        ((∑ i : Fin s, T.weights i * (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i) - 1 / 12) /
            (n : ℝ) ^ 3 + ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 4 *
            (T.weights 0 * (dotProduct (lastRowVec T) (fun j ↦ T.nodes j ^ 2) - 1 / 3)) = 0 ∧
        (∑ i : Fin s, T.weights i * T.nodes i * (T.matrix *ᵥ T.nodes) i) = 1 / 8 ∧
        ((∑ i : Fin s, T.weights i * (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i) - 1 / 24) /
            (n : ℝ) ^ 3 + ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 4 *
            (T.weights 0 * dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes) +
              (T.weights ᵥ* T.matrix) 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2)) = 0 := by
  have hp3 : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))
  have ho3 := (isOrder_three_iff_isOrderThree hnc).mp ho3T; have ho2 := ho3.isOrderTwo
  have hncR := isNodeConsistent_rkrlsComposedTableau hnc ho2.isOrderOne (NeZero.pos s) hcs hn
  have h3R : (rkrlsComposedTableau T n).IsOrderThree :=
    (isOrder_three_iff_isOrderThree hncR).mp ((r_o3_iff hn hnc hcs).mpr
      ⟨ho2, (isOrderThree_iff.mp ho3).2.1, by
        have hbAc : (∑ i, T.weights i * (T.matrix *ᵥ T.nodes) i) = 1 / 6 := by
          rw [← sum_w_mulVec]; exact (isOrderThree_iff.mp ho3).2.2
        rw [hbAc, hwc]; norm_num⟩)
  have hMnsq := b_m_lin n 2 ho2 hnc hcs hwc (fun j ↦ (rkrlsComposedTableau T n).nodes j ^ 2)
    (fun J ↦ (J : ℝ) ^ 2) (fun J ↦ 2 * (J : ℝ)) (fun j ↦ T.nodes j ^ 2) (fun J sj ↦ by
      simp [rkrlsComposedTableau_nodes_apply, divNat_fpe, modNat_fpe, div_pow]; ring)
  have hdiff2 : dotProduct (lastRowVec T - T.weights) (fun j ↦ T.nodes j ^ 2) =
      dotProduct (lastRowVec T) (fun j ↦ T.nodes j ^ 2) - 1 / 3 := by
    simp [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, (isOrderThree_iff.mp ho3).2.1]
  have hMAc := b_m_lin n 2 ho2 hnc hcs hwc ((composedTableau T n).matrix *ᵥ
    (composedTableau T n).nodes) (fun J ↦ (J : ℝ) ^ 2 / 2) (fun J ↦ (J : ℝ))
    (T.matrix *ᵥ T.nodes) (fun J sj ↦ by rw [c_mulVec_c ho2 hnc, divNat_fpe, modNat_fpe])
  have heq2 : (∑ i, (rkrlsComposedTableau T n).weights i * ((rkrlsComposedTableau T n).matrix *ᵥ
        (fun j ↦ (rkrlsComposedTableau T n).nodes j ^ 2)) i) = 1 / 12 +
      ((∑ i, T.weights i * (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i) - 1 / 12) / (n : ℝ) ^ 3 +
      ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 4 * (T.weights 0 *
        (dotProduct (lastRowVec T) (fun j ↦ T.nodes j ^ 2) - 1 / 3)) := by
    rw [b_rA_split1, rw_nodes_eq, c_sum_bAc2 T hn ho3 hnc, ← rw_nodes_eq, hMnsq, hdiff2]
  have heq3 : (∑ i, (rkrlsComposedTableau T n).weights i * (rkrlsComposedTableau T n).nodes i *
        ((rkrlsComposedTableau T n).matrix *ᵥ (rkrlsComposedTableau T n).nodes) i) =
      1 / 8 + ((∑ i, T.weights i * T.nodes i * (T.matrix *ᵥ T.nodes) i) - 1 / 8) / (n : ℝ) ^ 3 := by
    have hkill3 : (∑ i, (rkrlsComposedTableau T n).weights i * (rkrlsComposedTableau T n).nodes i *
          (rkrlsPerturbMatrix T n *ᵥ (rkrlsComposedTableau T n).nodes) i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [rkrlsPerturbMatrix_mulVec_nodes_apply n ho2 hnc hcs i]
      by_cases hc : 0 < i.divNat.1 ∧ i.modNat.1 = 0
      · rw [ite_eq_left hc, rkrlsComposedTableau_weights_apply, show i.modNat = 0 from Fin.ext hc.2,
          show T.weights 0 / (n : ℝ) * (rkrlsComposedTableau T n).nodes i *
            ((dotProduct (lastRowVec T) T.nodes - 1 / 2) / (n : ℝ) ^ 2) =
            ((rkrlsComposedTableau T n).nodes i / (n : ℝ) ^ 3) *
            (T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2)) by ring, hwc, mul_zero]
      · rw [ite_eq_right hc, mul_zero]
    rw [b_rA_split, rw_nodes_eq, c_sum_bcAc T hn ho3 hnc, ← rw_nodes_eq, hkill3, add_zero]
  have heq4 : (∑ i, (rkrlsComposedTableau T n).weights i * ((rkrlsComposedTableau T n).matrix *ᵥ
        ((rkrlsComposedTableau T n).matrix *ᵥ (rkrlsComposedTableau T n).nodes)) i) = 1 / 24 +
      ((∑ i, T.weights i * (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i) - 1 / 24) / (n : ℝ) ^ 3 +
      ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 4 * (T.weights 0 * dotProduct (lastRowVec T - T.weights)
        (T.matrix *ᵥ T.nodes) + (T.weights ᵥ* T.matrix) 0 *
        (dotProduct (lastRowVec T) T.nodes - 1 / 2)) := by
    have hs : ∀ i, ((rkrlsComposedTableau T n).matrix *ᵥ ((rkrlsComposedTableau T n).matrix *ᵥ
          (rkrlsComposedTableau T n).nodes)) i = ((composedTableau T n).matrix *ᵥ
        ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes)) i + (rkrlsPerturbMatrix T n
        *ᵥ ((composedTableau T n).matrix *ᵥ (composedTableau T n).nodes)) i + ((composedTableau T n
        ).matrix *ᵥ (rkrlsPerturbMatrix T n *ᵥ (rkrlsComposedTableau T n).nodes)) i +
        (rkrlsPerturbMatrix T n *ᵥ (rkrlsPerturbMatrix T n *ᵥ
          (rkrlsComposedTableau T n).nodes)) i := fun i ↦ by
      rw [rkrlsComposedTableau_matrix_eq_add T n]
      simp only [Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply, rw_nodes_eq]; ring
    simp_rw [hs, mul_add, Finset.sum_add_distrib]
    rw [rw_weights_eq, c_sum_bA2c T hn ho3 hnc, ← rw_weights_eq, hMAc, bA_m_c ho2 hnc hcs hwc,
      b_m2_c ho2 hnc hcs hwc, add_zero]; ring
  rw [isOrder_four_iff hncR]
  simp only [h3R, true_and, rw_weights_eq, rw_nodes_eq, c_sum_bc3 T hn ho3]
  rw [← rw_weights_eq, ← rw_nodes_eq, heq2, heq3, heq4]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨sub_eq_zero.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hp3), by linarith,
       sub_eq_zero.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hp3), by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by rw [h1]; norm_num, by linarith, by rw [h3]; norm_num, by linarith⟩⟩
/-- Algebraic RKRLS order `1` is equivalent to classical Butcher-tree order `1`. -/
theorem isRKRLSOrder_one_iff (T : ButcherTableau s) : IsRKRLSOrder T 1 ↔ T.IsOrder 1 := by
  refine ⟨fun h ↦ (isOrder_one_iff_isOrderOne T).mpr ?_, fun h n hn ↦ ?_⟩
  · have h1R := (isOrder_one_iff_isOrderOne _).mp (h 2 (le_refl 2))
    rw [isOrderOne_iff, rw_weights_eq] at h1R
    exact (isOrder_one_iff_isOrderOne T).mp ((isOrder_one_composedTableau_iff
      (by omega : 1 ≤ 2)).mp ((isOrder_one_iff_isOrderOne _).mpr h1R))
  · have h1C := (isOrder_one_composedTableau_iff (by omega : 1 ≤ n)).mpr h
    rw [isOrder_one_iff_isOrderOne, isOrderOne_iff, rw_weights_eq]
    exact isOrderOne_iff.mp ((isOrder_one_iff_isOrderOne _).mp h1C)
/-- Two-step algebraic RKRLS order `2` criterion: under node consistency and
`T.nodes ⟨s - 1, _⟩ = 1`, `(rkrlsComposedTableau T n).IsOrder 2` (`1 ≤ n`) implies
`IsRKRLSOrder T 2`. -/
theorem isRKRLSOrder_two_of_rkrlsComposed [NeZero s] {T : ButcherTableau s} {n : ℕ}
    (hn : 1 ≤ n) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h : (rkrlsComposedTableau T n).IsOrder 2) : IsRKRLSOrder T 2 := fun m hm ↦
  (r_o2_iff (by omega : 1 ≤ m) hnc hcs).mpr ((r_o2_iff hn hnc hcs).mp h)
/-- Two-step (`n = 2`) sufficiency for algebraic RKRLS order `2`: under node consistency and
`T.nodes ⟨s - 1, _⟩ = 1`, `(rkrlsComposedTableau T 2).IsOrder 2 → IsRKRLSOrder T 2`. -/
theorem isRKRLSOrder_two_of_rkrlsComposed_two [NeZero s] {T : ButcherTableau s}
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h : (rkrlsComposedTableau T 2).IsOrder 2) : IsRKRLSOrder T 2 :=
  isRKRLSOrder_two_of_rkrlsComposed (by omega : 1 ≤ 2) hnc hcs h
/-- Algebraic RKRLS order `2` is equivalent to classical Butcher-tree order `2`. -/
theorem isRKRLSOrder_two_iff [NeZero s] {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1) :
    IsRKRLSOrder T 2 ↔ T.IsOrder 2 :=
  ⟨fun h ↦ (r_o2_iff (by omega : 1 ≤ 2) hnc hcs).mp (h 2 le_rfl),
    fun h n hn ↦ (r_o2_iff (by omega : 1 ≤ n) hnc hcs).mpr h⟩
private lemma o3_cond_of_two {T : ButcherTableau s} [NeZero s] {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (hn₂ : 1 ≤ n₂) (hne : n₁ ≠ n₂) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h1 : (rkrlsComposedTableau T n₁).IsOrder 3) (h2 : (rkrlsComposedTableau T n₂).IsOrder 3) :
    T.IsOrder 3 ∧ (T.weights 0 = 0 ∨ dotProduct (lastRowVec T) T.nodes = 1 / 2) := by
  have hc1 := (r_o3_iff hn₁ hnc hcs).mp h1; have hc2 := (r_o3_iff hn₂ hnc hcs).mp h2
  obtain ⟨hX, hY⟩ := solve_two_step (k := 2) hn₁ hn₂ hne hc1.2.2 hc2.2.2
  have hbAc : (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j) = 1 / 6 := by
    rw [sum_w_mulVec]; exact sub_eq_zero.mp hX
  exact ⟨(isOrder_three_iff_isOrderThree hnc).mpr ⟨hc1.1, hc1.2.1, hbAc⟩,
    (mul_eq_zero.mp hY).elim Or.inl (fun h ↦ Or.inr (sub_eq_zero.mp h))⟩
private lemma rkrls_o3_step {T : ButcherTableau s} [NeZero s] {n : ℕ} (hn : 1 ≤ n)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (ho3 : T.IsOrder 3) (hcond : T.weights 0 = 0 ∨ dotProduct (lastRowVec T) T.nodes = 1 / 2) :
    (rkrlsComposedTableau T n).IsOrder 3 := by
  have ho3' := (isOrder_three_iff_isOrderThree hnc).mp ho3
  have hbAc : (∑ i, T.weights i * (T.matrix *ᵥ T.nodes) i) = 1 / 6 := by
    rw [← sum_w_mulVec]; exact (isOrderThree_iff.mp ho3').2.2
  have hwc : T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2) = 0 := by
    rcases hcond with hw0 | hac
    · simp [hw0]
    · simp [hac]
  rw [r_o3_iff hn hnc hcs]
  exact ⟨ho3'.isOrderTwo, (isOrderThree_iff.mp ho3').2.1, by rw [hbAc, hwc]; norm_num⟩
/-- Two-step (`n₁ ≠ n₂`) algebraic RKRLS order `3` criterion: under node consistency and
`T.nodes ⟨s - 1, _⟩ = 1`, `(rkrlsComposedTableau T n₁).IsOrder 3` and
`(rkrlsComposedTableau T n₂).IsOrder 3` (`1 ≤ n₁, n₂`, `n₁ ≠ n₂`) imply `IsRKRLSOrder T 3`. -/
theorem isRKRLSOrder_three_of_rkrlsComposed_ne [NeZero s] {T : ButcherTableau s} {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hne : n₁ ≠ n₂) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h1 : (rkrlsComposedTableau T n₁).IsOrder 3) (h2 : (rkrlsComposedTableau T n₂).IsOrder 3) :
    IsRKRLSOrder T 3 := by
  obtain ⟨ho3, hcond⟩ := o3_cond_of_two hn₁ hn₂ hne hnc hcs h1 h2
  intro n hn; exact rkrls_o3_step (by omega : 1 ≤ n) hnc hcs ho3 hcond
/-- Two-step (`n = 2, 3`) sufficiency for algebraic RKRLS order `3`: under node consistency and
`T.nodes ⟨s - 1, _⟩ = 1`, order `3` at `n = 2` and `n = 3` implies `IsRKRLSOrder T 3`. -/
theorem isRKRLSOrder_three_of_rkrlsComposed_two_three [NeZero s] {T : ButcherTableau s}
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h2 : (rkrlsComposedTableau T 2).IsOrder 3) (h3 : (rkrlsComposedTableau T 3).IsOrder 3) :
    IsRKRLSOrder T 3 :=
  isRKRLSOrder_three_of_rkrlsComposed_ne (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) (by omega)
    hnc hcs h2 h3
/-- Algebraic characterization of RKRLS order `3`: under node consistency and
`T.nodes ⟨s - 1, _⟩ = 1`, `IsRKRLSOrder T 3` holds iff `T.IsOrder 3` and either
`T.weights 0 = 0` or `dotProduct (lastRowVec T) T.nodes = 1 / 2`. -/
theorem isRKRLSOrder_three_iff [NeZero s] {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1) :
    IsRKRLSOrder T 3 ↔
      T.IsOrder 3 ∧ (T.weights 0 = 0 ∨ dotProduct (lastRowVec T) T.nodes = 1 / 2) :=
  ⟨fun h ↦ o3_cond_of_two (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) (by omega) hnc hcs
      (h 2 le_rfl) (h 3 (by omega)),
    fun ⟨ho3, hcond⟩ n hn ↦ rkrls_o3_step (by omega : 1 ≤ n) hnc hcs ho3 hcond⟩
private lemma o4_cond_of_two {T : ButcherTableau s} [NeZero s] {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (hn₂ : 1 ≤ n₂) (hne : n₁ ≠ n₂) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h1 : (rkrlsComposedTableau T n₁).IsOrder 4) (h2 : (rkrlsComposedTableau T n₂).IsOrder 4) :
    T.IsOrder 4 ∧
      (((T.weights ᵥ* T.matrix) 0 = 0 ∧ T.weights 0 = 0) ∨
       (dotProduct (lastRowVec T) T.nodes = 1 / 2 ∧ T.weights 0 = 0) ∨
       (dotProduct (lastRowVec T) T.nodes = 1 / 2 ∧
        dotProduct (lastRowVec T) (T.matrix *ᵥ T.nodes) = 1 / 6 ∧
        dotProduct (lastRowVec T) (fun i ↦ T.nodes i ^ 2) = 1 / 3)) := by
  obtain ⟨ho3T, hcond3⟩ := o3_cond_of_two hn₁ hn₂ hne hnc hcs
    (h1.mono (by omega)) (h2.mono (by omega))
  have ho3 := (isOrder_three_iff_isOrderThree hnc).mp ho3T
  have hbAc : (∑ i, T.weights i * (T.matrix *ᵥ T.nodes) i) = 1 / 6 := by
    rw [← sum_w_mulVec]; exact (isOrderThree_iff.mp ho3).2.2
  have hwc : T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2) = 0 := by
    rcases hcond3 with hw0 | hac
    · simp [hw0]
    · simp [hac]
  have hc1 := (r_o4_of3 hn₁ hnc hcs ho3T hwc).mp h1
  have hc2 := (r_o4_of3 hn₂ hnc hcs ho3T hwc).mp h2
  obtain ⟨hAc2X, hAc2Y⟩ := solve_two_step (k := 3) hn₁ hn₂ hne hc1.2.1 hc2.2.1
  obtain ⟨hA2cX, hA2cY⟩ := solve_two_step (k := 3) hn₁ hn₂ hne hc1.2.2.2 hc2.2.2.2
  have haAc_eq : dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes) =
      dotProduct (lastRowVec T) (T.matrix *ᵥ T.nodes) - 1 / 6 := by
    change (∑ j, (lastRowVec T j - T.weights j) * (T.matrix *ᵥ T.nodes) j) = _
    simp_rw [sub_mul, Finset.sum_sub_distrib, hbAc]; rfl
  refine ⟨(isOrder_four_iff hnc).mpr
    ⟨ho3, hc1.1, sub_eq_zero.mp hAc2X, hc1.2.2.1, sub_eq_zero.mp hA2cX⟩, ?_⟩
  rcases hcond3 with hw0 | hac
  · rw [hw0, zero_mul, zero_add] at hA2cY
    exact (mul_eq_zero.mp hA2cY).elim (fun h ↦ Or.inl ⟨h, hw0⟩)
      (fun h ↦ Or.inr (Or.inl ⟨sub_eq_zero.mp h, hw0⟩))
  · by_cases hw0 : T.weights 0 = 0
    · exact Or.inr (Or.inl ⟨hac, hw0⟩)
    · have haAc : dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes) = 0 := by
        rw [hac, sub_self, mul_zero, add_zero] at hA2cY
        exact (mul_eq_zero.mp hA2cY).resolve_left hw0
      rw [haAc_eq] at haAc
      exact Or.inr (Or.inr ⟨hac, by linarith,
        sub_eq_zero.mp ((mul_eq_zero.mp hAc2Y).resolve_left hw0)⟩)
private lemma rkrls_o4_step {T : ButcherTableau s} [NeZero s] {n : ℕ} (hn : 1 ≤ n)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (ho4T : T.IsOrder 4)
    (hcond : ((T.weights ᵥ* T.matrix) 0 = 0 ∧ T.weights 0 = 0) ∨
      (dotProduct (lastRowVec T) T.nodes = 1 / 2 ∧ T.weights 0 = 0) ∨
      (dotProduct (lastRowVec T) T.nodes = 1 / 2 ∧
       dotProduct (lastRowVec T) (T.matrix *ᵥ T.nodes) = 1 / 6 ∧
       dotProduct (lastRowVec T) (fun i ↦ T.nodes i ^ 2) = 1 / 3)) :
    (rkrlsComposedTableau T n).IsOrder 4 := by
  have ho4 := (isOrder_four_iff hnc).mp ho4T; have ho3 := ho4.1
  have hbAc : (∑ i, T.weights i * (T.matrix *ᵥ T.nodes) i) = 1 / 6 := by
    rw [← sum_w_mulVec]; exact (isOrderThree_iff.mp ho3).2.2
  have haAc_eq : dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes) =
      dotProduct (lastRowVec T) (T.matrix *ᵥ T.nodes) - 1 / 6 := by
    change (∑ j, (lastRowVec T j - T.weights j) * (T.matrix *ᵥ T.nodes) j) = _
    simp_rw [sub_mul, Finset.sum_sub_distrib, hbAc]; rfl
  have hwc : T.weights 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2) = 0 := by
    rcases hcond with ⟨_, hw0⟩ | ⟨hac, _⟩ | ⟨hac, _, _⟩
    · simp [hw0]
    · simp [hac]
    · simp [hac]
  rw [r_o4_of3 hn hnc hcs ((isOrder_three_iff_isOrderThree hnc).mpr ho3) hwc]
  refine ⟨ho4.2.1, ?_, ho4.2.2.2.1, ?_⟩
  · have hc2 : T.weights 0 * (dotProduct (lastRowVec T) (fun j ↦ T.nodes j ^ 2) - 1 / 3) = 0 := by
      rcases hcond with ⟨_, hw0⟩ | ⟨_, hw0⟩ | ⟨_, _, hac2⟩
      · simp [hw0]
      · simp [hw0]
      · simp [hac2]
    rw [ho4.2.2.1, hc2]; norm_num
  · have hcA : T.weights 0 * dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes) +
        (T.weights ᵥ* T.matrix) 0 * (dotProduct (lastRowVec T) T.nodes - 1 / 2) = 0 := by
      rcases hcond with ⟨hwA0, hw0⟩ | ⟨hac, hw0⟩ | ⟨hac, haAc, _⟩
      · simp [hwA0, hw0]
      · simp [hac, hw0]
      · simp [hac, haAc_eq, haAc]
    rw [ho4.2.2.2.2, hcA]; norm_num
/-- Two-step (`n₁ ≠ n₂`) algebraic RKRLS order `4` criterion: under node consistency and
`T.nodes ⟨s - 1, _⟩ = 1`, `(rkrlsComposedTableau T n₁).IsOrder 4` and
`(rkrlsComposedTableau T n₂).IsOrder 4` (`1 ≤ n₁, n₂`, `n₁ ≠ n₂`) imply `IsRKRLSOrder T 4`. -/
theorem isRKRLSOrder_four_of_rkrlsComposed_ne [NeZero s] {T : ButcherTableau s} {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hne : n₁ ≠ n₂) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h1 : (rkrlsComposedTableau T n₁).IsOrder 4) (h2 : (rkrlsComposedTableau T n₂).IsOrder 4) :
    IsRKRLSOrder T 4 := by
  obtain ⟨ho4, hcond⟩ := o4_cond_of_two hn₁ hn₂ hne hnc hcs h1 h2
  intro n hn; exact rkrls_o4_step (by omega : 1 ≤ n) hnc hcs ho4 hcond
/-- Two-step (`n = 3, 4`) sufficiency for algebraic RKRLS order `4`: under node consistency and
`T.nodes ⟨s - 1, _⟩ = 1`, order `4` at `n = 3` and `n = 4` implies `IsRKRLSOrder T 4`. -/
theorem isRKRLSOrder_four_of_rkrlsComposed_three_four [NeZero s] {T : ButcherTableau s}
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    (h3 : (rkrlsComposedTableau T 3).IsOrder 4) (h4 : (rkrlsComposedTableau T 4).IsOrder 4) :
    IsRKRLSOrder T 4 :=
  isRKRLSOrder_four_of_rkrlsComposed_ne (by omega : 1 ≤ 3) (by omega : 1 ≤ 4) (by omega)
    hnc hcs h3 h4
/-- Algebraic characterization of RKRLS order `4`: under node consistency and
`T.nodes ⟨s - 1, _⟩ = 1`, `IsRKRLSOrder T 4` holds iff `T.IsOrder 4` and at least one of the three
additional coefficient conditions holds. -/
theorem isRKRLSOrder_four_iff [NeZero s] {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1) :
    IsRKRLSOrder T 4 ↔
      T.IsOrder 4 ∧
        (((T.weights ᵥ* T.matrix) 0 = 0 ∧ T.weights 0 = 0) ∨
         (dotProduct (lastRowVec T) T.nodes = 1 / 2 ∧ T.weights 0 = 0) ∨
         (dotProduct (lastRowVec T) T.nodes = 1 / 2 ∧
          dotProduct (lastRowVec T) (T.matrix *ᵥ T.nodes) = 1 / 6 ∧
          dotProduct (lastRowVec T) (fun i ↦ T.nodes i ^ 2) = 1 / 3)) :=
  ⟨fun h ↦ o4_cond_of_two (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) (by omega) hnc hcs
      (h 2 le_rfl) (h 3 (by omega)),
    fun ⟨ho4, hcond⟩ n hn ↦ rkrls_o4_step (by omega : 1 ≤ n) hnc hcs ho4 hcond⟩
private lemma b_g_m_zero {T : ButcherTableau s} [NeZero s] (n : ℕ) (hw0 : T.weights 0 = 0)
    (g v : Fin (n * s) → ℝ) :
    (∑ i, (rkrlsComposedTableau T n).weights i * g i * (rkrlsPerturbMatrix T n *ᵥ v) i) = 0 := by
  change (fun i ↦ (rkrlsComposedTableau T n).weights i * g i) ⬝ᵥ
    (rkrlsPerturbMatrix T n *ᵥ v) = 0
  rw [Matrix.dotProduct_mulVec, bg_vecMul_m n hw0 g, zero_dotProduct]
private lemma b_rA2_eq {T : ButcherTableau s} [NeZero s] (n : ℕ) (hw0 : T.weights 0 = 0)
    (hwA0 : (T.weights ᵥ* T.matrix) 0 = 0) (u : Fin (n * s) → ℝ) :
    (∑ i, (rkrlsComposedTableau T n).weights i *
        ((rkrlsComposedTableau T n).matrix *ᵥ ((rkrlsComposedTableau T n).matrix *ᵥ u)) i) =
      ∑ i, (composedTableau T n).weights i *
        ((composedTableau T n).matrix *ᵥ ((composedTableau T n).matrix *ᵥ u)) i := by
  have hs : ∀ i, ((rkrlsComposedTableau T n).matrix *ᵥ ((rkrlsComposedTableau T n).matrix *ᵥ u)) i
      = ((composedTableau T n).matrix *ᵥ ((composedTableau T n).matrix *ᵥ u)) i +
        ((composedTableau T n).matrix *ᵥ (rkrlsPerturbMatrix T n *ᵥ u)) i +
        (rkrlsPerturbMatrix T n *ᵥ ((rkrlsComposedTableau T n).matrix *ᵥ u)) i := fun i ↦ by
    rw [rkrlsComposedTableau_matrix_eq_add]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply]; ring
  simp_rw [hs, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i, (rkrlsComposedTableau T n).weights i *
        ((composedTableau T n).matrix *ᵥ (rkrlsPerturbMatrix T n *ᵥ u)) i) = 0 := by
    rw [rw_weights_eq, sum_w_vecMul]
    change ((composedTableau T n).weights ᵥ* (composedTableau T n).matrix) ⬝ᵥ
        (rkrlsPerturbMatrix T n *ᵥ u) = 0
    rw [Matrix.dotProduct_mulVec, weights_mul_composed_vecMul_rkrlsPerturbMatrix_eq_zero n hw0 hwA0,
      zero_dotProduct]
  have h2 : (∑ i, (rkrlsComposedTableau T n).weights i *
        (rkrlsPerturbMatrix T n *ᵥ ((rkrlsComposedTableau T n).matrix *ᵥ u)) i) = 0 := by
    simpa using b_g_m_zero n hw0 (fun _ ↦ 1) ((rkrlsComposedTableau T n).matrix *ᵥ u)
  rw [h1, h2, add_zero, add_zero, rw_weights_eq]
/-- Sufficient conditions for algebraic RKRLS order `5`: if `T` has order `p ≥ 5` with node
consistency, `T.nodes ⟨s - 1, _⟩ = 1`, `T.weights 0 = 0`, `(T.weights ᵥ* T.matrix) 0 = 0`, and
`dotProduct (lastRowVec T) T.nodes = 1 / 2`, then `IsRKRLSOrder T 5`. -/
theorem isRKRLSOrder_five_of [NeZero s] {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ = 1)
    {p : ℕ} (hp : 5 ≤ p) (ho : T.IsOrder p) (hw0 : T.weights 0 = 0)
    (hwA0 : (T.weights ᵥ* T.matrix) 0 = 0) (hac : dotProduct (lastRowVec T) T.nodes = 1 / 2) :
    IsRKRLSOrder T 5 := by
  have ho5 : T.IsOrder 5 := ho.mono hp; have ho4 : T.IsOrder 4 := ho5.mono (by omega)
  have ho2 : T.IsOrderTwo := (isOrder_two_iff_isOrderTwo hnc).mp (ho4.mono (by omega))
  have ho1 := ho2.isOrderOne; intro n hn; have hn1 : 1 ≤ n := by omega
  have h5C := (isOrder_five_iff (isNodeConsistent_composedTableau hnc ho1 hn1)).mp
    (isOrder_five_composedTableau hn1 hnc ho5)
  have h4R : (rkrlsComposedTableau T n).IsOrder 4 :=
    (isRKRLSOrder_four_iff hnc hcs).mpr ⟨ho4, Or.inl ⟨hwA0, hw0⟩⟩ n hn
  have hAc : (rkrlsComposedTableau T n).matrix *ᵥ (rkrlsComposedTableau T n).nodes =
      (composedTableau T n).matrix *ᵥ (composedTableau T n).nodes := by
    rw [rkrlsComposedTableau_matrix_eq_add, Matrix.add_mulVec,
      rkrlsPerturbMatrix_mulVec_nodes_eq_zero n ho2 hnc hcs hac, add_zero, rw_nodes_eq]
  have hKill1 : ∀ v : Fin (n * s) → ℝ, (∑ i, (rkrlsComposedTableau T n).weights i *
        ((rkrlsComposedTableau T n).matrix *ᵥ v) i) = ∑ i,
        (composedTableau T n).weights i * ((composedTableau T n).matrix *ᵥ v) i := fun v ↦ by
    have hsp := b_rA_split1 T n v
    have hz := b_g_m_zero n hw0 (fun _ ↦ 1) v; simp only [mul_one] at hz
    rw [hz, add_zero] at hsp; exact hsp
  have hKillc : ∀ v : Fin (n * s) → ℝ, (∑ i, (rkrlsComposedTableau T n).weights i *
        (rkrlsComposedTableau T n).nodes i * ((rkrlsComposedTableau T n).matrix *ᵥ v) i) =
      ∑ i, (composedTableau T n).weights i * (composedTableau T n).nodes i *
        ((composedTableau T n).matrix *ᵥ v) i := fun v ↦ by
    have hsp := b_rA_split T n (rkrlsComposedTableau T n).nodes v
    rw [b_g_m_zero n hw0 _ v, add_zero, rw_nodes_eq] at hsp; exact hsp
  rw [isOrder_five_iff (isNodeConsistent_rkrlsComposedTableau hnc ho1 (NeZero.pos s) hcs hn1)]
  refine ⟨h4R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [rw_weights_eq, rw_nodes_eq] using h5C.2.1
  · rw [hAc]; simpa [rw_weights_eq, rw_nodes_eq] using h5C.2.2.1
  · rw [hAc]; simpa [rw_weights_eq] using h5C.2.2.2.1
  · rw [hKillc, ← rw_nodes_eq]; simpa [rw_nodes_eq] using h5C.2.2.2.2.1
  · rw [hKillc, hAc]; exact h5C.2.2.2.2.2.1
  · rw [hKill1]; simpa [rw_nodes_eq] using h5C.2.2.2.2.2.2.1
  · rw [hKill1, hAc]; simpa [rw_nodes_eq] using h5C.2.2.2.2.2.2.2.1
  · rw [b_rA2_eq n hw0 hwA0]; simpa [rw_nodes_eq] using h5C.2.2.2.2.2.2.2.2.1
  · rw [b_rA2_eq n hw0 hwA0, hAc]; exact h5C.2.2.2.2.2.2.2.2.2
end RKRLSOrderCharacterization
end ButcherTableau

section OrderWitnesses
open ButcherTableau
/-- Classical 2-stage explicit Heun has algebraic RKRLS order `2`. -/
theorem heunTableau_isRKRLSOrder_two : IsRKRLSOrder heunTableau 2 :=
  (isRKRLSOrder_two_iff heunTableau_isNodeConsistent heunTableau_nodes_one).mpr
    ((isOrder_two_iff_isOrderTwo heunTableau_isNodeConsistent).mpr heunTableau_isOrderTwo)
/-- Classical 2-stage explicit Heun does not have algebraic RKRLS order `3`. -/
theorem not_heunTableau_isRKRLSOrder_three : ¬ IsRKRLSOrder heunTableau 3 := fun h3 ↦
  not_heunTableau_isOrderThree ((isOrder_three_iff_isOrderThree heunTableau_isNodeConsistent).mp
    (((isRKRLSOrder_three_iff heunTableau_isNodeConsistent heunTableau_nodes_one).mp h3).1))
/-- Classical 4-stage RK4 has algebraic RKRLS order `3` (since `a^T c = 1 / 2`). -/
theorem classicRK4Tableau_isRKRLSOrder_three : IsRKRLSOrder classicRK4Tableau 3 := by
  have hcs : classicRK4Tableau.nodes ⟨4 - 1, by decide⟩ = 1 := by simp
  rw [isRKRLSOrder_three_iff classicRK4Tableau_isNodeConsistent hcs]
  refine ⟨classicRK4Tableau_isOrder_four.mono (by omega), Or.inr ?_⟩
  simp only [dotProduct, Fin.sum_univ_four, classicRK4Tableau_nodes_apply]
  norm_num [lastRowVec_apply, classicRK4Tableau_matrix_apply]
/-- Classical 4-stage RK4 does not have algebraic RKRLS order `4`. -/
theorem not_classicRK4Tableau_isRKRLSOrder_four : ¬ IsRKRLSOrder classicRK4Tableau 4 := by
  have hcs : classicRK4Tableau.nodes ⟨4 - 1, by decide⟩ = 1 := by simp
  rw [isRKRLSOrder_four_iff classicRK4Tableau_isNodeConsistent hcs]
  rintro ⟨_, ⟨_, hw0⟩ | ⟨_, hw0⟩ | ⟨_, haAc, _⟩⟩
  · norm_num [classicRK4Tableau_weights_apply] at hw0
  · norm_num [classicRK4Tableau_weights_apply] at hw0
  · simp only [dotProduct, Fin.sum_univ_four, Matrix.mulVec, classicRK4Tableau_matrix_apply,
      classicRK4Tableau_nodes_apply] at haAc
    norm_num [lastRowVec_apply] at haAc
/-- Existence of a 4-stage explicit node-consistent tableau with algebraic RKRLS order `4`. -/
theorem exists_rkrlsOrder_four_tableau : ∃ T : ButcherTableau 4,
    T.IsExplicit ∧ T.IsNodeConsistent ∧ IsRKRLSOrder T 4 := by
  let T : ButcherTableau 4 :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 6 | 2, 0 => -5 / 6 | 2, 1 => 3 / 2
        | 3, 0 => 7 / 2 | 3, 1 => -25 / 6 | 3, 2 => 5 / 3 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 2 / 5 | 2 => 1 / 2 | _ => 1 / 10
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 6 | 2 => 2 / 3 | _ => 1 }
  have hE : T.IsExplicit := by
    rw [isExplicit_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [T]
  have hnc : T.IsNodeConsistent := by
    rw [isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]; fin_cases i <;> norm_num [T]
  have hcs : T.nodes ⟨4 - 1, by decide⟩ = 1 := by simp [T]
  have hAc : ∀ i : Fin 4, (T.matrix *ᵥ T.nodes) i =
      match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 / 4 | _ => 5 / 12 := fun i ↦ by
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, T, Matrix.of_apply] <;> norm_num
  have hAc2 : ∀ i : Fin 4, (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i =
      match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 / 24 | _ => 5 / 8 := fun i ↦ by
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, T, Matrix.of_apply] <;> norm_num
  have ho4 : T.IsOrder 4 := by
    rw [isOrder_four_iff hnc]; refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [isOrderOne_iff, Fin.sum_univ_four]; norm_num [T]
    · rw [Fin.sum_univ_four]; norm_num [T]
    · rw [Fin.sum_univ_four]; norm_num [T]
    · simp only [Fin.sum_univ_four, T, Matrix.of_apply]; norm_num
    · rw [Fin.sum_univ_four]; norm_num [T]
    · simp_rw [Fin.sum_univ_four, hAc2]; norm_num [T]
    · simp_rw [Fin.sum_univ_four, hAc]; norm_num [T]
    · simp_rw [Fin.sum_univ_four, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hAc]; norm_num [T]
  refine ⟨T, hE, hnc, (isRKRLSOrder_four_iff hnc hcs).mpr ⟨ho4, Or.inl ⟨?_, ?_⟩⟩⟩
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, T, Matrix.of_apply]; norm_num
  · simp [T]
/-- Counterexample showing sharpness of the repaired fourth perturbation annihilation condition:
there exists an explicit, node-consistent 3-stage tableau `T` of order `2` with `T.nodes 2 = 1`
and `dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes) = 0`, yet
`rkrlsPerturbMatrix T 3 *ᵥ ((composedTableau T 3).matrix *ᵥ (composedTableau T 3).nodes) ≠ 0`. -/
theorem exists_rkrlsPerturbMatrix_mulVec_composed_nodes_ne_zero :
    ∃ T : ButcherTableau 3, T.IsExplicit ∧ T.IsNodeConsistent ∧ T.IsOrder 2 ∧
      T.nodes ⟨3 - 1, by decide⟩ = 1 ∧
      dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes) = 0 ∧
      rkrlsPerturbMatrix T 3 *ᵥ
        ((composedTableau T 3).matrix *ᵥ (composedTableau T 3).nodes) ≠ 0 := by
  let T : ButcherTableau 3 :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 0 => 1 | _, _ => 0
      weights := fun i ↦ match i.1 with | 1 => 1 | _ => 0
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1 }
  have hE : T.IsExplicit := by
    rw [isExplicit_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [T]
  have hnc : T.IsNodeConsistent := by
    rw [isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_three]; fin_cases i <;> norm_num [T]
  have ho2 : T.IsOrderTwo := by refine ⟨?_, ?_⟩ <;> simp [Fin.sum_univ_three, T]
  have hcs : T.nodes ⟨3 - 1, by decide⟩ = 1 := by simp [T]
  have haAc : dotProduct (lastRowVec T - T.weights) (T.matrix *ᵥ T.nodes) = 0 := by
    simp [T, dotProduct, Matrix.mulVec, lastRowVec_apply, Fin.sum_univ_three]
  refine ⟨T, hE, hnc, (isOrder_two_iff_isOrderTwo hnc).mpr ho2, hcs, haAc, ?_⟩
  intro hzero; have hval := congrFun hzero ⟨2 * 3, by decide⟩
  rw [rkrlsPerturbMatrix_mulVec_composed_nodes_block_zero 3 ho2 hnc hcs
    (I := ⟨2, by decide⟩) (by decide), haAc, add_zero, Pi.zero_apply] at hval
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, T] at hval
  norm_num [lastRowVec_apply] at hval
end OrderWitnesses
end Papers.arxiv_2607_06788
