module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08246.CliffordFourier

/-!
# Word-Reordering Error on $H_q$ and Dimension Bounds for Almost Anticommuting Matrices

This module finishes Section 4.3 of Pellegrino and Raposo on almost anticommuting matrices,
combining the finite Clifford $2$-group spinor sector dimension bound (`CliffordGroup`) and the
central-character Fourier lower bound (`CliffordFourier`):
1. Normal-form word products $X^u = X_1^{u_1} \cdots X_q^{u_q}$ and the map
   $f(z^a x_1^{u_1} \cdots x_q^{u_q}) = (-I_d)^a X^u$;
2. Pointwise telescoping bound $\|X^u X^v - (-1)^{c(u,v)} X^{u+v}\|_{2,d} \le
   \sum_{i > j} u_i v_j \|X_i X_j + X_j X_i\|_{2,d}$ and averaged $L^2$ error bound
   $\mathbb{E}_{g,h \in H_q} \|f(gh) - f(g)f(h)\|_{2,d}^2 \le \frac{N}{4} \sum_{j < i} e_{ji}^2$;
3. Dimension lower bounds for almost anticommuting unitary involutions ($2^{\lfloor q/2 \rfloor} \ge
   4 d$) and orthogonal matrix dilations ($2^{\lfloor q/2 \rfloor} \ge 8 n$).

## Main declarations

* `Papers.arxiv_2608_08246.cliffordWordProd`, `Papers.arxiv_2608_08246.cliffordWordMap`:
  normal-form word product and word map $H_q \to U(d)$.
* `Papers.arxiv_2608_08246.cliffordWordProd_reorder_norm2_le`,
  `Papers.arxiv_2608_08246.normal_word_error_le`: pointwise and averaged word-reordering error
  bounds.
* `Papers.arxiv_2608_08246.average_clifford_dimension_ge`,
  `Papers.arxiv_2608_08246.average_clifford_obstruction`,
  `Papers.arxiv_2608_08246.average_orthogonal_dilation_obstruction`: dimension bounds for
  almost anticommuting unitary involutions and orthogonal dilations.

## Source correspondence

* Section 4.3 (end): word-reordering error on $H_q$, average anticommutator lower bound, and
  dimension bound for almost anticommuting matrices, proved in Lean with standard axioms.

## Formalization Notes

None.
-/

public section

open scoped Matrix ComplexConjugate InnerProductSpace Kronecker

namespace Papers.arxiv_2608_08246

/-! ### 5. Word-reordering error on $H_q$ and dimension bound for almost anticommuting matrices -/

section CliffordWordBounds

/-- Sign factor $(-1)^a \in \{1, -1\}$ associated with $a \in \mathbb{F}_2$. -/
def cliffordSign (a : ZMod 2) : ℂ := (-1 : ℂ) ^ a.val

theorem cliffordSign_def (a : ZMod 2) : cliffordSign a = (-1 : ℂ) ^ a.val := by rfl

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private theorem cliffordSign_zero : cliffordSign 0 = 1 := by simp [cliffordSign_def]

private theorem cliffordSign_one : cliffordSign 1 = -1 := by
  rw [cliffordSign_def, show (1 : ZMod 2).val = 1 from rfl, pow_one]

private theorem cliffordSign_add (a b : ZMod 2) :
    cliffordSign (a + b) = cliffordSign a * cliffordSign b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  fin_cases a <;> fin_cases b
  · change cliffordSign (0 + 0) = cliffordSign 0 * cliffordSign 0; simp [cliffordSign_zero]
  · change cliffordSign (0 + 1) = cliffordSign 0 * cliffordSign 1; simp [cliffordSign_zero]
  · change cliffordSign (1 + 0) = cliffordSign 1 * cliffordSign 0; simp [cliffordSign_zero]
  · change cliffordSign (1 + 1) = cliffordSign 1 * cliffordSign 1
    rw [h11, cliffordSign_zero, cliffordSign_one]; norm_num

private theorem norm_cliffordSign (a : ZMod 2) : ‖cliffordSign a‖ = 1 := by
  fin_cases a
  · change ‖cliffordSign 0‖ = 1; simp [cliffordSign_zero]
  · change ‖cliffordSign 1‖ = 1; simp [cliffordSign_one]

/-- Ordered matrix word product $X^u = X_1^{u_1} \cdots X_q^{u_q}$ for $u \in \mathbb{F}_2^q$. -/
noncomputable def cliffordWordProd {q d : ℕ} (X : Fin q → Matrix (Fin d) (Fin d) ℂ)
    (u : Fin q → ZMod 2) : Matrix (Fin d) (Fin d) ℂ :=
  (List.ofFn (fun i : Fin q ↦ (X i) ^ (u i).val)).prod

theorem cliffordWordProd_def {q d : ℕ} (X : Fin q → Matrix (Fin d) (Fin d) ℂ)
    (u : Fin q → ZMod 2) :
    cliffordWordProd X u = (List.ofFn (fun i : Fin q ↦ (X i) ^ (u i).val)).prod := by
  rfl

private theorem cliffordWordProd_zero_len {d : ℕ} (X : Fin 0 → Matrix (Fin d) (Fin d) ℂ)
    (u : Fin 0 → ZMod 2) : cliffordWordProd X u = 1 := by
  simp [cliffordWordProd_def]

private theorem cliffordWordProd_succ {q d : ℕ} (X : Fin (q + 1) → Matrix (Fin d) (Fin d) ℂ)
    (u : Fin (q + 1) → ZMod 2) :
    cliffordWordProd X u =
      cliffordWordProd (X ∘ Fin.castSucc) (u ∘ Fin.castSucc) *
        (X (Fin.last q)) ^ (u (Fin.last q)).val := by
  simp only [cliffordWordProd_def, List.ofFn_succ', List.prod_concat, Function.comp_apply]

theorem cliffordWordProd_mem_unitaryGroup {q d : ℕ} (X : Fin q → Matrix.unitaryGroup (Fin d) ℂ)
    (u : Fin q → ZMod 2) :
    cliffordWordProd (fun i ↦ (X i).1) u ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  induction q with
  | zero =>
    rw [cliffordWordProd_zero_len]
    exact OneMemClass.one_mem _
  | succ q ih =>
    rw [cliffordWordProd_succ]
    exact Submonoid.mul_mem _ (ih (fun i ↦ X i.castSucc) (u ∘ Fin.castSucc))
      (Submonoid.pow_mem _ (X (Fin.last q)).2 _)

/-- The normal-form word map $f : H_q \to U(d)$ sending $(a, u) \in H_q$ to
$(-I_d)^a X_1^{u_1} \cdots X_q^{u_q}$. -/
noncomputable def cliffordWordMap {q d : ℕ} (X : Fin q → Matrix.unitaryGroup (Fin d) ℂ)
    (g : CliffordTwoGroup q) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨cliffordSign g.central • cliffordWordProd (fun i ↦ (X i).1) g.vec, by
    have hW := cliffordWordProd_mem_unitaryGroup X g.vec
    rw [Matrix.mem_unitaryGroup_iff] at hW ⊢
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]
    have hs : star (cliffordSign g.central) * cliffordSign g.central = 1 := by
      rcases zmod2_eq_zero_or_one g.central with hg | hg
      · simp [hg, cliffordSign_zero]
      · simp [hg, cliffordSign_one]
    rw [hs, one_smul]
    simpa only [Matrix.star_eq_conjTranspose] using hW⟩

theorem cliffordWordMap_coe {q d : ℕ} (X : Fin q → Matrix.unitaryGroup (Fin d) ℂ)
    (g : CliffordTwoGroup q) :
    (cliffordWordMap X g).1 =
      cliffordSign g.central • cliffordWordProd (fun i ↦ (X i).1) g.vec := by
  rfl

/-- `cliffordWordMap` satisfies $f(z g) = -f(g)$ on the central involution $z$ of $H_q$. -/
theorem cliffordWordMap_central_mul {q d : ℕ} (X : Fin q → Matrix.unitaryGroup (Fin d) ℂ)
    (g : CliffordTwoGroup q) :
    (cliffordWordMap X (cliffordCentral q * g)).1 = -(cliffordWordMap X g).1 := by
  rw [cliffordWordMap_coe, cliffordWordMap_coe, CliffordTwoGroup.mul_central,
    CliffordTwoGroup.mul_vec, cliffordCentral_def, cliffordCocycle_zero_left, add_zero, zero_add,
    cliffordSign_add, cliffordSign_one, mul_comm (-1 : ℂ), ← smul_smul, neg_one_smul, smul_neg]

private theorem involutive_pow_val_mul' {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M * M = 1) (a b : ZMod 2) :
    M ^ a.val * M ^ b.val = M ^ (a + b).val := by
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  fin_cases a <;> fin_cases b
  · change M ^ (0 : ZMod 2).val * M ^ (0 : ZMod 2).val = M ^ (0 + 0 : ZMod 2).val; simp [hval0]
  · change M ^ (0 : ZMod 2).val * M ^ (1 : ZMod 2).val = M ^ (0 + 1 : ZMod 2).val
    simp [hval0, hval1]
  · change M ^ (1 : ZMod 2).val * M ^ (0 : ZMod 2).val = M ^ (1 + 0 : ZMod 2).val
    simp [hval0, hval1]
  · change M ^ (1 : ZMod 2).val * M ^ (1 : ZMod 2).val = M ^ (1 + 1 : ZMod 2).val
    rw [h11, hval1, hval0, pow_one, pow_zero]
    exact hM

private theorem cliffordCocycle_succ' {q : ℕ} (u v : Fin (q + 1) → ZMod 2) :
    cliffordCocycle u v =
      cliffordCocycle (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) +
        ∑ j : Fin q, u (Fin.last q) * v (Fin.castSucc j) := by
  rw [cliffordCocycle_def, Fin.sum_univ_castSucc, cliffordCocycle_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilt : Finset.univ.filter (· < Fin.castSucc i) =
        (Finset.univ.filter (· < i)).map Fin.castSuccEmb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      refine ⟨fun hk ↦ ⟨⟨k.val, Nat.lt_trans hk i.isLt⟩, hk, rfl⟩, ?_⟩
      rintro ⟨j, hj, rfl⟩
      exact Fin.castSucc_lt_castSucc_iff.mpr hj
    rw [hfilt, Finset.sum_map]; rfl
  · have hfilt : Finset.univ.filter (· < Fin.last q) = Finset.univ.map Fin.castSuccEmb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply, Fin.lt_last_iff_ne_last]
      refine ⟨fun hk ↦ ?_, ?_⟩
      · have hne : k.val ≠ q := fun h ↦ hk (Fin.ext h)
        exact ⟨⟨k.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hne⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact Fin.castSucc_ne_last j
    rw [hfilt, Finset.sum_map]; rfl

private theorem commute_pow_cliffordWordProd_norm2_le {q d : ℕ}
    (Y : Matrix.unitaryGroup (Fin d) ℂ) (X : Fin q → Matrix.unitaryGroup (Fin d) ℂ)
    (a : ZMod 2) (v : Fin q → ZMod 2) :
    matrixNorm2 (Y.1 ^ a.val * cliffordWordProd (fun j ↦ (X j).1) v -
        cliffordSign (∑ j : Fin q, a * v j) •
          (cliffordWordProd (fun j ↦ (X j).1) v * Y.1 ^ a.val)) ≤
      ∑ j : Fin q,
        if a = 1 ∧ v j = 1 then matrixNorm2 (Y.1 * (X j).1 + (X j).1 * Y.1) else 0 := by
  induction q with
  | zero =>
    rw [cliffordWordProd_zero_len]
    simp [cliffordSign_zero]
  | succ q ih =>
    rw [cliffordWordProd_succ, Fin.sum_univ_castSucc, cliffordSign_add,
      Fin.sum_univ_castSucc (f := fun j : Fin (q + 1) ↦
        if a = 1 ∧ v j = 1 then matrixNorm2 (Y.1 * (X j).1 + (X j).1 * Y.1) else 0)]
    let X' : Fin q → Matrix.unitaryGroup (Fin d) ℂ := fun j ↦ X j.castSucc
    let v' : Fin q → ZMod 2 := v ∘ Fin.castSucc
    let W := cliffordWordProd (fun j ↦ (X' j).1) v'
    let Z := (X (Fin.last q)).1 ^ (v (Fin.last q)).val
    let s := cliffordSign (∑ j : Fin q, a * v' j)
    let t := cliffordSign (a * v (Fin.last q))
    have hsplit : Y.1 ^ a.val * (W * Z) - (s * t) • ((W * Z) * Y.1 ^ a.val) =
        (Y.1 ^ a.val * W - s • (W * Y.1 ^ a.val)) * Z +
          s • (W * (Y.1 ^ a.val * Z - t • (Z * Y.1 ^ a.val))) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
        smul_smul, Matrix.mul_assoc]
      abel
    have hW_unit : W ∈ Matrix.unitaryGroup (Fin d) ℂ := cliffordWordProd_mem_unitaryGroup X' v'
    have hZ_unit : Z ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      Submonoid.pow_mem _ (X (Fin.last q)).2 _
    have hs_norm : ‖s‖ = 1 := norm_cliffordSign _
    have h1 : matrixNorm2 ((Y.1 ^ a.val * W - s • (W * Y.1 ^ a.val)) * Z) ≤
        ∑ j : Fin q, if a = 1 ∧ v' j = 1 then
          matrixNorm2 (Y.1 * (X' j).1 + (X' j).1 * Y.1) else 0 := by
      rw [matrixNorm2_mul_unitary _ hZ_unit]
      exact ih X' v'
    have h2 : matrixNorm2 (s • (W * (Y.1 ^ a.val * Z - t • (Z * Y.1 ^ a.val)))) =
        if a = 1 ∧ v (Fin.last q) = 1 then
          matrixNorm2 (Y.1 * (X (Fin.last q)).1 + (X (Fin.last q)).1 * Y.1) else 0 := by
      rw [matrixNorm2_smul, hs_norm, one_mul, matrixNorm2_unitary_mul hW_unit]
      have ha0 : (0 : ZMod 2).val = 0 := rfl
      have ha1 : (1 : ZMod 2).val = 1 := rfl
      have h0ne1 : (0 : ZMod 2) ≠ 1 := by decide
      fin_cases a
      · change matrixNorm2 (Y.1 ^ (0 : ZMod 2).val * Z -
            cliffordSign (0 * v (Fin.last q)) • (Z * Y.1 ^ (0 : ZMod 2).val)) =
          if (0 : ZMod 2) = 1 ∧ v (Fin.last q) = 1 then _ else 0
        simp [ha0, cliffordSign_zero, h0ne1]
      · have hcase : ∀ c : ZMod 2,
            matrixNorm2 (Y.1 ^ (1 : ZMod 2).val * (X (Fin.last q)).1 ^ c.val -
              cliffordSign (1 * c) • ((X (Fin.last q)).1 ^ c.val * Y.1 ^ (1 : ZMod 2).val)) =
            if (1 : ZMod 2) = 1 ∧ c = 1 then
              matrixNorm2 (Y.1 * (X (Fin.last q)).1 + (X (Fin.last q)).1 * Y.1) else 0 := fun c ↦ by
          fin_cases c
          · change matrixNorm2 (Y.1 ^ (1 : ZMod 2).val * (X (Fin.last q)).1 ^ (0 : ZMod 2).val -
                cliffordSign (1 * 0) • ((X (Fin.last q)).1 ^ (0 : ZMod 2).val *
                  Y.1 ^ (1 : ZMod 2).val)) =
              if (1 : ZMod 2) = 1 ∧ (0 : ZMod 2) = 1 then _ else 0
            simp [ha0, ha1, cliffordSign_zero, h0ne1]
          · change matrixNorm2 (Y.1 ^ (1 : ZMod 2).val * (X (Fin.last q)).1 ^ (1 : ZMod 2).val -
                cliffordSign (1 * 1) • ((X (Fin.last q)).1 ^ (1 : ZMod 2).val *
                  Y.1 ^ (1 : ZMod 2).val)) =
              if (1 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1 then _ else 0
            simp [ha1, cliffordSign_one, sub_neg_eq_add]
        exact hcase (v (Fin.last q))
    change matrixNorm2 (Y.1 ^ a.val * (W * Z) - (s * t) • ((W * Z) * Y.1 ^ a.val)) ≤ _
    rw [hsplit]
    exact (matrixNorm2_add_le _ _).trans (by rw [h2]; exact add_le_add_left h1 _)

/-- **Pointwise word-reordering telescoping bound**: for unitary involutions $X_1, \dots, X_q$,
$\|X^u X^v - (-1)^{c(u,v)} X^{u+v}\|_{2,d} \le \sum_{i} \sum_{j < i} u_i v_j e_{ji}$. -/
theorem cliffordWordProd_reorder_norm2_le {q d : ℕ}
    (X : Fin q → Matrix.unitaryGroup (Fin d) ℂ)
    (hsq : ∀ i : Fin q, (X i).1 * (X i).1 = 1)
    (u v : Fin q → ZMod 2) :
    matrixNorm2 (cliffordWordProd (fun i ↦ (X i).1) u * cliffordWordProd (fun i ↦ (X i).1) v -
        cliffordSign (cliffordCocycle u v) •
          cliffordWordProd (fun i ↦ (X i).1) (u + v)) ≤
      ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
        if u i = 1 ∧ v j = 1 then
          matrixNorm2 ((X i).1 * (X j).1 + (X j).1 * (X i).1)
        else 0 := by
  induction q with
  | zero =>
    rw [cliffordWordProd_zero_len, cliffordWordProd_zero_len, cliffordWordProd_zero_len]
    have hc : cliffordCocycle u v = 0 := by simp [cliffordCocycle_def]
    rw [hc, cliffordSign_zero, one_smul, one_mul, sub_self, matrixNorm2_zero]
    simp
  | succ q ih =>
    rw [cliffordWordProd_succ, cliffordWordProd_succ, cliffordWordProd_succ, cliffordCocycle_succ',
      cliffordSign_add]
    let X' : Fin q → Matrix.unitaryGroup (Fin d) ℂ := fun j ↦ X j.castSucc
    let u' : Fin q → ZMod 2 := u ∘ Fin.castSucc
    let v' : Fin q → ZMod 2 := v ∘ Fin.castSucc
    let Wu := cliffordWordProd (fun j ↦ (X' j).1) u'
    let Wv := cliffordWordProd (fun j ↦ (X' j).1) v'
    let Wuv := cliffordWordProd (fun j ↦ (X' j).1) (u' + v')
    let Y := X (Fin.last q)
    let a := u (Fin.last q)
    let b := v (Fin.last q)
    let c' := cliffordSign (cliffordCocycle u' v')
    let s := cliffordSign (∑ j : Fin q, a * v' j)
    have hYab : Y.1 ^ a.val * Y.1 ^ b.val = Y.1 ^ (a + b).val :=
      involutive_pow_val_mul' (hsq (Fin.last q)) a b
    have hsplit : (Wu * Y.1 ^ a.val) * (Wv * Y.1 ^ b.val) - (c' * s) • (Wuv * Y.1 ^ (a + b).val) =
        Wu * (Y.1 ^ a.val * Wv - s • (Wv * Y.1 ^ a.val)) * Y.1 ^ b.val +
          s • ((Wu * Wv - c' • Wuv) * Y.1 ^ (a + b).val) := by
      rw [← hYab]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
        smul_smul, Matrix.mul_assoc]
      rw [mul_comm c' s]
      abel
    have hWu_unit : Wu ∈ Matrix.unitaryGroup (Fin d) ℂ := cliffordWordProd_mem_unitaryGroup X' u'
    have hYb_unit : Y.1 ^ b.val ∈ Matrix.unitaryGroup (Fin d) ℂ := Submonoid.pow_mem _ Y.2 _
    have hYab_unit : Y.1 ^ (a + b).val ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      Submonoid.pow_mem _ Y.2 _
    have h1 : matrixNorm2 (Wu * (Y.1 ^ a.val * Wv - s • (Wv * Y.1 ^ a.val)) * Y.1 ^ b.val) ≤
        ∑ j : Fin q, if a = 1 ∧ v' j = 1 then
          matrixNorm2 (Y.1 * (X' j).1 + (X' j).1 * Y.1) else 0 := by
      rw [matrixNorm2_mul_unitary _ hYb_unit, matrixNorm2_unitary_mul hWu_unit]
      exact commute_pow_cliffordWordProd_norm2_le Y X' a v'
    have h2 : matrixNorm2 (s • ((Wu * Wv - c' • Wuv) * Y.1 ^ (a + b).val)) ≤
        ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
          if u' i = 1 ∧ v' j = 1 then
            matrixNorm2 ((X' i).1 * (X' j).1 + (X' j).1 * (X' i).1) else 0 := by
      rw [matrixNorm2_smul, norm_cliffordSign, one_mul, matrixNorm2_mul_unitary _ hYab_unit]
      exact ih X' (fun i ↦ hsq i.castSucc) u' v'
    have hrhs : (∑ i : Fin (q + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) ↦ j < i),
          if u i = 1 ∧ v j = 1 then
            matrixNorm2 ((X i).1 * (X j).1 + (X j).1 * (X i).1) else 0) =
        (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
          if u' i = 1 ∧ v' j = 1 then
            matrixNorm2 ((X' i).1 * (X' j).1 + (X' j).1 * (X' i).1) else 0) +
        ∑ j : Fin q, if a = 1 ∧ v' j = 1 then
          matrixNorm2 (Y.1 * (X' j).1 + (X' j).1 * Y.1) else 0 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfilt : Finset.univ.filter (fun j : Fin (q + 1) ↦ j < Fin.castSucc i) =
            (Finset.univ.filter (fun j : Fin q ↦ j < i)).map Fin.castSuccEmb := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply]
          refine ⟨fun hk ↦ ⟨⟨k.val, Nat.lt_trans hk i.isLt⟩, hk, rfl⟩, ?_⟩
          rintro ⟨j, hj, rfl⟩
          exact Fin.castSucc_lt_castSucc_iff.mpr hj
        rw [hfilt, Finset.sum_map]; rfl
      · have hfilt : Finset.univ.filter (fun j : Fin (q + 1) ↦ j < Fin.last q) =
            Finset.univ.map Fin.castSuccEmb := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply, Fin.lt_last_iff_ne_last]
          refine ⟨fun hk ↦ ?_, ?_⟩
          · have hne : k.val ≠ q := fun h ↦ hk (Fin.ext h)
            exact ⟨⟨k.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hne⟩, rfl⟩
          · rintro ⟨j, rfl⟩
            exact Fin.castSucc_ne_last j
        rw [hfilt, Finset.sum_map]; rfl
    change matrixNorm2 ((Wu * Y.1 ^ a.val) * (Wv * Y.1 ^ b.val) -
        (c' * s) • (Wuv * Y.1 ^ (a + b).val)) ≤ _
    rw [hsplit, hrhs, add_comm]
    exact (matrixNorm2_add_le _ _).trans (add_le_add h2 h1)

private theorem card_strictPairs (q : ℕ) :
    ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.2 < p.1)).card =
      Nat.choose q 2 := by
  let Slt := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.2 < p.1)
  let Sgt := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.1 < p.2)
  let Seq := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.1 = p.2)
  have hswap : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun p hp ↦ ⟨(p.2, p.1), ?_, rfl⟩)
    · simpa [Slt, Sgt] using hp
    · cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · simpa [Slt, Sgt] using hp
  have heq : Seq.card = q := by
    have hs : Seq = Finset.univ.map
        ⟨fun i : Fin q ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨i, j⟩
      simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h ↦ ⟨i, congrArg (i, ·) h⟩,
        by rintro ⟨a, ha⟩; exact (Prod.mk.inj ha).1.symm.trans (Prod.mk.inj ha).2⟩
    rw [hs, Finset.card_map, Finset.card_fin]
  have hpart : Slt.card + Sgt.card + Seq.card = q * q := by
    have hsum : ∑ p : Fin q × Fin q,
        ((if p.2 < p.1 then 1 else 0) + (if p.1 < p.2 then 1 else 0) +
          (if p.1 = p.2 then 1 else 0)) = ∑ _p : Fin q × Fin q, 1 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases lt_trichotomy p.1 p.2 with hlt | heq' | hgt
      · have h1 : ¬ p.2 < p.1 := lt_asymm hlt
        have h2 : p.1 ≠ p.2 := ne_of_lt hlt
        simp [hlt, h1, h2]
      · simp [heq']
      · have h1 : ¬ p.1 < p.2 := lt_asymm hgt
        have h2 : p.1 ≠ p.2 := ne_of_gt hgt
        simp [hgt, h1, h2]
    simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hchoose : 2 * Nat.choose q 2 + q = q * q := by
    clear Slt Sgt Seq hswap heq hpart
    induction q with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      calc 2 * (k + k.choose 2) + (k + 1) = (2 * k.choose 2 + k) + (2 * k + 1) := by ring
        _ = k * k + (2 * k + 1) := by rw [ih]
        _ = (k + 1) * (k + 1) := by ring
  change Slt.card = Nat.choose q 2
  omega

/-- **Error from reordering normal words**: for unitary involutions $X_1, \dots, X_q \in U(d)$,
the normal-form map $f = \mathrm{cliffordWordMap}\;X$ satisfies
$\mathbb{E}_{g,h \in H_q} \|f(gh) - f(g)f(h)\|_{2,d}^2 \le
 \frac{\binom{q}{2}}{4} \sum_{j < i} \|X_j X_i + X_i X_j\|_{2,d}^2$. -/
theorem normal_word_error_le {q d : ℕ}
    (X : Fin q → Matrix.unitaryGroup (Fin d) ℂ)
    (hsq : ∀ i : Fin q, (X i).1 * (X i).1 = 1) :
    ((Nat.card (CliffordTwoGroup q) : ℝ)⁻¹) ^ 2 *
        ∑ g : CliffordTwoGroup q, ∑ h : CliffordTwoGroup q,
          matrixNorm2 ((cliffordWordMap X (g * h)).1 -
            (cliffordWordMap X g).1 * (cliffordWordMap X h).1) ^ 2 ≤
      ((Nat.choose q 2 : ℝ) / 4) *
        ∑ j : Fin q, ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ j < i),
          matrixNorm2 ((X j).1 * (X i).1 + (X i).1 * (X j).1) ^ 2 := by
  let e : Fin q → Fin q → ℝ := fun i j ↦ matrixNorm2 ((X i).1 * (X j).1 + (X j).1 * (X i).1)
  have hpointwise : ∀ g h : CliffordTwoGroup q,
      matrixNorm2 ((cliffordWordMap X (g * h)).1 -
        (cliffordWordMap X g).1 * (cliffordWordMap X h).1) ^ 2 ≤
      (Nat.choose q 2 : ℝ) *
        ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
          (if g.vec i = 1 ∧ h.vec j = 1 then e i j ^ 2 else 0) := by
    intro g h
    rw [cliffordWordMap_coe, cliffordWordMap_coe, cliffordWordMap_coe,
      CliffordTwoGroup.mul_central, CliffordTwoGroup.mul_vec]
    have hsigns :
        cliffordSign (g.central + h.central + cliffordCocycle g.vec h.vec) •
            cliffordWordProd (fun i ↦ (X i).1) (g.vec + h.vec) -
          (cliffordSign g.central • cliffordWordProd (fun i ↦ (X i).1) g.vec) *
            (cliffordSign h.central • cliffordWordProd (fun i ↦ (X i).1) h.vec) =
        -(cliffordSign (g.central + h.central) •
          (cliffordWordProd (fun i ↦ (X i).1) g.vec *
            cliffordWordProd (fun i ↦ (X i).1) h.vec -
            cliffordSign (cliffordCocycle g.vec h.vec) •
              cliffordWordProd (fun i ↦ (X i).1) (g.vec + h.vec))) := by
      rw [cliffordSign_add (g.central + h.central), cliffordSign_add g.central h.central]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
      rw [mul_comm (cliffordSign h.central) (cliffordSign g.central)]
      abel
    rw [hsigns, matrixNorm2_neg, matrixNorm2_smul, norm_cliffordSign, one_mul]
    have hreord := cliffordWordProd_reorder_norm2_le X hsq g.vec h.vec
    have hsq_reord := pow_le_pow_left₀ (matrixNorm2_nonneg _) hreord 2
    let pairSet := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.2 < p.1)
    have hsum_pair : (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
          (if g.vec i = 1 ∧ h.vec j = 1 then
            matrixNorm2 ((X i).1 * (X j).1 + (X j).1 * (X i).1) else 0)) =
        ∑ p ∈ pairSet, (if g.vec p.1 = 1 ∧ h.vec p.2 = 1 then e p.1 p.2 else 0) := by
      dsimp only [e, pairSet]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      dsimp only
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _
    have hsum_sq_pair : (∑ p ∈ pairSet,
          (if g.vec p.1 = 1 ∧ h.vec p.2 = 1 then e p.1 p.2 else 0) ^ 2) =
        ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
          (if g.vec i = 1 ∧ h.vec j = 1 then e i j ^ 2 else 0) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j < i <;> by_cases hgh : g.vec i = 1 ∧ h.vec j = 1 <;> simp [hji, hgh]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq pairSet (fun _ ↦ (1 : ℝ))
      (fun p ↦ if g.vec p.1 = 1 ∧ h.vec p.2 = 1 then e p.1 p.2 else 0)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, pairSet,
      card_strictPairs q] at hcs
    rw [hsum_pair] at hsq_reord
    exact hsq_reord.trans (hcs.trans_eq (by rw [hsum_sq_pair]))
  have havg_ind : ∀ i j : Fin q,
      ((Nat.card (CliffordTwoGroup q) : ℝ)⁻¹) ^ 2 *
        ∑ g : CliffordTwoGroup q, ∑ h : CliffordTwoGroup q,
          (if g.vec i = 1 ∧ h.vec j = 1 then e i j ^ 2 else 0) =
      (1 / 4 : ℝ) * e i j ^ 2 := by
    intro i j
    have hcount : ∀ k : Fin q,
        (∑ g : CliffordTwoGroup q, if g.vec k = 1 then (1 : ℝ) else 0) =
          (Nat.card (CliffordTwoGroup q) : ℝ) / 2 := fun k ↦ by
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      let flip : CliffordTwoGroup q ≃ CliffordTwoGroup q :=
        { toFun := fun g ↦ ⟨g.central, Function.update g.vec k (g.vec k + 1)⟩
          invFun := fun g ↦ ⟨g.central, Function.update g.vec k (g.vec k + 1)⟩
          left_inv := fun g ↦ by
            cases g with | mk c v =>
            simp only [CliffordTwoGroup.mk.injEq, true_and]
            ext m
            by_cases hm : m = k
            · subst hm; simp only [Function.update_self]
              rw [add_assoc, h11, add_zero]
            · simp [Function.update_of_ne hm]
          right_inv := fun g ↦ by
            cases g with | mk c v =>
            simp only [CliffordTwoGroup.mk.injEq, true_and]
            ext m
            by_cases hm : m = k
            · subst hm; simp only [Function.update_self]
              rw [add_assoc, h11, add_zero]
            · simp [Function.update_of_ne hm] }
      have hsum_flip : (∑ g : CliffordTwoGroup q, if (flip g).vec k = 1 then (1 : ℝ) else 0) =
          ∑ g : CliffordTwoGroup q, if g.vec k = 1 then (1 : ℝ) else 0 :=
        Fintype.sum_equiv flip _ _ fun _ ↦ rfl
      have hpair_add : (∑ g : CliffordTwoGroup q, if g.vec k = 1 then (1 : ℝ) else 0) +
          (∑ g : CliffordTwoGroup q, if (flip g).vec k = 1 then (1 : ℝ) else 0) =
          (Nat.card (CliffordTwoGroup q) : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ g : CliffordTwoGroup q,
            (if g.vec k = 1 then (1 : ℝ) else 0) +
              (if (flip g).vec k = 1 then (1 : ℝ) else 0) = 1 := fun g ↦ by
          change (if g.vec k = 1 then (1 : ℝ) else 0) +
            (if Function.update g.vec k (g.vec k + 1) k = 1 then (1 : ℝ) else 0) = 1
          rw [Function.update_self]
          have h01 : (0 : ZMod 2) ≠ 1 := by decide
          rcases zmod2_eq_zero_or_one (g.vec k) with hvk | hvk
          · simp [hvk, h01]
          · simp [hvk, h11, h01]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          ← Nat.card_eq_fintype_card]
      linarith
    have hsplit : (∑ g : CliffordTwoGroup q, ∑ h : CliffordTwoGroup q,
          (if g.vec i = 1 ∧ h.vec j = 1 then e i j ^ 2 else 0)) =
        (∑ g : CliffordTwoGroup q, if g.vec i = 1 then (1 : ℝ) else 0) *
          (∑ h : CliffordTwoGroup q, if h.vec j = 1 then (1 : ℝ) else 0) * e i j ^ 2 := by
      have hterm : ∀ g h : CliffordTwoGroup q,
          (if g.vec i = 1 ∧ h.vec j = 1 then e i j ^ 2 else 0) =
            (if g.vec i = 1 then (1 : ℝ) else 0) *
              ((if h.vec j = 1 then (1 : ℝ) else 0) * e i j ^ 2) := fun g h ↦ by
        by_cases hg : g.vec i = 1 <;> by_cases hh : h.vec j = 1 <;> simp [hg, hh]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hsplit, hcount i, hcount j]
    have hne : (Nat.card (CliffordTwoGroup q) : ℝ) ≠ 0 := by
      rw [Nat.card_eq_fintype_card, card_cliffordTwoGroup]
      positivity
    field_simp
    ring
  have hsum_step : ((Nat.card (CliffordTwoGroup q) : ℝ)⁻¹) ^ 2 *
      ∑ g : CliffordTwoGroup q, ∑ h : CliffordTwoGroup q,
        matrixNorm2 ((cliffordWordMap X (g * h)).1 -
          (cliffordWordMap X g).1 * (cliffordWordMap X h).1) ^ 2 ≤
      ((Nat.choose q 2 : ℝ) / 4) *
        ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i), e i j ^ 2 := by
    calc _ ≤ ((Nat.card (CliffordTwoGroup q) : ℝ)⁻¹) ^ 2 *
            ∑ g : CliffordTwoGroup q, ∑ h : CliffordTwoGroup q,
              (Nat.choose q 2 : ℝ) *
                ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
                  (if g.vec i = 1 ∧ h.vec j = 1 then e i j ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun h _ ↦ hpointwise g h)
            (sq_nonneg _)
      _ = (Nat.choose q 2 : ℝ) * ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
            ((Nat.card (CliffordTwoGroup q) : ℝ)⁻¹) ^ 2 *
              ∑ g : CliffordTwoGroup q, ∑ h : CliffordTwoGroup q,
                (if g.vec i = 1 ∧ h.vec j = 1 then e i j ^ 2 else 0) := by
          have hs1 : (∑ g : CliffordTwoGroup q, ∑ h : CliffordTwoGroup q,
                (Nat.choose q 2 : ℝ) *
                  ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
                    (if g.vec i = 1 ∧ h.vec j = 1 then e i j ^ 2 else 0)) =
              (Nat.choose q 2 : ℝ) *
                ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
                  ∑ g : CliffordTwoGroup q, ∑ h : CliffordTwoGroup q,
                    (if g.vec i = 1 ∧ h.vec j = 1 then e i j ^ 2 else 0) := by
            simp_rw [← Finset.mul_sum]
            congr 1
            calc (∑ g : CliffordTwoGroup q, ∑ h : CliffordTwoGroup q,
                  ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
                    (if g.vec i = 1 ∧ h.vec j = 1 then e i j ^ 2 else 0))
                = ∑ g : CliffordTwoGroup q, ∑ i : Fin q, ∑ h : CliffordTwoGroup q,
                    ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i), _ :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ i : Fin q, ∑ g : CliffordTwoGroup q,
                    ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i),
                      ∑ h : CliffordTwoGroup q, _ := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun _ _ ↦
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [hs1, ← mul_assoc, mul_comm (((Nat.card (CliffordTwoGroup q) : ℝ)⁻¹) ^ 2), mul_assoc,
            Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ((Nat.choose q 2 : ℝ) / 4) *
            ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i), e i j ^ 2 := by
          simp_rw [havg_ind, ← Finset.mul_sum]
          ring
  refine hsum_step.trans_eq ?_
  congr 1
  have hl : (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j < i), e i j ^ 2) =
      ∑ i : Fin q, ∑ j : Fin q, (if j < i then e i j ^ 2 else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
  have hr : (∑ j : Fin q, ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ j < i), e j i ^ 2) =
      ∑ j : Fin q, ∑ i : Fin q, (if j < i then e i j ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [e, add_comm]
  rw [hl, hr, Finset.sum_comm]

/-- **Average Clifford dimension lower bound**: for $q \ge 2$, $d \ge 1$, and unitary involutions
$X_1, \dots, X_q \in U(d)$,
$\frac{1}{\binom{q}{2}} \sum_{i < j} \|X_i X_j + X_j X_i\|_{2,d}^2 \ge
 \frac{8}{\binom{q}{2}^2} (1 - \sqrt{d / D_q})$ with $D_q = 2^{\lfloor q/2 \rfloor}$. -/
theorem average_clifford_dimension_ge {q d : ℕ} (hq : 2 ≤ q) (hd : 0 < d)
    (X : Fin q → Matrix.unitaryGroup (Fin d) ℂ)
    (hsq : ∀ i : Fin q, (X i).1 * (X i).1 = 1) :
    ((Nat.choose q 2 : ℝ)⁻¹) *
        (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i < j),
          matrixNorm2 ((X i).1 * (X j).1 + (X j).1 * (X i).1) ^ 2) ≥
      (8 / (Nat.choose q 2 : ℝ) ^ 2) * (1 - √((d : ℝ) / ((2 ^ (q / 2) : ℕ) : ℝ))) := by
  have hDq_pos : 0 < 2 ^ (q / 2) := pow_pos (by norm_num) _
  have hz_sq : cliffordCentral q * cliffordCentral q = 1 := by
    rw [← sq]
    exact cliffordCentral_sq q
  have hlower := central_character_obstruction (G := CliffordTwoGroup q) hd hDq_pos
    (cliffordCentral q) (cliffordCentral_mem_center q) hz_sq
    (cliffordWordMap X) (cliffordWordMap_central_mul X) (fun π hz ↦ by
      have _ : (irrepRepresentation π).IsIrreducible := isIrreducible_irrepRepresentation π
      have hdim := finrank_eq_two_pow_div_two_of_isIrreducible_cliffordTwoGroup q
        (irrepRepresentation π) hz
      rw [Module.finrank_fin_fun] at hdim
      exact hdim.ge)
  have hupper := normal_word_error_le X hsq
  have hcomb : 2 * (1 - √((d : ℝ) / ((2 ^ (q / 2) : ℕ) : ℝ))) ≤
      ((Nat.choose q 2 : ℝ) / 4) *
        ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i < j),
          matrixNorm2 ((X i).1 * (X j).1 + (X j).1 * (X i).1) ^ 2 :=
    hlower.le.trans hupper
  have hN_pos : (0 : ℝ) < (Nat.choose q 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hq)
  have hmul := mul_le_mul_of_nonneg_left hcomb
    (by positivity : (0 : ℝ) ≤ 4 / (Nat.choose q 2 : ℝ) ^ 2)
  have hlhs : (4 / (Nat.choose q 2 : ℝ) ^ 2) *
      (2 * (1 - √((d : ℝ) / ((2 ^ (q / 2) : ℕ) : ℝ)))) =
      (8 / (Nat.choose q 2 : ℝ) ^ 2) * (1 - √((d : ℝ) / ((2 ^ (q / 2) : ℕ) : ℝ))) := by ring
  have hrhs : (4 / (Nat.choose q 2 : ℝ) ^ 2) *
      (((Nat.choose q 2 : ℝ) / 4) *
        ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i < j),
          matrixNorm2 ((X i).1 * (X j).1 + (X j).1 * (X i).1) ^ 2) =
      ((Nat.choose q 2 : ℝ)⁻¹) *
        ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i < j),
          matrixNorm2 ((X i).1 * (X j).1 + (X j).1 * (X i).1) ^ 2 := by
    have hne : (Nat.choose q 2 : ℝ) ≠ 0 := hN_pos.ne'
    field_simp
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **Dimension bound for almost anticommuting matrices**: if $q \ge 2$, $X_1, \dots, X_q \in U(d)$
are unitary involutions, and $2^{\lfloor q/2 \rfloor} \ge 4 d$, then
$\frac{1}{\binom{q}{2}} \sum_{i < j} \|X_i X_j + X_j X_i\|_{2,d}^2 \ge \frac{4}{\binom{q}{2}^2}$. -/
theorem average_clifford_obstruction {q d : ℕ} (hq : 2 ≤ q) (hd : 0 < d)
    (X : Fin q → Matrix.unitaryGroup (Fin d) ℂ)
    (hsq : ∀ i : Fin q, (X i).1 * (X i).1 = 1)
    (hdim : 4 * d ≤ 2 ^ (q / 2)) :
    ((Nat.choose q 2 : ℝ)⁻¹) *
        (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i < j),
          matrixNorm2 ((X i).1 * (X j).1 + (X j).1 * (X i).1) ^ 2) ≥
      4 / (Nat.choose q 2 : ℝ) ^ 2 := by
  have hmain := average_clifford_dimension_ge hq hd X hsq
  have hDq_pos : (0 : ℝ) < ((2 ^ (q / 2) : ℕ) : ℝ) := by positivity
  have hdiv : (d : ℝ) / ((2 ^ (q / 2) : ℕ) : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hDq_pos (by norm_num : (0 : ℝ) < 4)]
    have hcast : 4 * (d : ℝ) ≤ ((2 ^ (q / 2) : ℕ) : ℝ) := by exact_mod_cast hdim
    linarith
  have hsqrt : √((d : ℝ) / ((2 ^ (q / 2) : ℕ) : ℝ)) ≤ 1 / 2 := by
    calc √((d : ℝ) / ((2 ^ (q / 2) : ℕ) : ℝ)) ≤ √((1 / 2 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num at *; linarith)
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hfac : (4 / (Nat.choose q 2 : ℝ) ^ 2) ≤
      (8 / (Nat.choose q 2 : ℝ) ^ 2) * (1 - √((d : ℝ) / ((2 ^ (q / 2) : ℕ) : ℝ))) := by
    have hnonneg : (0 : ℝ) ≤ 8 / (Nat.choose q 2 : ℝ) ^ 2 := by positivity
    calc 4 / (Nat.choose q 2 : ℝ) ^ 2
        = (8 / (Nat.choose q 2 : ℝ) ^ 2) * (1 / 2) := by ring
      _ ≤ (8 / (Nat.choose q 2 : ℝ) ^ 2) * (1 - √((d : ℝ) / ((2 ^ (q / 2) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hnonneg
  exact hfac.trans hmain

/-- **Orthogonal-dilation obstruction**: for $q \ge 2$, $n \ge 1$, and $Q_1, \dots, Q_q \in O(n)$
with $8 n \le 2^{\lfloor q/2 \rfloor}$,
$\frac{1}{\binom{q}{2}} \sum_{i < j} \|Q_i Q_j^T + Q_j Q_i^T\|_{2,n}^2 \ge
 \frac{4}{\binom{q}{2}^2}$. -/
theorem average_orthogonal_dilation_obstruction {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (Q : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ i : Fin q, Q i ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hdim : 8 * n ≤ 2 ^ (q / 2)) :
    ((Nat.choose q 2 : ℝ)⁻¹) *
        (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i < j),
          matrixNorm2 (Q i * (Q j)ᵀ + Q j * (Q i)ᵀ) ^ 2) ≥
      4 / (Nat.choose q 2 : ℝ) ^ 2 := by
  let X : Fin q → Matrix.unitaryGroup (Fin (2 * n)) ℂ :=
    fun i ↦ ⟨hermitianDilationComplex (Q i), hermitianDilationComplex_mem_unitaryGroup (hQ i)⟩
  have h2n : 0 < 2 * n := by omega
  have h4_2n : 4 * (2 * n) ≤ 2 ^ (q / 2) := by omega
  have hobs := average_clifford_obstruction hq h2n X
    (fun i ↦ hermitianDilationComplex_mul_self (hQ i)) h4_2n
  have heq : (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i < j),
        matrixNorm2 ((X i).1 * (X j).1 + (X j).1 * (X i).1) ^ 2) =
      ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i < j),
        matrixNorm2 (Q i * (Q j)ᵀ + Q j * (Q i)ᵀ) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      matrixNorm2_hermitianDilationComplex_anticommutator_sq (hQ i) (hQ j)
  rwa [heq] at hobs

end CliffordWordBounds

end Papers.arxiv_2608_08246
