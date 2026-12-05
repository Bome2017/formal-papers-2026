module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Deza, David Mart\u00ednez-Rubio, Javier
   Pe\u00f1a, Elias Wirth, "Facial distance and diameter", arXiv:2609.32440,
   https://arxiv.org/abs/2609.32440. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32440.Defs
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Matrix.Normed

/-!
# Facial Distance of the Birkhoff Polytope

Formalization of Section 3 (, Proposition 3.1 ) of
Deza, Mart\'inez-Rubio, Pe\~na, and Wirth, *Facial distance and diameter* (`arXiv:2609.32440`):

- `Papers.arxiv_2609_32440.facialDistance_doublyStochastic`: for $n \ge 3$, the Birkhoff
  polytope $B_n = \{X \in \mathbb{R}^{n \times n} : X \ge 0,\, X\mathbf{1} = \mathbf{1},\,
  X^T\mathbf{1} = \mathbf{1}\}$ equipped with the Frobenius norm has exact facial distance
  $$\Phi(B_n) = \frac{1}{\sqrt{\lfloor n^2 / 4 \rfloor}}.$$

All proofs follow the paper's centering projection and cyclic zero-pattern constructions under
standard Lean axioms.
-/

public section

open Set Finset Metric Matrix
open scoped Pointwise

namespace Papers.arxiv_2609_32440

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

/-! ### Frobenius norm identities and exposed faces of $B_n$ -/

private lemma frobenius_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
  norm_num [Real.norm_eq_abs, sq_abs]

private lemma frobenius_inner_sq_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, A i j * B i j) ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq, frobenius_norm_sq, ← Finset.sum_product', ← Finset.sum_product',
    ← Finset.sum_product']
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin n × Fin n ↦ A p.1 p.2) (fun p : Fin n × Fin n ↦ B p.1 p.2)

private lemma permMatrix_apply_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma isFace_of_linear_max {n : ℕ} (f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)
    {F : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F = {X ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) |
      ∀ Y ∈ doublyStochastic ℝ (Fin n), f Y ≤ f X}) :
    Convex.IsFace (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) F := by
  rw [Convex.isFace_iff]; intro _; refine ⟨f.toContinuousLinearMap, ?_⟩
  ext X; simp only [hF, mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap']; tauto

private lemma isFace_singleton_one {n : ℕ} :
    Convex.IsFace (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
      ({(1 : Matrix (Fin n) (Fin n) ℝ)} : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let tr : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ ∑ i : Fin n, X i i
      map_add' := fun X Y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by simp [Finset.mul_sum] }
  refine isFace_of_linear_max tr ?_
  ext X; simp only [mem_singleton_iff, mem_ofPred_eq, tr, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨?_, ?_⟩
  · rintro rfl; refine ⟨(doublyStochastic ℝ (Fin n)).one_mem, fun Y hY ↦ ?_⟩
    calc ∑ i : Fin n, Y i i
        ≤ ∑ i : Fin n, ∑ j : Fin n, Y i j :=
          Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ Y i j)
            (fun j _ ↦ nonneg_of_mem_doublyStochastic hY) (Finset.mem_univ i)
      _ = ∑ i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ sum_row_of_mem_doublyStochastic hY i
      _ = ∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i i := by simp
  · rintro ⟨hX, hmax⟩
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), X i i ≤ (1 : Matrix (Fin n) (Fin n) ℝ) i i :=
      fun i _ ↦ by simpa using le_one_of_mem_doublyStochastic hX (i := i) (j := i)
    have hge : ∑ i ∈ (Finset.univ : Finset (Fin n)), (1 : Matrix (Fin n) (Fin n) ℝ) i i ≤
        ∑ i ∈ (Finset.univ : Finset (Fin n)), X i i := hmax 1 (doublyStochastic ℝ (Fin n)).one_mem
    have hdiag : ∀ i : Fin n, X i i = 1 := by
      have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) hge)
      intro i; simpa using heq i (Finset.mem_univ i)
    ext i j; by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp only [Matrix.one_apply_ne hij]
      have hsum : ∑ k : Fin n, X i k = 1 := sum_row_of_mem_doublyStochastic hX i
      have hle0 : X i i + X i j ≤ ∑ k : Fin n, X i k := Finset.add_le_sum
        (fun k _ ↦ nonneg_of_mem_doublyStochastic hX) (Finset.mem_univ i) (Finset.mem_univ j) hij
      have hnn : 0 ≤ X i j := nonneg_of_mem_doublyStochastic hX
      linarith [hdiag i]

private lemma singleton_one_ne_doublyStochastic {n : ℕ} (hn : 3 ≤ n) :
    ({(1 : Matrix (Fin n) (Fin n) ℝ)} : Set (Matrix (Fin n) (Fin n) ℝ)) ≠
      (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  intro hEq
  have hmem : σ.permMatrix ℝ ∈ ({(1 : Matrix (Fin n) (Fin n) ℝ)} : Set _) := by
    rw [hEq]; exact permMatrix_mem_doublyStochastic
  rw [mem_singleton_iff] at hmem
  have hval := congrFun (congrFun hmem i₀) i₁
  rw [permMatrix_apply_eq, Matrix.one_apply_ne h01] at hval
  simp [σ, Equiv.swap_apply_left] at hval

/-! ### Lower bound via zero-support characterization and centering projection -/

private lemma face_eq_zeroSet_inter {n : ℕ} {F : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hF : Convex.IsFace (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) F)
    (hFne : F.Nonempty) (Z : Finset (Fin n × Fin n))
    (hZ : ∀ p : Fin n × Fin n, p ∈ Z ↔ ∀ X ∈ F, X p.1 p.2 = 0) :
    F = {X ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) |
      ∀ p ∈ Z, X p.1 p.2 = 0} := by
  classical
  refine Subset.antisymm (fun X hX ↦ ⟨hF.subset hX, fun p hp ↦ (hZ p).mp hp X hX⟩) ?_
  rintro X ⟨hxB, hxZ⟩; obtain ⟨xinit, hxinit⟩ := hFne
  let S : Finset (Fin n × Fin n) := Finset.univ \ Z
  have hex : ∀ p : Fin n × Fin n, p ∈ S → ∃ W ∈ F, 0 < W p.1 p.2 := by
    intro p hp
    have hnot : ¬ ∀ W ∈ F, W p.1 p.2 = 0 := fun hall ↦
      (Finset.mem_sdiff.mp hp).2 ((hZ p).mpr hall)
    push Not at hnot; obtain ⟨W, hWF, hWne⟩ := hnot
    exact ⟨W, hWF, lt_of_le_of_ne (nonneg_of_mem_doublyStochastic (hF.subset hWF)) (Ne.symm hWne)⟩
  choose W hWF hWpos using hex
  let k : ℕ := S.card + 1; have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  let X₀ : Matrix (Fin n) (Fin n) ℝ := ((k : ℝ)⁻¹) • (xinit + ∑ p ∈ S.attach, W p.1 p.2)
  have hX₀F : X₀ ∈ F := by
    have hFconv : Convex ℝ F := hF.convex convex_doublyStochastic
    let idx : Finset (Option S) := insert none (S.attach.image some)
    have hcard : idx.card = k := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj h), Finset.card_attach]
    have hsum_eq : ∑ u ∈ idx, ((k : ℝ)⁻¹) • Option.elim u xinit (fun p ↦ W p.1 p.2) = X₀ := by
      rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
        ← Finset.smul_sum, ← smul_add]; rfl
    rw [← hsum_eq]; refine hFconv.sum_mem (fun _ _ ↦ by positivity) ?_ ?_
    · simp only [Finset.sum_const, hcard, nsmul_eq_mul]; exact mul_inv_cancel₀ hkpos.ne'
    · intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hxinit
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu'; exact hWF p.1 p.2
  have hX₀pos : ∀ p ∈ S, 0 < X₀ p.1 p.2 := by
    intro p hp; change 0 < ((k : ℝ)⁻¹) * (xinit p.1 p.2 + (∑ q ∈ S.attach, W q.1 q.2) p.1 p.2)
    refine mul_pos (inv_pos.mpr hkpos) ?_; rw [Matrix.sum_apply]
    have h1 : 0 ≤ xinit p.1 p.2 := nonneg_of_mem_doublyStochastic (hF.subset hxinit)
    have h2 : 0 < ∑ q ∈ S.attach, W q.1 q.2 p.1 p.2 :=
      Finset.sum_pos' (fun q _ ↦ nonneg_of_mem_doublyStochastic (hF.subset (hWF q.1 q.2)))
        ⟨⟨p, hp⟩, Finset.mem_attach S ⟨p, hp⟩, hWpos p hp⟩
    linarith
  let m₀ : ℝ := if hSne : S.Nonempty then S.inf' hSne (fun p ↦ X₀ p.1 p.2) else 1
  have hm₀pos : 0 < m₀ := by
    dsimp [m₀]; split_ifs with hSne
    · exact (Finset.lt_inf'_iff hSne).mpr fun p hp ↦ hX₀pos p hp
    · exact zero_lt_one
  let t : ℝ := min (1 / 2) (m₀ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hm₀pos)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  let Y : Matrix (Fin n) (Fin n) ℝ := (1 - t)⁻¹ • (X₀ - t • X)
  have hyB : Y ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · change 0 ≤ (1 - t)⁻¹ * (X₀ i j - t * X i j)
      refine mul_nonneg (inv_nonneg.mpr h1mt_pos.le) (sub_nonneg.mpr ?_)
      by_cases hpZ : (i, j) ∈ Z
      · rw [hxZ (i, j) hpZ, (hZ (i, j)).mp hpZ X₀ hX₀F, mul_zero]
      · have hpS : (i, j) ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpZ⟩
        have hSne : S.Nonempty := ⟨(i, j), hpS⟩
        have hm₀_eq : m₀ = S.inf' hSne (fun p ↦ X₀ p.1 p.2) := by dsimp [m₀]; split_ifs; rfl
        have hle_m₀ : m₀ ≤ X₀ i j := hm₀_eq ▸ Finset.inf'_le _ hpS
        have ht_le : t ≤ X₀ i j := le_trans (min_le_right _ _) (by linarith)
        nlinarith [le_one_of_mem_doublyStochastic hxB (i := i) (j := j)]
    · dsimp [Y]; simp only [← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_row_of_mem_doublyStochastic (hF.subset hX₀F), sum_row_of_mem_doublyStochastic hxB]
      rw [mul_one, inv_mul_cancel₀ h1mt_pos.ne']
    · dsimp [Y]; simp only [← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_col_of_mem_doublyStochastic (hF.subset hX₀F), sum_col_of_mem_doublyStochastic hxB]
      rw [mul_one, inv_mul_cancel₀ h1mt_pos.ne']
  have hcomb : (1 - t) • Y + t • X ∈ F := by
    have heq : (1 - t) • Y + t • X = X₀ := by
      dsimp [Y]; rw [smul_smul, mul_inv_cancel₀ h1mt_pos.ne', one_smul, sub_add_cancel]
    rwa [heq]
  exact hF.mem_right_of_open_combo hyB hxB ⟨ht_pos, ht_lt1⟩ hcomb

private noncomputable def centeringMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j ↦ (if i = j then 1 else 0) - 1 / (n : ℝ))

private lemma centeringMat_apply {n : ℕ} (i j : Fin n) :
    centeringMat n i j = (if i = j then 1 else 0) - 1 / (n : ℝ) := rfl

private noncomputable def indicatorMat {n : ℕ} (Z : Finset (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j ↦ if (i, j) ∈ Z then 1 else 0)

private lemma indicatorMat_apply {n : ℕ} (Z : Finset (Fin n × Fin n)) (i j : Fin n) :
    indicatorMat Z i j = if (i, j) ∈ Z then 1 else 0 := rfl

private lemma centering_mul_eq_self {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, D i j = 0) (hcol : ∀ j : Fin n, ∑ i : Fin n, D i j = 0) :
    centeringMat n * D = D ∧ D * centeringMat n = D := by
  refine ⟨?_, ?_⟩
  · ext i j; simp only [Matrix.mul_apply, centeringMat_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      hcol j, mul_zero, sub_zero]
  · ext i j; simp only [Matrix.mul_apply, centeringMat_apply, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hrow i,
      mul_zero]; ring

private lemma centering_trace_self {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (centeringMat n * A * centeringMat n) i j * D i j =
      ∑ k : Fin n, ∑ l : Fin n, A k l * (centeringMat n * D * centeringMat n) k l := by
  have hRsymm : ∀ a b : Fin n, centeringMat n a b = centeringMat n b a := fun a b ↦ by
    simp [centeringMat_apply, eq_comm]
  have h1 : ∀ i j : Fin n, (centeringMat n * A * centeringMat n) i j * D i j =
      ∑ l : Fin n, ∑ k : Fin n, centeringMat n i k * A k l * centeringMat n l j * D i j :=
    fun i j ↦ by simp only [Matrix.mul_apply, Finset.sum_mul]
  have h2 : ∀ k l : Fin n, A k l * (centeringMat n * D * centeringMat n) k l =
      ∑ j : Fin n, ∑ i : Fin n, centeringMat n i k * A k l * centeringMat n l j * D i j := by
    intro k l; simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hRsymm i k, hRsymm l j]; ring
  simp only [h1, h2]; rw [Finset.sum_comm]
  have hswap1 : ∀ j : Fin n,
      (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
        centeringMat n i k * A k l * centeringMat n l j * D i j) =
      ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n,
        centeringMat n i k * A k l * centeringMat n l j * D i j := by
    intro j; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
  simp_rw [hswap1]; rw [Finset.sum_comm]
  have hswap2 : ∀ l : Fin n,
      (∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
        centeringMat n i k * A k l * centeringMat n l j * D i j) =
      ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        centeringMat n i k * A k l * centeringMat n l j * D i j := fun _ ↦ Finset.sum_comm
  simp_rw [hswap2]; rw [Finset.sum_comm]

private lemma frobenius_centering_left_le {n : ℕ} (hn : 3 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖centeringMat n * M‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [frobenius_norm_sq, frobenius_norm_sq, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let c : ℝ := (1 / (n : ℝ)) * ∑ k : Fin n, M k j
  have hentry : ∀ i : Fin n, (centeringMat n * M) i j = M i j - c := fun i ↦ by
    simp [Matrix.mul_apply, centeringMat_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
      one_mul, zero_mul, c, ← Finset.mul_sum]
  have hsum_c : (∑ i : Fin n, M i j) = (n : ℝ) * c := by dsimp [c]; field_simp
  have hcol : ∑ i : Fin n, (centeringMat n * M) i j ^ 2 =
      (∑ i : Fin n, M i j ^ 2) - (n : ℝ) * c ^ 2 := by
    simp_rw [hentry, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum_c]
    ring
  rw [hcol]; have hnonneg : 0 ≤ (n : ℝ) * c ^ 2 := by positivity
  linarith

private lemma frobenius_indicator_right_le {n : ℕ} (hn : 3 ≤ n) (Z : Finset (Fin n × Fin n)) :
    ‖indicatorMat Z * centeringMat n‖ ^ 2 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [frobenius_norm_sq]
  have hrow_eq : ∀ i : Fin n,
      ∑ j : Fin n, (indicatorMat Z * centeringMat n) i j ^ 2 ≤
        ((n ^ 2 / 4 : ℕ) : ℝ) / (n : ℝ) := by
    intro i; let k : ℕ := (Finset.univ.filter (fun j : Fin n ↦ (i, j) ∈ Z)).card
    have hk_le : k ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j ↦ (i, j) ∈ Z)
    have hsumA : ∑ j : Fin n, indicatorMat Z i j = (k : ℝ) := by
      simp [indicatorMat_apply, k, Finset.sum_boole]
    have hsumA2 : ∑ j : Fin n, indicatorMat Z i j ^ 2 = (k : ℝ) := by
      have hsq : ∀ j : Fin n, indicatorMat Z i j ^ 2 = indicatorMat Z i j := fun j ↦ by
        change (if (i, j) ∈ Z then (1 : ℝ) else 0) ^ 2 = if (i, j) ∈ Z then 1 else 0
        split_ifs <;> norm_num
      simp_rw [hsq, hsumA]
    let r : ℝ := (k : ℝ) / (n : ℝ)
    have hentry : ∀ j : Fin n, (indicatorMat Z * centeringMat n) i j = indicatorMat Z i j - r := by
      intro j; simp only [Matrix.mul_apply, centeringMat_apply, mul_sub, Finset.sum_sub_distrib,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hsumA]
      dsimp [r]; ring
    have hsum_row : ∑ j : Fin n, (indicatorMat Z * centeringMat n) i j ^ 2 =
        ((k * (n - k) : ℕ) : ℝ) / (n : ℝ) := by
      simp_rw [hentry, sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul, hsumA, hsumA2]
      rw [Nat.cast_mul, Nat.cast_sub hk_le]; dsimp [r]; field_simp; ring
    rw [hsum_row]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast show k * (n - k) ≤ n ^ 2 / 4 by
      have h4 : 4 * (k * (n - k)) ≤ n ^ 2 := by
        zify [hk_le]; nlinarith [sq_nonneg ((n : ℤ) - 2 * (k : ℤ))]
      omega
  calc ∑ i : Fin n, ∑ j : Fin n, (indicatorMat Z * centeringMat n) i j ^ 2
      ≤ ∑ _ : Fin n, ((n ^ 2 / 4 : ℕ) : ℝ) / (n : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow_eq i
    _ = ((n ^ 2 / 4 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn0]

private lemma indicator_inner_convexHull_ge_one {n : ℕ}
    {F : Set (Matrix (Fin n) (Fin n) ℝ)} (Z : Finset (Fin n × Fin n))
    (hF_eq : F = {X ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) |
      ∀ p ∈ Z, X p.1 p.2 = 0})
    {Y : Matrix (Fin n) (Fin n) ℝ}
    (hyC : Y ∈ convexHull ℝ
      ((doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)).extremePoints ℝ \ F)) :
    1 ≤ ∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * Y i j := by
  rw [mem_convexHull_iff_exists_fintype] at hyC
  obtain ⟨ι, _, w, V, hw_nn, hw_sum, hV_mem, rfl⟩ := hyC
  have hterm : ∀ k : ι, w k ≤ w k * ∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * V k i j := by
    intro k; obtain ⟨hVext, hVnotF⟩ := hV_mem k
    rw [extremePoints_doublyStochastic] at hVext; obtain ⟨σ, hσV⟩ := hVext
    have hexZ : ∃ p ∈ Z, V k p.1 p.2 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hVnotF (hF_eq ▸ ⟨hσV ▸ permMatrix_mem_doublyStochastic, hall⟩)
    obtain ⟨p, hpZ, hpne⟩ := hexZ
    have hp1 : V k p.1 p.2 = 1 := by
      rw [← hσV, permMatrix_apply_eq] at hpne ⊢; split_ifs at hpne ⊢ <;> simp_all
    have hge1 : 1 ≤ ∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * V k i j := by
      have hle_col : indicatorMat Z p.1 p.2 * V k p.1 p.2 ≤
          ∑ j : Fin n, indicatorMat Z p.1 j * V k p.1 j :=
        Finset.single_le_sum (f := fun j : Fin n ↦ indicatorMat Z p.1 j * V k p.1 j)
          (fun j _ ↦ mul_nonneg (α := ℝ) (by rw [indicatorMat_apply]; split_ifs <;> norm_num)
            (nonneg_of_mem_doublyStochastic (hσV ▸ permMatrix_mem_doublyStochastic)))
          (Finset.mem_univ p.2)
      have hle_row : (∑ j : Fin n, indicatorMat Z p.1 j * V k p.1 j) ≤
          ∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * V k i j :=
        Finset.single_le_sum (f := fun i : Fin n ↦ ∑ j : Fin n, indicatorMat Z i j * V k i j)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (α := ℝ)
            (by rw [indicatorMat_apply]; split_ifs <;> norm_num)
            (nonneg_of_mem_doublyStochastic (hσV ▸ permMatrix_mem_doublyStochastic)))
          (Finset.mem_univ p.1)
      have hAp : indicatorMat Z p.1 p.2 = 1 := by simp [indicatorMat_apply, hpZ]
      have hprod1 : indicatorMat Z p.1 p.2 * V k p.1 p.2 = 1 := by rw [hAp, hp1, mul_one]
      linarith
    nlinarith [hw_nn k]
  have hlin : ∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * (∑ k : ι, w k • V k) i j =
      ∑ k : ι, w k * ∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * V k i j := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin n,
        (∑ i : Fin n, ∑ k : ι, indicatorMat Z i j * (w k * V k i j)) =
        ∑ k : ι, ∑ i : Fin n, indicatorMat Z i j * (w k * V k i j) := fun _ ↦ Finset.sum_comm
    simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, ← hw_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm k

private lemma face_setDist_ge {n : ℕ} (hn : 3 ≤ n) {F : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hF : Convex.IsFace (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) F)
    (hFne : F.Nonempty)
    (hFP : F ≠ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) :
    1 / Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ) ≤
      setDist F (convexHull ℝ
        ((doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)).extremePoints ℝ \ F)) := by
  classical
  have hDpos : (0 : ℝ) < ((n ^ 2 / 4 : ℕ) : ℝ) := by
    refine Nat.cast_pos.mpr ?_; have h9 : 9 ≤ n ^ 2 := by nlinarith
    omega
  have hsqrt_pos : 0 < Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ) := Real.sqrt_pos.mpr hDpos
  let Z : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n ↦ ∀ X ∈ F, X p.1 p.2 = 0)
  have hF_eq : F = {X ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) |
      ∀ p ∈ Z, X p.1 p.2 = 0} := face_eq_zeroSet_inter hF hFne Z fun p ↦ by simp [Z]
  have hVdiff_ne :
      ((doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)).extremePoints ℝ \
        F).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hsub : (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆ F := by
      rw [doublyStochastic_eq_convexHull_permMatrix, ← extremePoints_doublyStochastic]
      exact convexHull_min hemp (hF.convex convex_doublyStochastic)
    exact hFP (Subset.antisymm hF.subset hsub)
  refine le_setDist hFne hVdiff_ne.convexHull fun X hxF Y hyC ↦ ?_
  have hAY : 1 ≤ ∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * Y i j :=
    indicator_inner_convexHull_ge_one Z hF_eq hyC
  have hAX : ∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * X i j = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hpZ : (i, j) ∈ Z
    · rw [(Finset.mem_filter.mp hpZ).2 X hxF, mul_zero]
    · simp [indicatorMat_apply, hpZ]
  have hyB : Y ∈ doublyStochastic ℝ (Fin n) :=
    convexHull_min (fun _ h ↦ extremePoints_subset (And.left h)) convex_doublyStochastic hyC
  rw [dist_comm, dist_eq_norm]; generalize hD_def : Y - X = D
  have hAD : 1 ≤ ∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * D i j := by
    have heq : ∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * D i j =
        (∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * Y i j) -
        (∑ i : Fin n, ∑ j : Fin n, indicatorMat Z i j * X i j) := by
      simp only [← hD_def, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hRDR : centeringMat n * D * centeringMat n = D := by
    obtain ⟨hRD, hDR⟩ := centering_mul_eq_self (D := D)
      (fun i ↦ by rw [← hD_def]; simp only [Matrix.sub_apply, Finset.sum_sub_distrib,
        sum_row_of_mem_doublyStochastic hyB i, sum_row_of_mem_doublyStochastic (hF.subset hxF) i,
        sub_self])
      (fun j ↦ by rw [← hD_def]; simp only [Matrix.sub_apply, Finset.sum_sub_distrib,
        sum_col_of_mem_doublyStochastic hyB j, sum_col_of_mem_doublyStochastic (hF.subset hxF) j,
        sub_self])
    rw [hRD, hDR]
  have hRAR_D : 1 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (centeringMat n * indicatorMat Z * centeringMat n) i j * D i j := by
    rw [centering_trace_self, hRDR]; exact hAD
  have hRAR_sq : ‖centeringMat n * indicatorMat Z * centeringMat n‖ ^ 2 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) :=
    calc ‖centeringMat n * indicatorMat Z * centeringMat n‖ ^ 2
        = ‖centeringMat n * (indicatorMat Z * centeringMat n)‖ ^ 2 := by rw [Matrix.mul_assoc]
      _ ≤ ‖indicatorMat Z * centeringMat n‖ ^ 2 :=
          frobenius_centering_left_le hn (indicatorMat Z * centeringMat n)
      _ ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := frobenius_indicator_right_le hn Z
  have hCS : 1 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) * ‖D‖ ^ 2 := by
    have h1 : (1 : ℝ) ≤ (∑ i : Fin n, ∑ j : Fin n,
        (centeringMat n * indicatorMat Z * centeringMat n) i j * D i j) ^ 2 := by nlinarith
    have h2 := frobenius_inner_sq_le (centeringMat n * indicatorMat Z * centeringMat n) D
    have h3 : ‖centeringMat n * indicatorMat Z * centeringMat n‖ ^ 2 * ‖D‖ ^ 2 ≤
        ((n ^ 2 / 4 : ℕ) : ℝ) * ‖D‖ ^ 2 := mul_le_mul_of_nonneg_right hRAR_sq (sq_nonneg _)
    linarith
  rw [div_le_iff₀ hsqrt_pos]
  have hsq : (1 : ℝ) ^ 2 ≤ (‖D‖ * Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hDpos.le, mul_comm]; simpa using hCS
  have hprod_nn : 0 ≤ ‖D‖ * Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ) :=
    mul_nonneg (norm_nonneg D) (Real.sqrt_nonneg ((n ^ 2 / 4 : ℕ) : ℝ))
  nlinarith

private lemma lower_bound_doublyStochastic {n : ℕ} (hn : 3 ≤ n) :
    1 / Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ) ≤
      facialDistance (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let B : Set (Matrix (Fin n) (Fin n) ℝ) := doublyStochastic ℝ (Fin n)
  rw [facialDistance_def]
  refine le_csInf ⟨setDist ({1} : Set (Matrix (Fin n) (Fin n) ℝ))
      (convexHull ℝ (B.extremePoints ℝ \ {1})),
    {1}, isFace_singleton_one, singleton_nonempty 1, singleton_one_ne_doublyStochastic hn, rfl⟩ ?_
  rintro _ ⟨F, hF, hFne, hFP, rfl⟩; exact face_setDist_ge hn hF hFne hFP

/-! ### Upper bound via cyclic zero pattern and transpositions / 3-cycles -/

private lemma nat_half_mul_sub_eq_sq_div_four (n : ℕ) : (n / 2) * (n - n / 2) = n ^ 2 / 4 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : 2 * k / 2 = k := by omega
    have h2 : 2 * k - k = k := by omega
    rw [h1, h2, show (2 * k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_div_cancel_left _ (by omega), sq]
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : 2 * k + 1 - k = k + 1 := by omega
    rw [h1, h2, show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]; omega

private lemma add_mod_eq_ite {n a s : ℕ} (ha : a < n) (hs : s < n) :
    (a + s) % n = if a + s < n then a + s else a + s - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private def finAddNat {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (s : ℕ) : Fin n :=
  ⟨(i.1 + s) % n, Nat.mod_lt _ (by omega)⟩

private lemma finAddNat_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (s : ℕ) :
    (finAddNat hn i s).1 = (i.1 + s) % n := rfl

private lemma finAddNat_add {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (s t : ℕ) :
    finAddNat hn (finAddNat hn i s) t = finAddNat hn i (s + t) := by
  ext; simp only [finAddNat_val]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma finAddNat_eq_iff {n : ℕ} (hn : 3 ≤ n) (i : Fin n) {s t : ℕ}
    (hs : s < n) (ht : t < n) : finAddNat hn i s = finAddNat hn i t ↔ s = t := by
  have hi := i.2; refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hv := congrArg Fin.val h
  simp only [finAddNat_val, add_mod_eq_ite hi hs, add_mod_eq_ite hi ht] at hv
  split_ifs at hv <;> omega

private lemma finAddNat_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) {s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s < n) : finAddNat hn i s ≠ i := by
  have hi := i.2; intro h; have hv := congrArg Fin.val h
  simp only [finAddNat_val, add_mod_eq_ite hi hsn] at hv; split_ifs at hv <;> omega

private lemma finAddNat_eq_iff_sub {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) {s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s < n) : finAddNat hn i s = j ↔ i = finAddNat hn j (n - s) := by
  have hi := i.2; have hj := j.2; have hns : n - s < n := by omega
  constructor
  · intro h; have hv := congrArg Fin.val h; simp only [finAddNat_val, add_mod_eq_ite hi hsn] at hv
    ext; simp only [finAddNat_val, add_mod_eq_ite hj hns]; split_ifs at hv ⊢ <;> omega
  · intro h; have hv := congrArg Fin.val h; simp only [finAddNat_val, add_mod_eq_ite hj hns] at hv
    ext; simp only [finAddNat_val, add_mod_eq_ite hi hsn]; split_ifs at hv ⊢ <;> omega

private def cyclicPerm {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (s : ℕ) : Equiv.Perm (Fin n) :=
  if 2 * s < n then Equiv.swap i (finAddNat hn i s)
  else Equiv.swap i (finAddNat hn i (n / 2)) *
    Equiv.swap (finAddNat hn i (n / 2)) (finAddNat hn i 1)

private lemma cyclicPerm_mem_iff {n : ℕ} (hn : 3 ≤ n) {i a : Fin n} {s t : ℕ}
    (hs1 : 1 ≤ s) (hsm : s ≤ n / 2) (ht1 : 1 ≤ t) (htm : t ≤ n / 2) :
    cyclicPerm hn i s a = finAddNat hn a t ↔ a = i ∧ t = s := by
  have hi := i.2
  have hsn : s < n := by omega
  have htn : t < n := by omega
  dsimp [cyclicPerm]; split_ifs with h2s
  · constructor
    · intro heq
      have hne : Equiv.swap i (finAddNat hn i s) a ≠ a := heq ▸ finAddNat_ne_self hn a ht1 htn
      have hor : a = i ∨ a = finAddNat hn i s := by
        by_contra hnor; push Not at hnor
        exact hne (Equiv.swap_apply_of_ne_of_ne hnor.1 hnor.2)
      rcases hor with hai | hais
      · rw [hai, Equiv.swap_apply_left] at heq
        exact ⟨hai, ((finAddNat_eq_iff hn i hsn htn).mp heq).symm⟩
      · rw [hais, Equiv.swap_apply_right, finAddNat_add] at heq
        have hv := congrArg Fin.val heq
        simp only [finAddNat_val, add_mod_eq_ite hi (by omega : s + t < n)] at hv
        split_ifs at hv <;> omega
    · rintro ⟨hai, hts⟩; rw [hai, hts]; exact Equiv.swap_apply_left i (finAddNat hn i s)
  · have hm_eq : n / 2 = s := by omega
    let m : ℕ := n / 2
    have hmn : m < n := by omega
    have hm2 : 2 ≤ m := by omega
    have hab : i ≠ finAddNat hn i m := (finAddNat_ne_self hn i (by omega) hmn).symm
    have hac : i ≠ finAddNat hn i 1 := (finAddNat_ne_self hn i (by omega) (by omega)).symm
    have hbc : finAddNat hn i m ≠ finAddNat hn i 1 :=
      fun h ↦ by have := (finAddNat_eq_iff hn i hmn (by omega)).mp h; omega
    have hval_i : (Equiv.swap i (finAddNat hn i m) *
        Equiv.swap (finAddNat hn i m) (finAddNat hn i 1)) i = finAddNat hn i m := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    have hval_m : (Equiv.swap i (finAddNat hn i m) *
        Equiv.swap (finAddNat hn i m) (finAddNat hn i 1)) (finAddNat hn i m) =
        finAddNat hn i 1 := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    have hval_1 : (Equiv.swap i (finAddNat hn i m) *
        Equiv.swap (finAddNat hn i m) (finAddNat hn i 1)) (finAddNat hn i 1) = i := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
    constructor
    · intro heq
      have hne : (Equiv.swap i (finAddNat hn i m) *
          Equiv.swap (finAddNat hn i m) (finAddNat hn i 1)) a ≠ a :=
        heq ▸ finAddNat_ne_self hn a ht1 htn
      have hor : a = i ∨ a = finAddNat hn i m ∨ a = finAddNat hn i 1 := by
        by_contra hnor; push Not at hnor; obtain ⟨h1, h2, h3⟩ := hnor
        exfalso; apply hne
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3,
          Equiv.swap_apply_of_ne_of_ne h1 h2]
      rcases hor with hai | haim | hai1
      · rw [hai, hval_i] at heq
        exact ⟨hai, by have hmt := (finAddNat_eq_iff hn i hmn htn).mp heq; omega⟩
      · rw [haim, hval_m, finAddNat_add] at heq
        have hv := congrArg Fin.val heq
        simp only [finAddNat_val, add_mod_eq_ite hi (by omega : 1 < n)] at hv
        by_cases hlt : m + t < n
        · rw [add_mod_eq_ite hi hlt] at hv; split_ifs at hv <;> omega
        · rw [show m + t = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at hv
          split_ifs at hv <;> omega
      · rw [hai1, hval_1, finAddNat_add] at heq
        have hv := congrArg Fin.val heq
        simp only [finAddNat_val, add_mod_eq_ite hi (by omega : 1 + t < n)] at hv
        split_ifs at hv <;> omega
    · rintro ⟨hai, hts⟩; rw [hai, hts]; simpa [m, hm_eq] using hval_i

private lemma upper_bound_doublyStochastic {n : ℕ} (hn : 3 ≤ n) :
    facialDistance (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ≤
      1 / Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ) := by
  classical
  let m : ℕ := n / 2
  have hm_pos : 0 < m := by omega
  have hnm_pos : 0 < n - m := by omega
  have hn_pos : 0 < n := by omega
  let idx : Finset (Fin n × ℕ) := Finset.univ ×ˢ Finset.Icc 1 m
  let φ : Fin n × ℕ → Fin n × Fin n := fun p ↦ (p.1, finAddNat hn p.1 p.2)
  have hφ_inj : Set.InjOn φ (idx : Set (Fin n × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, idx, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hp₁ hp₂
    obtain ⟨hi, hsnd⟩ := Prod.mk.inj heq; rw [hi] at hsnd
    exact Prod.ext hi ((finAddNat_eq_iff hn p₂.1 (by omega) (by omega)).mp hsnd)
  let Z : Finset (Fin n × Fin n) := idx.image φ
  have hidx_card : idx.card = n * m := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
    exact congrArg (n * ·) (by omega)
  have hZ_card : Z.card = n * m := by rw [Finset.card_image_of_injOn hφ_inj, hidx_card]
  have hrow_card : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n ↦ (i, j) ∈ Z)).card = m := by
    intro i
    have heq : Finset.univ.filter (fun j : Fin n ↦ (i, j) ∈ Z) =
        (Finset.Icc 1 m).image (fun s : ℕ ↦ finAddNat hn i s) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z, Finset.mem_image, idx,
        Finset.mem_product, Prod.mk.injEq, φ, Finset.mem_Icc]
      exact ⟨fun ⟨p, hp, hpi, hpj⟩ ↦ ⟨p.2, hp, hpi ▸ hpj⟩,
        fun ⟨s, hs, hjs⟩ ↦ ⟨(i, s), hs, rfl, hjs⟩⟩
    rw [heq, Finset.card_image_of_injOn]
    · simp only [Nat.card_Icc]; omega
    · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
      exact (finAddNat_eq_iff hn i (by omega) (by omega)).mp h
  have hcol_card : ∀ j : Fin n, (Finset.univ.filter (fun i : Fin n ↦ (i, j) ∈ Z)).card = m := by
    intro j
    have heq : Finset.univ.filter (fun i : Fin n ↦ (i, j) ∈ Z) =
        (Finset.Icc 1 m).image (fun s : ℕ ↦ finAddNat hn j (n - s)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z, Finset.mem_image, idx,
        Finset.mem_product, Prod.mk.injEq, φ, Finset.mem_Icc]
      refine ⟨fun ⟨p, hp, hpi, hpj⟩ ↦ ⟨p.2, hp, ?_⟩, fun ⟨s, hs, his⟩ ↦ ⟨(i, s), hs, rfl, ?_⟩⟩
      · rw [hpi] at hpj; exact ((finAddNat_eq_iff_sub hn i j hp.1 (by omega)).mp hpj).symm
      · exact (finAddNat_eq_iff_sub hn i j hs.1 (by omega)).mpr his.symm
    rw [heq, Finset.card_image_of_injOn]
    · simp only [Nat.card_Icc]; omega
    · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
      have := (finAddNat_eq_iff hn j (by omega) (by omega)).mp h; omega
  let Y : Matrix (Fin n) (Fin n) ℝ :=
    ((1 / ((n * m : ℕ) : ℝ)) • ∑ p ∈ idx, (cyclicPerm hn p.1 p.2).permMatrix ℝ)
  have hY_Z : ∀ i j : Fin n, (i, j) ∈ Z → Y i j = 1 / ((n * m : ℕ) : ℝ) := by
    intro i j hijZ
    obtain ⟨q, hq_idx, hq_eq⟩ := Finset.mem_image.mp hijZ
    have hq_Icc := Finset.mem_Icc.mp (Finset.mem_product.mp hq_idx).2
    have hi : q.1 = i := congrArg Prod.fst hq_eq
    have hj : finAddNat hn q.1 q.2 = j := congrArg Prod.snd hq_eq
    change (1 / ((n * m : ℕ) : ℝ)) * (∑ p ∈ idx, (cyclicPerm hn p.1 p.2).permMatrix ℝ) i j =
      1 / ((n * m : ℕ) : ℝ)
    rw [Matrix.sum_apply]
    have hsum1 : ∑ p ∈ idx, (cyclicPerm hn p.1 p.2).permMatrix ℝ i j = 1 := by
      rw [Finset.sum_eq_single q]
      · rw [permMatrix_apply_eq]
        have hhit : cyclicPerm hn q.1 q.2 i = j := by
          rw [← hi, ← hj]
          exact (cyclicPerm_mem_iff hn hq_Icc.1 hq_Icc.2 hq_Icc.1 hq_Icc.2).mpr ⟨rfl, rfl⟩
        simp [hhit]
      · intro p hp hne
        have hp_Icc := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
        rw [permMatrix_apply_eq]; refine ite_eq_right_iff.mpr fun hhit ↦ ?_
        have hj' : finAddNat hn i q.2 = j := hi ▸ hj
        obtain ⟨hpi, hpq⟩ :=
          (cyclicPerm_mem_iff hn hp_Icc.1 hp_Icc.2 hq_Icc.1 hq_Icc.2).mp (hhit.trans hj'.symm)
        exact False.elim (hne (Prod.ext (hpi.symm.trans hi.symm) hpq.symm))
      · intro hnot; exact False.elim (hnot hq_idx)
    rw [hsum1, mul_one]
  let F : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {M ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) | ∀ p ∈ Z, M p.1 p.2 = 0}
  have hF_face : Convex.IsFace (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) F := by
    let f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ -∑ p ∈ Z, M p.1 p.2
        map_add' := fun M N ↦ by simp [Finset.sum_add_distrib]; ring
        map_smul' := fun c M ↦ by simp [Finset.mul_sum] }
    refine isFace_of_linear_max f ?_
    ext M; simp only [F, mem_ofPred_eq, f, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun ⟨hMB, hMZ⟩ ↦ ⟨hMB, fun N hNB ↦ ?_⟩, fun ⟨hMB, hmax⟩ ↦ ⟨hMB, fun p hpZ ↦ ?_⟩⟩
    · have hsum0 : ∑ p ∈ Z, M p.1 p.2 = 0 := Finset.sum_eq_zero hMZ
      have hN_nn : 0 ≤ ∑ p ∈ Z, N p.1 p.2 :=
        Finset.sum_nonneg fun p _ ↦ nonneg_of_mem_doublyStochastic hNB
      linarith
    · have h1B : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ doublyStochastic ℝ (Fin n) :=
        (doublyStochastic ℝ (Fin n)).one_mem
      have h1Z : ∀ q ∈ Z, (1 : Matrix (Fin n) (Fin n) ℝ) q.1 q.2 = 0 := by
        intro q hqZ; obtain ⟨⟨a, s⟩, hmem, hqeq⟩ := Finset.mem_image.mp hqZ
        have hsIcc := Finset.mem_Icc.mp (Finset.mem_product.mp hmem).2
        have hne : q.1 ≠ q.2 := by
          rw [← congrArg Prod.fst hqeq, ← congrArg Prod.snd hqeq]
          exact (finAddNat_ne_self hn a hsIcc.1 (by omega)).symm
        exact Matrix.one_apply_ne hne
      have hle0 : -∑ q ∈ Z, (1 : Matrix (Fin n) (Fin n) ℝ) q.1 q.2 ≤ -∑ q ∈ Z, M q.1 q.2 :=
        hmax 1 h1B
      rw [Finset.sum_eq_zero h1Z, neg_zero] at hle0
      have hM_nn : ∀ q ∈ Z, 0 ≤ M q.1 q.2 := fun q _ ↦ nonneg_of_mem_doublyStochastic hMB
      exact (Finset.sum_eq_zero_iff_of_nonneg hM_nn).mp
        (le_antisymm (by linarith) (Finset.sum_nonneg hM_nn)) p hpZ
  have hyC : Y ∈ convexHull ℝ
      ((doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)).extremePoints ℝ \ F) := by
    have hnm_r : ((n * m : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨idx, inferInstance, fun _ ↦ 1 / ((n * m : ℕ) : ℝ),
      fun p ↦ (cyclicPerm hn p.1.1 p.1.2).permMatrix ℝ, fun _ ↦ by positivity, ?_, ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hidx_card, nsmul_eq_mul,
        one_div]; exact mul_inv_cancel₀ hnm_r
    · intro p
      refine ⟨?_, fun hpF ↦ ?_⟩
      · rw [extremePoints_doublyStochastic]; exact ⟨cyclicPerm hn p.1.1 p.1.2, rfl⟩
      · have h0 : (cyclicPerm hn p.1.1 p.1.2).permMatrix ℝ (φ p.1).1 (φ p.1).2 = 0 :=
          hpF.2 _ (Finset.mem_image_of_mem φ p.2)
        have hp_Icc := Finset.mem_Icc.mp (Finset.mem_product.mp p.2).2
        rw [permMatrix_apply_eq] at h0
        have hhit : cyclicPerm hn p.1.1 p.1.2 (φ p.1).1 = (φ p.1).2 :=
          (cyclicPerm_mem_iff hn hp_Icc.1 hp_Icc.2 hp_Icc.1 hp_Icc.2).mpr ⟨rfl, rfl⟩
        simp [hhit] at h0
    · dsimp [Y]; rw [Finset.smul_sum, ← Finset.sum_attach idx (fun p ↦
        (1 / ((n * m : ℕ) : ℝ)) • (cyclicPerm hn p.1 p.2).permMatrix ℝ)]
  have hyB : Y ∈ doublyStochastic ℝ (Fin n) :=
    convexHull_min (fun _ h ↦ extremePoints_subset (And.left h)) convex_doublyStochastic hyC
  have hFP : F ≠ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    intro hEq; have hyF : Y ∈ F := hEq ▸ hyB
    obtain ⟨p₀, hp₀⟩ : Z.Nonempty := by
      rw [← Finset.card_pos, hZ_card]; exact Nat.mul_pos hn_pos hm_pos
    have h0 : Y p₀.1 p₀.2 = 0 := hyF.2 p₀ hp₀; rw [hY_Z p₀.1 p₀.2 hp₀] at h0
    have hpos : (0 : ℝ) < 1 / ((n * m : ℕ) : ℝ) := by positivity
    linarith
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j : Fin n ↦
    if (i, j) ∈ Z then 0 else Y i j + 1 / ((n * (n - m) : ℕ) : ℝ))
  have hxB : X ∈ doublyStochastic ℝ (Fin n) := by
    have hsum_axis : ∀ (p : Fin n → Prop) [DecidablePred p] (y x : Fin n → ℝ),
        (∀ u, p u → y u = 1 / ((n * m : ℕ) : ℝ)) →
        (∀ u, x u = if p u then 0 else y u + 1 / ((n * (n - m) : ℕ) : ℝ)) →
        (Finset.univ.filter p).card = m → (∑ u : Fin n, y u = 1) → ∑ u : Fin n, x u = 1 := by
      intro p _ y x hyZ hx_def hcard htot
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
      have h1 : ∑ u ∈ Finset.univ.filter p, x u = 0 := Finset.sum_eq_zero fun u hu ↦ by
        rw [hx_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Finset.mem_filter.mp hu).2)]
      have hYz : ∑ u ∈ Finset.univ.filter p, y u = 1 / (n : ℝ) := by
        calc ∑ u ∈ Finset.univ.filter p, y u
            = ∑ _ ∈ Finset.univ.filter p, (1 / ((n * m : ℕ) : ℝ)) :=
              Finset.sum_congr rfl fun u hu ↦ hyZ u (Finset.mem_filter.mp hu).2
          _ = (m : ℝ) * (1 / ((n * m : ℕ) : ℝ)) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ = 1 / (n : ℝ) := by rw [Nat.cast_mul]; field_simp
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p] at htot
      have hYc : ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ p u), y u = 1 - 1 / (n : ℝ) := by linarith
      have hcompl_card : (Finset.univ.filter (fun u ↦ ¬ p u)).card = n - m := by
        have htotc := Finset.card_filter_add_card_filter_not p (s := Finset.univ)
        rw [hcard, Finset.card_univ, Fintype.card_fin] at htotc; omega
      have h2 :
          ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ p u), x u = (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) := by
        calc ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ p u), x u
            = ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ p u), (y u + 1 / ((n * (n - m) : ℕ) : ℝ)) :=
              Finset.sum_congr rfl fun u hu ↦ by
                rw [hx_def, ite_eq_right_iff.mpr fun hp ↦
                  False.elim ((Finset.mem_filter.mp hu).2 hp)]
          _ = (∑ u ∈ Finset.univ.filter (fun u ↦ ¬ p u), y u) +
                ((n - m : ℕ) : ℝ) * (1 / ((n * (n - m) : ℕ) : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, hcompl_card, nsmul_eq_mul]
          _ = (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) := by
              have hsub_ne : ((n - m : ℕ) : ℝ) ≠ 0 := by positivity
              rw [hYc, Nat.cast_mul]; field_simp
      linarith
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp [X]; split_ifs
      · exact le_rfl
      · have hYnn : 0 ≤ Y i j := nonneg_of_mem_doublyStochastic hyB; positivity
    · exact hsum_axis (fun j ↦ (i, j) ∈ Z) (fun j ↦ Y i j) (fun j ↦ X i j)
        (fun j hj ↦ hY_Z i j hj) (fun _ ↦ rfl) (hrow_card i) (sum_row_of_mem_doublyStochastic hyB i)
    · exact hsum_axis (fun i ↦ (i, j) ∈ Z) (fun i ↦ Y i j) (fun i ↦ X i j)
        (fun i hi ↦ hY_Z i j hi) (fun _ ↦ rfl) (hcol_card j) (sum_col_of_mem_doublyStochastic hyB j)
  have hxF : X ∈ F := ⟨hxB, fun p hpZ ↦ by simp [X, hpZ]⟩
  have hnorm_sq : ‖X - Y‖ ^ 2 = 1 / ((n ^ 2 / 4 : ℕ) : ℝ) := by
    rw [frobenius_norm_sq, ← Finset.sum_product', Finset.univ_product_univ,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n ↦ p ∈ Z)]
    have hZ_filt : Finset.univ.filter (fun p : Fin n × Fin n ↦ p ∈ Z) = Z := by ext p; simp
    have hZc_card : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p ∉ Z)).card = n * (n - m) := by
      have htot := Finset.card_filter_add_card_filter_not
        (fun p : Fin n × Fin n ↦ p ∈ Z) (s := Finset.univ)
      rw [hZ_filt, hZ_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      have hsub : n * n = n * m + n * (n - m) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.div_le_self n 2)]
      omega
    have hsum1 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p ∈ Z), (X - Y) p.1 p.2 ^ 2 =
        1 / ((n * m : ℕ) : ℝ) := by
      rw [hZ_filt]
      calc ∑ p ∈ Z, (X - Y) p.1 p.2 ^ 2
          = ∑ _ ∈ Z, (1 / ((n * m : ℕ) : ℝ)) ^ 2 :=
            Finset.sum_congr rfl fun p hpZ ↦ by simp [X, hpZ, hY_Z p.1 p.2 hpZ]
        _ = ((n * m : ℕ) : ℝ) * (1 / ((n * m : ℕ) : ℝ)) ^ 2 := by
            rw [Finset.sum_const, hZ_card, nsmul_eq_mul]
        _ = 1 / ((n * m : ℕ) : ℝ) := by field_simp
    have hsum2 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p ∉ Z), (X - Y) p.1 p.2 ^ 2 =
        1 / ((n * (n - m) : ℕ) : ℝ) := by
      calc ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p ∉ Z), (X - Y) p.1 p.2 ^ 2
          = ∑ _ ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p ∉ Z),
              (1 / ((n * (n - m) : ℕ) : ℝ)) ^ 2 :=
            Finset.sum_congr rfl fun p hp ↦ by simp [X, (Finset.mem_filter.mp hp).2]
        _ = ((n * (n - m) : ℕ) : ℝ) * (1 / ((n * (n - m) : ℕ) : ℝ)) ^ 2 := by
            rw [Finset.sum_const, hZc_card, nsmul_eq_mul]
        _ = 1 / ((n * (n - m) : ℕ) : ℝ) := by field_simp
    rw [hsum1, hsum2]
    have hnat : m * (n - m) = n ^ 2 / 4 := nat_half_mul_sub_eq_sq_div_four n
    have hcast : ((n * m : ℕ) : ℝ) * ((n * (n - m) : ℕ) : ℝ) =
        (n : ℝ) ^ 2 * ((n ^ 2 / 4 : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, show (n * m) * (n * (n - m)) = n ^ 2 * (m * (n - m)) by ring, hnat,
        Nat.cast_mul, Nat.cast_pow]
    have hsum_num : ((n * (n - m) : ℕ) : ℝ) + ((n * m : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Nat.cast_add, show n * (n - m) + n * m = n * ((n - m) + m) by ring,
        Nat.sub_add_cancel (by omega : m ≤ n), ← sq, Nat.cast_pow]
    have hnm_ne : ((n * m : ℕ) : ℝ) ≠ 0 := by positivity
    have hnnm_ne : ((n * (n - m) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos hn_pos hnm_pos).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hD_ne : ((n ^ 2 / 4 : ℕ) : ℝ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr ?_
      have h9 : 9 ≤ n ^ 2 := by nlinarith
      omega
    calc 1 / ((n * m : ℕ) : ℝ) + 1 / ((n * (n - m) : ℕ) : ℝ)
        = (((n * (n - m) : ℕ) : ℝ) + ((n * m : ℕ) : ℝ)) /
            (((n * m : ℕ) : ℝ) * ((n * (n - m) : ℕ) : ℝ)) := by field_simp
      _ = (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 * ((n ^ 2 / 4 : ℕ) : ℝ)) := by rw [hsum_num, hcast]
      _ = 1 / ((n ^ 2 / 4 : ℕ) : ℝ) := by field_simp
  have hdist_eq : dist X Y = 1 / Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (X - Y)), hnorm_sq,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact hdist_eq ▸ facialDistance_le_dist hF_face ⟨X, hxF⟩ hFP hxF hyC

/-! ### Main theorem: Proposition 3.1 -/

/-- **Proposition 3.1 (`prop:birkhoff`)**: For $n \ge 3$, the Birkhoff polytope
$B_n = \{X \in \mathbb{R}^{n \times n} : X \ge 0,\, X \mathbf{1} = \mathbf{1},\,
X^T \mathbf{1} = \mathbf{1}\}$ equipped with the Frobenius norm has facial distance
$$\Phi(B_n) = \frac{1}{\sqrt{\lfloor n^2 / 4 \rfloor}}.$$ -/
theorem facialDistance_doublyStochastic {n : ℕ} (hn : 3 ≤ n) :
    facialDistance (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) =
      1 / Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ) :=
  le_antisymm (upper_bound_doublyStochastic hn) (lower_bound_doublyStochastic hn)

end Papers.arxiv_2609_32440
