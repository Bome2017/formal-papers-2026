module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Orinda, Geoffrey Mboya, Arvince
   Ogendi, "Hom--Lie Algebras and Explicit MSS Partition Bounds for $(6,3)$ Biangular Frames",
   arXiv:2609.00215, https://arxiv.org/abs/2609.00215. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2609_00215.Defs

/-!
# Commutator Norm Refutations and Explicit Hom--Lie MSS Partition Bounds

Refutations of the claimed commutator spectrum and norm for six-vertex graphs, general
skew-symmetric submatrix norm bounds, induced-subgraph adjacency norm bounds, the explicit
Hom--Lie subset bound for `(6, 3)` biangular frames, and the comparison with the universal
Marcus--Spielman--Srivastava partition bound.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_00215

open Matrix Finset

/-! ### Helper Lemmas on Euclidean Matrix Norms and Orthogonality -/

private lemma toEuclideanLin_ofLp_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (i : κ) :
    (M.toEuclideanLin x).ofLp i = ∑ j : ι, M i j * x.ofLp j := rfl

private lemma euclidean_norm_sq_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma toEuclideanLin_norm_sq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖M.toEuclideanLin x‖ ^ 2 = ∑ i : κ, (∑ j : ι, M i j * x.ofLp j) ^ 2 := by
  rw [euclidean_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [toEuclideanLin_ofLp_apply]

private lemma two_orthonormal_bessel {ι : Type*} [Fintype ι] (r e₁ e₂ : ι → ℝ)
    (h1 : ∑ j : ι, e₁ j ^ 2 = 1) (h2 : ∑ j : ι, e₂ j ^ 2 = 1)
    (h12 : ∑ j : ι, e₁ j * e₂ j = 0) :
    (∑ j : ι, r j * e₁ j) ^ 2 + (∑ j : ι, r j * e₂ j) ^ 2 ≤ ∑ j : ι, r j ^ 2 := by
  set a := ∑ j : ι, r j * e₁ j; set b := ∑ j : ι, r j * e₂ j
  have hnn : 0 ≤ ∑ j : ι, (r j - a * e₁ j - b * e₂ j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ j : ι, (r j - a * e₁ j - b * e₂ j) ^ 2 = (∑ j : ι, r j ^ 2) - a ^ 2 - b ^ 2 := by
    trans ∑ j : ι, (r j ^ 2 + a ^ 2 * e₁ j ^ 2 + b ^ 2 * e₂ j ^ 2 -
        2 * a * (r j * e₁ j) - 2 * b * (r j * e₂ j) + 2 * a * b * (e₁ j * e₂ j))
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h12]
      change (∑ j : ι, r j ^ 2) + a ^ 2 * 1 + b ^ 2 * 1 - 2 * a * a - 2 * b * b + 2 * a * b * 0 = _
      ring
  linarith

/-! ### Commutator Spectral Refutations -/

/-- The trace of the square of any `6 × 6` integer matrix cast to `ℝ` cannot equal `-59 / 7`. -/
theorem trace_sq_int_matrix_ne (C : Matrix (Fin 6) (Fin 6) ℤ) :
    ((C.map (Int.cast : ℤ → ℝ)) ^ 2).trace ≠ (-59 / 7 : ℝ) := by
  have hpow : (C.map (Int.cast : ℤ → ℝ)) ^ 2 = (C ^ 2).map (Int.cast : ℤ → ℝ) := by
    simpa [RingHom.mapMatrix_apply] using
      (RingHom.map_pow ((Int.castRingHom ℝ).mapMatrix (m := Fin 6)) C 2).symm
  have htr : ((C.map (Int.cast : ℤ → ℝ)) ^ 2).trace = ((C ^ 2).trace : ℝ) := by
    rw [hpow, Matrix.trace, Matrix.trace]; simp [Matrix.diag_apply]
  rw [htr]; intro h
  have h7 : ((7 * (C ^ 2).trace : ℤ) : ℝ) = ((-59 : ℤ) : ℝ) := by push_cast; linarith
  have hint : 7 * (C ^ 2).trace = -59 := Int.cast_injective h7
  omega

/-- Entrywise formula for the commutator `[A₁, A₂]` of a graph and its complement:
`[A₁, A₂]_{ij} = deg(i) - deg(j)`. -/
theorem graph_commutator_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) :
    matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ) i j = (G.degree i : ℝ) - (G.degree j : ℝ) := by
  let A₁ := G.adjMatrix ℝ; let A₂ := Gᶜ.adjMatrix ℝ
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
  have hA₂ : A₂ = J - 1 - A₁ := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [A₁, A₂, J, SimpleGraph.adjMatrix_apply]
    · by_cases h : G.Adj a b <;>
        simp [A₁, A₂, J, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, hab, h]
  have hcomm : matComm A₁ A₂ = A₁ * J - J * A₁ := by rw [matComm_apply, hA₂]; noncomm_ring
  have hdeg : ∀ v : Fin n, ∑ k : Fin n, A₁ v k = (G.degree v : ℝ) := fun v => by
    have hcard : (Finset.univ.filter fun k : Fin n => G.Adj v k).card = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext k; simp [SimpleGraph.mem_neighborFinset]
    simp [A₁, SimpleGraph.adjMatrix_apply, ← hcard]
  rw [hcomm]
  simp only [Matrix.sub_apply, Matrix.mul_apply, J, Matrix.of_apply, mul_one, one_mul]
  have hsym : ∀ k : Fin n, A₁ k j = A₁ j k := fun k => by
    simp [A₁, SimpleGraph.adjMatrix_apply, G.adj_comm]
  simp_rw [hsym]; rw [hdeg i, hdeg j]

/-- Exact squared operator norm of `[A₁, A₂]` for any finite graph on `n > 0` vertices:
`‖[A₁, A₂]‖² = n ∑ d_i² - (∑ d_i)²`. -/
theorem graph_commutator_opNorm_sq {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (Matrix.l2OpNorm (matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ))) ^ 2 =
      (n : ℝ) * ∑ i : Fin n, (G.degree i : ℝ) ^ 2 - (∑ i : Fin n, (G.degree i : ℝ)) ^ 2 := by
  set C := matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)
  set d : Fin n → ℝ := fun i => (G.degree i : ℝ)
  set U : ℝ := (n : ℝ)
  have hU : 0 < U := Nat.cast_pos.mpr hn
  have hU0 : U ≠ 0 := ne_of_gt hU
  set μ : ℝ := (∑ i : Fin n, d i) / U
  set w : Fin n → ℝ := fun i => d i - μ
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [μ, U]; field_simp; ring
  set W : ℝ := ∑ i : Fin n, w i ^ 2
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hUW : U * W = U * ∑ i : Fin n, d i ^ 2 - (∑ i : Fin n, d i) ^ 2 := by
    have hW_exp : W = (∑ i : Fin n, d i ^ 2) - 2 * μ * (∑ i : Fin n, d i) + U * μ ^ 2 := by
      calc W = ∑ i : Fin n, (d i ^ 2 - 2 * μ * d i + μ ^ 2) :=
                Finset.sum_congr rfl fun i _ => by dsimp only [w]; ring
        _ = (∑ i : Fin n, d i ^ 2) - 2 * μ * (∑ i : Fin n, d i) + U * μ ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, U]
    rw [hW_exp]; dsimp only [μ]; field_simp; ring
  have hCx_sq : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖C.toEuclideanLin x‖ ^ 2 =
        (∑ j : Fin n, x.ofLp j) ^ 2 * W + (∑ j : Fin n, w j * x.ofLp j) ^ 2 * U := by
    intro x; rw [toEuclideanLin_norm_sq]
    set A : ℝ := ∑ j : Fin n, x.ofLp j; set B : ℝ := ∑ j : Fin n, w j * x.ofLp j
    have hrow : ∀ i : Fin n, ∑ j : Fin n, C i j * x.ofLp j = A * w i - B := fun i => by
      calc ∑ j : Fin n, C i j * x.ofLp j
          = ∑ j : Fin n, (w i * x.ofLp j - w j * x.ofLp j) := Finset.sum_congr rfl fun j _ => by
              dsimp only [C]; rw [graph_commutator_apply]; dsimp only [w, d]; ring
        _ = A * w i - B := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    calc ∑ i : Fin n, (∑ j : Fin n, C i j * x.ofLp j) ^ 2
        = ∑ i : Fin n, (A ^ 2 * w i ^ 2 - 2 * A * B * w i + B ^ 2) :=
            Finset.sum_congr rfl fun i _ => by rw [hrow i]; ring
      _ = A ^ 2 * W - 2 * A * B * (∑ i : Fin n, w i) + U * B ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, W, U]
      _ = A ^ 2 * W + B ^ 2 * U := by rw [hw_sum]; ring
  have hle : Matrix.l2OpNorm C ≤ Real.sqrt (U * W) := by
    rw [Matrix.l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    change ‖C.toEuclideanLin x‖ ≤ Real.sqrt (U * W) * ‖x‖
    have hsq : ‖C.toEuclideanLin x‖ ^ 2 ≤ (Real.sqrt (U * W) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hU) hW_nn), hCx_sq, euclidean_norm_sq_eq]
      by_cases hW0 : W = 0
      · have hw0 : ∀ j : Fin n, w j = 0 := fun j =>
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hW0 j
            (Finset.mem_univ j))
        simp [hW0, hw0]
      · have hWpos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
        have hW0' : W ≠ 0 := ne_of_gt hWpos
        have hb := two_orthonormal_bessel x.ofLp (fun _ => 1 / Real.sqrt U)
          (fun j => w j / Real.sqrt W)
          (by simp [Real.sq_sqrt (le_of_lt hU), U, hU0])
          (by simp only [div_pow, ← Finset.sum_div, Real.sq_sqrt hW_nn]; exact div_self hW0')
          (by simp only [one_div, mul_div_assoc', ← Finset.mul_sum, ← Finset.sum_div, hw_sum,
                zero_div, mul_zero])
        have h1 : (∑ j : Fin n, x.ofLp j * (1 / Real.sqrt U)) ^ 2 =
            (∑ j : Fin n, x.ofLp j) ^ 2 / U := by
          rw [← Finset.sum_mul, mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hU)]; ring
        have h2 : (∑ j : Fin n, x.ofLp j * (w j / Real.sqrt W)) ^ 2 =
            (∑ j : Fin n, w j * x.ofLp j) ^ 2 / W := by
          have : ∑ j : Fin n, x.ofLp j * (w j / Real.sqrt W) =
              (∑ j : Fin n, w j * x.ofLp j) / Real.sqrt W := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [this, div_pow, Real.sq_sqrt hW_nn]
        rw [h1, h2] at hb
        have hmul := mul_le_mul_of_nonneg_left hb (mul_nonneg (le_of_lt hU) hW_nn)
        have hEq : U * W * ((∑ j, x.ofLp j) ^ 2 / U + (∑ j, w j * x.ofLp j) ^ 2 / W) =
            (∑ j, x.ofLp j) ^ 2 * W + (∑ j, w j * x.ofLp j) ^ 2 * U := by field_simp
        linarith
    nlinarith [norm_nonneg (C.toEuclideanLin x),
      mul_nonneg (Real.sqrt_nonneg (U * W)) (norm_nonneg x)]
  have hge : Real.sqrt (U * W) ≤ Matrix.l2OpNorm C := by
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hu_sq : ‖u‖ ^ 2 = U := by rw [euclidean_norm_sq_eq]; simp [u, U]
    have hCu_sq : ‖C.toEuclideanLin u‖ ^ 2 = U ^ 2 * W := by
      rw [hCx_sq, show ∑ j : Fin n, u.ofLp j = U by simp [u, U],
        show ∑ j : Fin n, w j * u.ofLp j = 0 by simpa [u] using hw_sum]; ring
    have hbound := ContinuousLinearMap.le_opNorm C.toEuclideanLin.toContinuousLinearMap u
    change ‖C.toEuclideanLin u‖ ≤ Matrix.l2OpNorm C * ‖u‖ at hbound
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    rw [hCu_sq, mul_pow, hu_sq] at hsq
    calc Real.sqrt (U * W) ≤ Real.sqrt ((Matrix.l2OpNorm C) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Matrix.l2OpNorm C := Real.sqrt_sq (norm_nonneg _)
  rw [le_antisymm hle hge, Real.sq_sqrt (mul_nonneg (le_of_lt hU) hW_nn), hUW]

/-- For every graph `G` on `6` vertices, the commutator `C = [A₁, A₂]` satisfies
`tr(C²) ≠ -59 / 7` and `‖C‖ ≠ √(59 / 56)`, refuting the claimed commutator spectrum and norm. -/
theorem graph6_commutator_trace_sq_ne (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    let C := matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)
    (C ^ 2).trace ≠ (-59 / 7 : ℝ) ∧ Matrix.l2OpNorm C ≠ Real.sqrt (59 / 56) := by
  intro C; refine ⟨?_, ?_⟩
  · let Cint : Matrix (Fin 6) (Fin 6) ℤ :=
      Matrix.of fun i j => (G.degree i : ℤ) - (G.degree j : ℤ)
    have hC : C = Cint.map (Int.cast : ℤ → ℝ) := by
      ext i j; dsimp only [C, Cint]; rw [graph_commutator_apply]; simp
    rw [hC]; exact trace_sq_int_matrix_ne Cint
  · intro hnorm
    have hsq := graph_commutator_opNorm_sq (by omega : 0 < 6) G
    rw [show matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ) = C from rfl, hnorm,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 59 / 56)] at hsq
    let N : ℤ := 6 * (∑ i : Fin 6, ((G.degree i : ℤ) ^ 2)) - (∑ i : Fin 6, (G.degree i : ℤ)) ^ 2
    have hN : (N : ℝ) = 59 / 56 := by
      have hcast : (N : ℝ) =
          6 * ∑ i : Fin 6, (G.degree i : ℝ) ^ 2 - (∑ i : Fin 6, (G.degree i : ℝ)) ^ 2 := by
        dsimp only [N]; push_cast; rfl
      norm_num at hsq; rw [hcast, ← hsq]
    have h56 : ((56 * N : ℤ) : ℝ) = ((59 : ℤ) : ℝ) := by push_cast; linarith
    have hint : 56 * N = 59 := Int.cast_injective h56
    omega

/-- The Figure 1 graph is `2`-regular, so its complement is `3`-regular and `[A₁, A₂] = 0`. -/
theorem fig_commutator_eq_zero : matComm figA₁ figA₂ = 0 := by
  have hdeg : ∀ i : Fin 6, figSrgGraph.degree i = 2 := by decide
  ext i j; rw [figA₁_def, figA₂_def, graph_commutator_apply, hdeg i, hdeg j]; simp

/-- The commutator of Figure 1's adjacency matrices has operator norm `0 ≠ √(59 / 56)`. -/
theorem fig_commutator_opNorm_eq_zero :
    Matrix.l2OpNorm (matComm figA₁ figA₂) = 0 ∧
      Matrix.l2OpNorm (matComm figA₁ figA₂) ≠ Real.sqrt (59 / 56) := by
  have h0 : Matrix.l2OpNorm (matComm figA₁ figA₂) = 0 := by
    rw [fig_commutator_eq_zero, Matrix.l2OpNorm_zero]
  exact ⟨h0, by rw [h0]; exact ne_of_lt (Real.sqrt_pos.mpr (by norm_num))⟩

/-- For every graph on `6` vertices, `[A₁, A₂]` has rank at most `2` and kernel dimension at
least `4`, contradicting any spectrum with four nonzero eigenvalues. -/
theorem not_four_nonzero_eigenvalues_graph6_commutator (G : SimpleGraph (Fin 6))
    [DecidableRel G.Adj] :
    let C : Matrix (Fin 6) (Fin 6) ℝ := matComm (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)
    Matrix.rank C ≤ 2 ∧ 4 ≤ Module.finrank ℝ (LinearMap.ker C.mulVecLin) := by
  intro C
  set d : Fin 6 → ℝ := fun i => (G.degree i : ℝ); set u : Fin 6 → ℝ := fun _ => (1 : ℝ)
  have hrange : LinearMap.range C.mulVecLin ≤ Submodule.span ℝ ({d, u} : Set (Fin 6 → ℝ)) := by
    rintro _ ⟨x, rfl⟩
    have hx : C.mulVecLin x = (∑ j : Fin 6, x j) • d + (-(∑ j : Fin 6, d j * x j)) • u := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, d, u, C, graph_commutator_apply, mul_one]
      calc ∑ j : Fin 6, ((G.degree i : ℝ) - (G.degree j : ℝ)) * x j
          = ∑ j : Fin 6, ((G.degree i : ℝ) * x j - (G.degree j : ℝ) * x j) :=
              Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ j : Fin 6, x j) * (G.degree i : ℝ) + -(∑ j : Fin 6, (G.degree j : ℝ) * x j) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hrank : C.rank ≤ 2 := by
    rw [Matrix.rank]
    calc Module.finrank ℝ (LinearMap.range C.mulVecLin)
        ≤ Module.finrank ℝ (Submodule.span ℝ ({d, u} : Set (Fin 6 → ℝ))) :=
          Submodule.finrank_mono hrange
      _ ≤ ({d, u} : Finset (Fin 6 → ℝ)).card := by
          simpa [Finset.coe_insert, Finset.coe_singleton] using
            (finrank_span_le_card ({d, u} : Set (Fin 6 → ℝ)))
      _ ≤ 2 := Finset.card_le_two
  have hker : 4 ≤ Module.finrank ℝ (LinearMap.ker C.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    have hfin : Module.finrank ℝ (Fin 6 → ℝ) = 6 := by simp
    rw [hfin] at hrn; rw [Matrix.rank] at hrank; omega
  exact ⟨hrank, hker⟩

/-! ### Rank-Dependent Skew-Symmetric Submatrix Bound -/

/-- Principal submatrix operator norm never exceeds the full matrix operator norm. -/
theorem submatrixOpNorm_le_matrixOpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) :
    Matrix.l2OpNorm (M.submatrix (Subtype.val : S → Fin n) (Subtype.val : S →
      Fin n)) ≤ Matrix.l2OpNorm M := by
  rw [Matrix.l2OpNorm_def, Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖(M.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).toEuclideanLin x‖ ≤
    ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M‖ * ‖x‖
  let extx : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i => if h : i ∈ S then x.ofLp ⟨i, h⟩ else 0
  have hext_norm : ‖extx‖ = ‖x‖ := by
    have hsq : ‖extx‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [euclidean_norm_sq_eq, euclidean_norm_sq_eq]
      calc ∑ i : Fin n, (extx.ofLp i) ^ 2
          = ∑ i ∈ S, (if h : i ∈ S then x.ofLp ⟨i, h⟩ else 0) ^ 2 :=
              (Finset.sum_subset (Finset.subset_univ S) fun _ _ hi => by simp [extx, hi]).symm
        _ = ∑ i : S, (x.ofLp i) ^ 2 := by
              rw [← Finset.sum_attach S]; exact Finset.sum_congr rfl fun i _ => by simp [i.2]
    nlinarith [norm_nonneg extx, norm_nonneg x]
  have hsub_le :
      ‖(M.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).toEuclideanLin x‖ ≤
        ‖M.toEuclideanLin extx‖ := by
    have hsq :
        ‖(M.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).toEuclideanLin x‖ ^ 2 ≤
          ‖M.toEuclideanLin extx‖ ^ 2 := by
      rw [toEuclideanLin_norm_sq, toEuclideanLin_norm_sq]
      have hterm : ∀ i : S,
          ∑ j : S, (M.submatrix (Subtype.val : S → Fin n) (Subtype.val : S →
            Fin n)) i j * x.ofLp j =
            ∑ j : Fin n, M i.1 j * extx.ofLp j :=
        fun i => by
          calc ∑ j : S, M i.1 j.1 * x.ofLp j
              = ∑ j ∈ S.attach, M i.1 j.1 * (if h : j.1 ∈ S then x.ofLp ⟨j.1, h⟩ else 0) :=
                  Finset.sum_congr rfl fun j _ => by simp [j.2]
            _ = ∑ j ∈ S, M i.1 j * (if h : j ∈ S then x.ofLp ⟨j, h⟩ else 0) :=
                  Finset.sum_attach S fun j => M i.1 j * (if h : j ∈ S then x.ofLp ⟨j, h⟩ else 0)
            _ = ∑ j : Fin n, M i.1 j * extx.ofLp j :=
                  Finset.sum_subset (Finset.subset_univ S) fun _ _ hj => by simp [hj]
      calc ∑ i : S,
              (∑ j : S, (M.submatrix (Subtype.val : S → Fin n) (Subtype.val : S →
                Fin n)) i j * x.ofLp j) ^ 2
          = ∑ i ∈ S, (∑ j : Fin n, M i j * extx.ofLp j) ^ 2 := by
              rw [← Finset.sum_attach S]; exact Finset.sum_congr rfl fun i _ => by rw [hterm i]
        _ ≤ ∑ i : Fin n, (∑ j : Fin n, M i j * extx.ofLp j) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    nlinarith [norm_nonneg ((M.submatrix (Subtype.val : S → Fin n) (Subtype.val : S →
      Fin n)).toEuclideanLin x),
      norm_nonneg (M.toEuclideanLin extx)]
  have hclm := ContinuousLinearMap.le_opNorm M.toEuclideanLin.toContinuousLinearMap extx
  change ‖M.toEuclideanLin extx‖ ≤
    ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M‖ * ‖extx‖ at hclm
  rw [hext_norm] at hclm
  exact le_trans hsub_le hclm

private lemma skew_quad_eq_zero {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} (hB : Bᵀ = -B)
    (v : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, v i * B i j * v j = 0 := by
  have hneg : ∑ i : ι, ∑ j : ι, v i * B i j * v j = -(∑ i : ι, ∑ j : ι, v i * B i j * v j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij : B i j = -B j i := by
      have := congr_fun (congr_fun hB j) i
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    rw [hij]; ring
  linarith

/-- For every real skew-symmetric matrix `B`, the squared Euclidean operator norm is at most half
the squared Frobenius norm: `‖B‖² ≤ (1 / 2) ∑_{i,j} B_{ij}²`. -/
theorem skew_opNorm_sq_le_half_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : Bᵀ = -B) :
    ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (B i j) ^ 2 := by
  set F : ℝ := ∑ i : ι, ∑ j : ι, (B i j) ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt ((1 / 2 : ℝ) * F) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    rw [LinearMap.coe_toContinuousLinearMap']
    by_cases hBx : B.toEuclideanLin x = 0
    · rw [hBx, norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h => hBx (by simp [h])
      let e₁ : EuclideanSpace ℝ ι := (‖x‖⁻¹) • x
      have he₁_sq : ∑ j : ι, (e₁.ofLp j) ^ 2 = 1 := by
        rw [← euclidean_norm_sq_eq]; simp [e₁, norm_smul, inv_mul_cancel₀ (ne_of_gt hx_pos)]
      set y := B.toEuclideanLin e₁
      have hBx_smul : B.toEuclideanLin x = ‖x‖ • y := by
        simp only [y, e₁, map_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hx_pos), one_smul]
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun hy => hBx (by rw [hBx_smul, hy, smul_zero])
      let e₂ : EuclideanSpace ℝ ι := (‖y‖⁻¹) • y
      have he₂_sq : ∑ j : ι, (e₂.ofLp j) ^ 2 = 1 := by
        rw [← euclidean_norm_sq_eq]; simp [e₂, norm_smul, inv_mul_cancel₀ (ne_of_gt hy_pos)]
      have horth : ∑ j : ι, e₁.ofLp j * e₂.ofLp j = 0 := by
        have h1 : ∑ j : ι, e₁.ofLp j * y.ofLp j = 0 := by
          have : ∑ j : ι, e₁.ofLp j * y.ofLp j =
              ∑ j : ι, ∑ k : ι, e₁.ofLp j * B j k * e₁.ofLp k :=
            Finset.sum_congr rfl fun j _ => by
              rw [toEuclideanLin_ofLp_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          rw [this]; exact skew_quad_eq_zero hB e₁.ofLp
        calc ∑ j : ι, e₁.ofLp j * e₂.ofLp j
            = ‖y‖⁻¹ * ∑ j : ι, e₁.ofLp j * y.ofLp j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [e₂]; ring
          _ = 0 := by rw [h1, mul_zero]
      have hBe₂_ge : ‖y‖ ^ 2 ≤ ‖B.toEuclideanLin e₂‖ ^ 2 := by
        have hdot : ∑ i : ι, (B.toEuclideanLin e₂).ofLp i * e₁.ofLp i = -‖y‖ := by
          calc ∑ i : ι, (B.toEuclideanLin e₂).ofLp i * e₁.ofLp i
              = ∑ i : ι, ∑ j : ι, B i j * e₂.ofLp j * e₁.ofLp i :=
                  Finset.sum_congr rfl fun i _ => by rw [toEuclideanLin_ofLp_apply, Finset.sum_mul]
            _ = ∑ j : ι, ∑ i : ι, B i j * e₂.ofLp j * e₁.ofLp i := Finset.sum_comm
            _ = -(∑ j : ι, e₂.ofLp j * y.ofLp j) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [toEuclideanLin_ofLp_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hij : B i j = -B j i := by
                    have := congr_fun (congr_fun hB j) i
                    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
                  rw [hij]; ring
            _ = -(‖y‖⁻¹ * ∑ j : ι, (y.ofLp j) ^ 2) := by
                  congr 1; rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ => by simp [e₂]; ring
            _ = -‖y‖ := by
                  rw [← euclidean_norm_sq_eq]; have hne : ‖y‖ ≠ 0 := ne_of_gt hy_pos; field_simp
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          (fun i => (B.toEuclideanLin e₂).ofLp i) (fun i => e₁.ofLp i)
        rw [hdot, neg_sq, he₁_sq, mul_one, ← euclidean_norm_sq_eq] at hcs; exact hcs
      have hbessel : ‖y‖ ^ 2 + ‖B.toEuclideanLin e₂‖ ^ 2 ≤ F := by
        rw [toEuclideanLin_norm_sq, toEuclideanLin_norm_sq, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ =>
          two_orthonormal_bessel (fun j => B i j) e₁.ofLp e₂.ofLp he₁_sq he₂_sq horth
      have hy_le : ‖y‖ ≤ Real.sqrt ((1 / 2 : ℝ) * F) := by
        calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((1 / 2 : ℝ) * F) := Real.sqrt_le_sqrt (by linarith)
      rw [hBx_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x), mul_comm]
      exact mul_le_mul_of_nonneg_right hy_le (norm_nonneg x)
  calc ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2
      ≤ (Real.sqrt ((1 / 2 : ℝ) * F)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (1 / 2 : ℝ) * F := Real.sq_sqrt (mul_nonneg (by norm_num) hF)

/-- Rank-dependent bound for principal submatrices of a real skew-symmetric matrix with entries in
`[-1, 1]`: `‖C_S‖ ≤ min(‖C‖, √(|S|(|S|-1)/2))`. -/
theorem skew_submatrix_opNorm_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : Cᵀ = -C)
    (hbound : ∀ i j : Fin n, |C i j| ≤ 1) (S : Finset (Fin n)) :
    Matrix.l2OpNorm (C.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)) ≤
      min (Matrix.l2OpNorm C) (Real.sqrt ((S.card * (S.card - 1) : ℝ) / 2)) := by
  refine le_min (submatrixOpNorm_le_matrixOpNorm C S) ?_
  let B := C.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)
  have hB : Bᵀ = -B := by
    ext i j; have := congr_fun (congr_fun hC i.1) j.1
    simpa [B, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.neg_apply] using this
  have hdiag : ∀ i : S, B i i = 0 := fun i => by
    have := congr_fun (congr_fun hB i) i; simp only [Matrix.transpose_apply,
      Matrix.neg_apply] at this
    linarith
  have hsum : ∑ i : S, ∑ j : S, (B i j) ^ 2 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    calc ∑ i : S, ∑ j : S, (B i j) ^ 2
        ≤ ∑ i : S, ∑ j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_pow two_ne_zero,
              zero_add]
            exact Finset.sum_le_sum fun j _ => by
              have h1 : |B i j| ≤ 1 := hbound i.1 j.1; rw [← sq_abs]; nlinarith [abs_nonneg (B i j)]
      _ = ∑ _i : S, ((S.card : ℝ) - 1) := Finset.sum_congr rfl fun i _ => by
            have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i.1, i.2⟩; simp [Nat.cast_sub hpos]
      _ = (S.card : ℝ) * ((S.card : ℝ) - 1) := by simp; ring
  have hsq : (Matrix.l2OpNorm B) ^ 2 ≤ (S.card * (S.card - 1) : ℝ) / 2 := by
    rw [Matrix.l2OpNorm_def]; change ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ _
    have h1 := skew_opNorm_sq_le_half_sum_sq B hB; linarith
  calc Matrix.l2OpNorm B = Real.sqrt ((Matrix.l2OpNorm B) ^ 2) :=
        (Real.sqrt_sq (Matrix.l2OpNorm_nonneg _)).symm
    _ ≤ Real.sqrt ((S.card * (S.card - 1) : ℝ) / 2) := Real.sqrt_le_sqrt hsq

/-- The star graph `K_{1,5}` on `Fin 6` centered at vertex `0`. -/
@[expose] def starGraph0 : SimpleGraph (Fin 6) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

instance : DecidableRel starGraph0.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

/-- Counterexample showing that without the entry bound `|C_{ij}| ≤ 1`, the rank-dependent
submatrix bound fails for irregular six-vertex graphs such as `K_{1,5}` on `S = {0, 1}`. -/
theorem commutator_submatrix_bound_fails_for_irregular :
    let C := matComm (starGraph0.adjMatrix ℝ) (starGraph0ᶜ.adjMatrix ℝ)
    let S : Finset (Fin 6) := {0, 1}
    Matrix.l2OpNorm (C.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) = 4 ∧
      Real.sqrt ((S.card * (S.card - 1) : ℝ) / 2) <
        Matrix.l2OpNorm (C.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) := by
  intro C S
  have hdeg0 : starGraph0.degree 0 = 5 := by decide
  have hdeg1 : starGraph0.degree 1 = 1 := by decide
  have h00 : C 0 0 = 0 := by dsimp only [C]; rw [graph_commutator_apply]; ring
  have h11 : C 1 1 = 0 := by dsimp only [C]; rw [graph_commutator_apply]; ring
  have h01 : C 0 1 = 4 := by dsimp only [C]; rw [graph_commutator_apply, hdeg0, hdeg1]; norm_num
  have h10 : C 1 0 = -4 := by dsimp only [C]; rw [graph_commutator_apply, hdeg0, hdeg1]; norm_num
  let i0 : S := ⟨0, by simp [S]⟩; let i1 : S := ⟨1, by simp [S]⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  have hSuniv : (Finset.univ : Finset S) = {i0, i1} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    exact Finset.mem_insert.mp hx |>.imp id Finset.mem_singleton.mp
  have hnorm_eq : ∀ x : EuclideanSpace ℝ S,
      ‖(C.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)).toEuclideanLin x‖ =
        4 * ‖x‖ :=
    fun x => by
    have hsq :
        ‖(C.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)).toEuclideanLin x‖ ^ 2 =
          (4 * ‖x‖) ^ 2 := by
      rw [toEuclideanLin_norm_sq, mul_pow, euclidean_norm_sq_eq, hSuniv,
        Finset.sum_pair hi01, Finset.sum_pair hi01, Finset.sum_pair hi01, Finset.sum_pair hi01]
      simp only [Matrix.submatrix_apply, i0, i1, h00, h01, h10, h11]; ring
    nlinarith [norm_nonneg
        ((C.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)).toEuclideanLin x),
      norm_nonneg x]
  have hle :
      Matrix.l2OpNorm (C.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) ≤ 4 := by
    rw [Matrix.l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    change
      ‖(C.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)).toEuclideanLin x‖ ≤
        4 * ‖x‖
    exact (hnorm_eq x).le
  have hge :
      4 ≤ Matrix.l2OpNorm (C.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) := by
    let e0 : EuclideanSpace ℝ S := WithLp.toLp 2 fun j => if j = i0 then (1 : ℝ) else 0
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq_eq, hSuniv, Finset.sum_pair hi01]; simp [e0, hi01.symm]
      nlinarith [norm_nonneg e0]
    have hbound := ContinuousLinearMap.le_opNorm
      (C.submatrix (Subtype.val : S → Fin 6)
        (Subtype.val : S → Fin 6)).toEuclideanLin.toContinuousLinearMap e0
    change ‖(C.submatrix (Subtype.val : S → Fin 6)
        (Subtype.val : S → Fin 6)).toEuclideanLin e0‖ ≤
      Matrix.l2OpNorm (C.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) *
        ‖e0‖ at hbound
    rw [hnorm_eq, he0] at hbound
    linarith
  have heq :
      Matrix.l2OpNorm (C.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) = 4 :=
    le_antisymm hle hge
  exact ⟨heq, by rw [heq, show S.card = 2 by decide]; norm_num⟩

/-- Comparison of the Frobenius-based bound `√(m(m-1)/2)` with `ω = √(59/56)`
(`HomLieMSS.tex:320`): for `m = 2` it equals `1 < √(59/56)`, whereas for `3 ≤ m` it exceeds
`√(59/56)`. -/
theorem refined_commutator_gamma_comparison :
    Real.sqrt ((2 * (2 - 1) : ℝ) / 2) = 1 ∧
      Real.sqrt ((2 * (2 - 1) : ℝ) / 2) < Real.sqrt (59 / 56) ∧
      ∀ m : ℕ, 3 ≤ m → Real.sqrt (59 / 56) < Real.sqrt (((m : ℝ) * ((m : ℝ) - 1)) / 2) := by
  refine ⟨by norm_num, Real.sqrt_lt_sqrt (by norm_num) (by norm_num), fun m hm => ?_⟩
  apply Real.sqrt_lt_sqrt (by norm_num)
  have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

/-! ### Graph Subset Norms and Explicit Hom--Lie MSS Bound -/

private lemma submatrix_one_eq {n : ℕ} (S : Finset (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) =
      (1 : Matrix S S ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Schur-test operator norm bound for principal submatrices of an adjacency matrix:
if every vertex of `G` has degree at most `k`, then `‖A_S‖ ≤ min(k, |S| - 1)`. -/
theorem adj_submatrix_opNorm_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (hdeg : ∀ v : Fin n, G.degree v ≤ k) (S : Finset (Fin n)) :
    Matrix.l2OpNorm ((G.adjMatrix ℝ).submatrix (Subtype.val : S → Fin n) (Subtype.val : S →
      Fin n)) ≤
      min (k : ℝ) ((S.card - 1 : ℕ) : ℝ) := by
  set B := (G.adjMatrix ℝ).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)
  set M : ℝ := min (k : ℝ) ((S.card - 1 : ℕ) : ℝ)
  have hM : 0 ≤ M := le_min (Nat.cast_nonneg k) (Nat.cast_nonneg _)
  have hB_nn : ∀ i j : S, 0 ≤ B i j := fun i j => by
    simp only [B, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hB_sq : ∀ i j : S, B i j ^ 2 = B i j := fun i j => by
    simp only [B, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hB_sym : ∀ i j : S, B i j = B j i := fun i j => by
    simp only [B, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hrow : ∀ i : S, ∑ j : S, B i j ≤ M := fun i => by
    refine le_min ?_ ?_
    · have hsub : (Finset.univ.filter fun j : S => G.Adj i.1 j.1).card ≤ G.degree i.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.card_image_of_injective _ Subtype.val_injective]
        refine Finset.card_le_card fun v hv => ?_
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]; exact (Finset.mem_filter.mp hj).2
      have hsum : ∑ j : S, B i j = ((Finset.univ.filter fun j : S => G.Adj i.1 j.1).card : ℝ) := by
        simp [B, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
      rw [hsum]; exact_mod_cast le_trans hsub (hdeg i.1)
    · have hdiag : B i i = 0 := by simp [B, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
      calc ∑ j : S, B i j
          = ∑ j ∈ Finset.univ.erase i, B i j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, zero_add]
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
              simp only [B, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
              split_ifs <;> norm_num
        _ = ((S.card - 1 : ℕ) : ℝ) := by simp
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  change ‖B.toEuclideanLin x‖ ≤ M * ‖x‖
  have hsq : ‖B.toEuclideanLin x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [toEuclideanLin_norm_sq, mul_pow, euclidean_norm_sq_eq]
    calc ∑ i : S, (∑ j : S, B i j * x.ofLp j) ^ 2
        = ∑ i : S, (∑ j : S, B i j * (B i j * x.ofLp j)) ^ 2 :=
            Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ => by
              calc B i j * x.ofLp j = B i j ^ 2 * x.ofLp j := by rw [hB_sq]
                _ = B i j * (B i j * x.ofLp j) := by ring)
      _ ≤ ∑ i : S, (∑ j : S, B i j ^ 2) * (∑ j : S, (B i j * x.ofLp j) ^ 2) :=
            Finset.sum_le_sum fun i _ =>
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B i j)
                (fun j => B i j * x.ofLp j)
      _ = ∑ i : S, (∑ j : S, B i j) * (∑ j : S, B i j * (x.ofLp j) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by
              congr 1
              · exact Finset.sum_congr rfl fun j _ => hB_sq i j
              · exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, hB_sq i j]
      _ ≤ ∑ i : S, M * (∑ j : S, B i j * (x.ofLp j) ^ 2) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i)
              (Finset.sum_nonneg fun j _ => mul_nonneg (hB_nn i j) (sq_nonneg _))
      _ = M * ∑ j : S, (∑ i : S, B i j) * (x.ofLp j) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            exact congrArg (M * ·) (Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul])
      _ ≤ M * ∑ j : S, M * (x.ofLp j) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (by simpa [hB_sym] using hrow j) (sq_nonneg _)) hM
      _ = M ^ 2 * ∑ j : S, (x.ofLp j) ^ 2 := by rw [← Finset.mul_sum]; ring
  nlinarith [norm_nonneg (B.toEuclideanLin x), mul_nonneg hM (norm_nonneg x)]

private lemma homAlphaBound_eq_min (m : ℕ) :
    min (2 : ℝ) ((m - 1 : ℕ) : ℝ) = homAlphaBound m := by
  rw [homAlphaBound_def]
  rcases m with _ | _ | _ | m <;> try (norm_num; done)
  simp only [show 3 ≤ m + 3 by omega, ↓reduceIte]
  exact min_eq_left (by exact_mod_cast (by omega : 2 ≤ m + 3 - 1))

private lemma homBetaBound_eq_min (m : ℕ) :
    min (3 : ℝ) ((m - 1 : ℕ) : ℝ) = homBetaBound m := by
  rw [homBetaBound_def]
  rcases m with _ | _ | _ | _ | m <;> try (norm_num; done)
  simp only [show 4 ≤ m + 4 by omega, ↓reduceIte]
  exact min_eq_left (by exact_mod_cast (by omega : 3 ≤ m + 4 - 1))

/-- Subset norm bounds for the Figure 1 adjacency matrices `A₁` (valency `2`) and `A₂`
(valency `3`). -/
theorem fig_subset_norms (S : Finset (Fin 6)) :
    Matrix.l2OpNorm (figA₁.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) ≤
        homAlphaBound S.card ∧
      Matrix.l2OpNorm (figA₂.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) ≤
        homBetaBound S.card := by
  rw [figA₁_def, figA₂_def, ← homAlphaBound_eq_min, ← homBetaBound_eq_min]
  exact ⟨adj_submatrix_opNorm_le figSrgGraph 2 (by decide) S,
    adj_submatrix_opNorm_le figSrgGraphᶜ 3 (by decide) S⟩

/-- Explicit Hom--Lie MSS subset bound for any pair of graphs on `6` vertices with maximum degrees
at most `2` and `3` respectively. -/
theorem main_homLie_bound_of_deg_le (G₁ G₂ : SimpleGraph (Fin 6))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h1 : ∀ v : Fin 6, G₁.degree v ≤ 2) (h2 : ∀ v : Fin 6, G₂.degree v ≤ 3)
    (S : Finset (Fin 6)) :
    Matrix.l2OpNorm
        ((1 + (1 / 2 : ℝ) • G₁.adjMatrix ℝ + (1 / 4 : ℝ) • G₂.adjMatrix ℝ).submatrix
          (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) ≤
      homLieSubsetBound S.card := by
  have ha :
      Matrix.l2OpNorm
          ((G₁.adjMatrix ℝ).submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) ≤
        homAlphaBound S.card := by
    rw [← homAlphaBound_eq_min]; exact adj_submatrix_opNorm_le G₁ 2 h1 S
  have hb :
      Matrix.l2OpNorm
          ((G₂.adjMatrix ℝ).submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) ≤
        homBetaBound S.card := by
    rw [← homBetaBound_eq_min]; exact adj_submatrix_opNorm_le G₂ 3 h2 S
  rw [Matrix.submatrix_add, Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_smul]
  dsimp only [Pi.add_apply, Pi.smul_apply]
  rw [submatrix_one_eq]
  have htri1 := Matrix.l2OpNorm_add_le
    ((1 : Matrix S S ℝ) +
      (1 / 2 : ℝ) • ((G₁.adjMatrix ℝ).submatrix
        (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)))
    ((1 / 4 : ℝ) • ((G₂.adjMatrix ℝ).submatrix
      (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)))
  have htri2 := Matrix.l2OpNorm_add_le (1 : Matrix S S ℝ)
    ((1 / 2 : ℝ) • ((G₁.adjMatrix ℝ).submatrix
      (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)))
  rw [Matrix.l2OpNorm_smul] at htri1 htri2
  have h1le : Matrix.l2OpNorm (1 : Matrix S S ℝ) ≤ 1 := Matrix.l2OpNorm_one_le
  have ha_nn : 0 ≤ homAlphaBound S.card := by
    rw [← homAlphaBound_eq_min]; exact le_min (by norm_num) (Nat.cast_nonneg _)
  have hb_nn : 0 ≤ homBetaBound S.card := by
    rw [← homBetaBound_eq_min]; exact le_min (by norm_num) (Nat.cast_nonneg _)
  have hnn : 0 ≤ (1 / 8 : ℝ) * homAlphaBound S.card * homBetaBound S.card := by positivity
  rw [homLieSubsetBound_def]
  rw [show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num] at htri2
  rw [show ‖(1 / 4 : ℝ)‖ = 1 / 4 by norm_num] at htri1
  linarith

/-- Explicit Hom--Lie MSS subset bound specialized to the Figure 1 matrices `A₁` and `A₂`. -/
theorem fig_main_homLie_bound (S : Finset (Fin 6)) :
    Matrix.l2OpNorm
        ((1 + (1 / 2 : ℝ) • figA₁ + (1 / 4 : ℝ) • figA₂).submatrix
          (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) ≤
      homLieSubsetBound S.card := by
  rw [figA₁_def, figA₂_def]
  exact main_homLie_bound_of_deg_le figSrgGraph figSrgGraphᶜ (by decide) (by decide) S

/-- Exact rational values of the Hom--Lie subset bound for subset sizes `1` through `6`. -/
theorem homLieSubsetBound_eval :
    homLieSubsetBound 1 = 1 ∧ homLieSubsetBound 2 = 15 / 8 ∧ homLieSubsetBound 3 = 3 ∧
      homLieSubsetBound 4 = 7 / 2 ∧ homLieSubsetBound 5 = 7 / 2 ∧ homLieSubsetBound 6 = 7 / 2 := by
  simp only [homLieSubsetBound_def, homAlphaBound_def, homBetaBound_def]
  norm_num

/-! ### Comparison with the Universal MSS Bound -/

/-- Exact rational values of the Hom--Lie partition bound for `1` through `6` parts. -/
theorem homLiePartitionBound_eval :
    homLiePartitionBound 1 = 7 / 2 ∧ homLiePartitionBound 2 = 3 ∧
      homLiePartitionBound 3 = 15 / 8 ∧ homLiePartitionBound 4 = 15 / 8 ∧
      homLiePartitionBound 5 = 15 / 8 ∧ homLiePartitionBound 6 = 1 := by
  simp only [homLiePartitionBound_def, worstSubsetSize_def, homLieSubsetBound_def,
    homAlphaBound_def, homBetaBound_def]
  norm_num

/-- For `6`-partitions, the Hom--Lie bound (`1`) strictly beats the universal MSS bound. -/
theorem homLiePartitionBound_lt_universalMssBound_six :
    homLiePartitionBound 6 < universalMssBound 6 := by
  rw [homLiePartitionBound_eval.2.2.2.2.2, universalMssBound_def]
  have h1 : (2 / 5 : ℝ) < Real.sqrt (1 / (6 : ℕ)) := by
    calc (2 / 5 : ℝ) = Real.sqrt ((2 / 5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (1 / (6 : ℕ)) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : (7 / 10 : ℝ) < 1 / Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 < 10 / 7 := by
      calc Real.sqrt 2 < Real.sqrt ((10 / 7 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 10 / 7 := Real.sqrt_sq (by norm_num)
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  nlinarith

/-- For `r ∈ {1, 2, 3, 4, 5}`, the universal MSS bound is strictly tighter than the Hom--Lie
partition bound. -/
theorem universalMssBound_lt_homLiePartitionBound_of_le_five (r : ℕ) (h1 : 1 ≤ r) (h5 : r ≤ 5) :
    universalMssBound r < homLiePartitionBound r := by
  have hs2 : 1 / Real.sqrt 2 < 3 / 4 := by
    have hgt : (4 / 3 : ℝ) < Real.sqrt 2 := by
      calc (4 / 3 : ℝ) = Real.sqrt ((4 / 3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  have hinv_nn : 0 ≤ 1 / Real.sqrt 2 := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have h35 : ∀ k : ℕ, 3 ≤ k → Real.sqrt (1 / (k : ℝ)) < 3 / 5 := fun k hk => by
    have hlt : 1 / (k : ℝ) < (3 / 5 : ℝ) ^ 2 := by
      have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_lt_iff₀ (by linarith)]; linarith
    calc Real.sqrt (1 / (k : ℝ)) < Real.sqrt ((3 / 5 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hlt
      _ = 3 / 5 := Real.sqrt_sq (by norm_num)
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [homLiePartitionBound_eval.1, universalMssBound_def,
      show Real.sqrt (1 / ((1 : ℕ) : ℝ)) = 1 by norm_num]; nlinarith
  · rw [homLiePartitionBound_eval.2.1, universalMssBound_def,
      show Real.sqrt (1 / ((2 : ℕ) : ℝ)) = 1 / Real.sqrt 2 by simp]
    have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  · rw [homLiePartitionBound_eval.2.2.1, universalMssBound_def]
    nlinarith [h35 3 (by omega), Real.sqrt_nonneg (1 / ((3 : ℕ) : ℝ))]
  · rw [homLiePartitionBound_eval.2.2.2.1, universalMssBound_def]
    nlinarith [h35 4 (by omega), Real.sqrt_nonneg (1 / ((4 : ℕ) : ℝ))]
  · rw [homLiePartitionBound_eval.2.2.2.2.1, universalMssBound_def]
    nlinarith [h35 5 (by omega), Real.sqrt_nonneg (1 / ((5 : ℕ) : ℝ))]

/-- Any unit-diagonal `6 × 6` real matrix has principal submatrix operator norm `1` on every
singleton subset `S`, achieving the `r = 6` Hom--Lie bound. -/
theorem singleton_gram_opNorm_eq_one (G : Matrix (Fin 6) (Fin 6) ℝ) (hdiag : ∀ i : Fin 6, G i i = 1)
    (S : Finset (Fin 6)) (hS : S.card = 1) :
    Matrix.l2OpNorm (G.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) = 1 ∧
      Matrix.l2OpNorm (G.submatrix (Subtype.val : S → Fin 6) (Subtype.val : S → Fin 6)) ≤
        homLiePartitionBound 6 := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
  have hsub :
      G.submatrix (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)
          (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6) =
        (1 : Matrix ({a} : Finset (Fin 6)) ({a} : Finset (Fin 6)) ℝ) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Finset.mem_singleton] at hi hj; subst i; subst j; simp [Matrix.submatrix_apply, hdiag]
  have hle :
      Matrix.l2OpNorm
          (G.submatrix (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)
            (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)) ≤
        1 := by
    rw [hsub]; exact Matrix.l2OpNorm_one_le
  have hge :
      1 ≤
        Matrix.l2OpNorm
          (G.submatrix (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)
            (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)) := by
    let e : EuclideanSpace ℝ ({a} : Finset (Fin 6)) := WithLp.toLp 2 fun _ => (1 : ℝ)
    have he : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by rw [euclidean_norm_sq_eq]; simp [e]
      nlinarith [norm_nonneg e]
    have h1 :
        (G.submatrix (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)
            (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)).toEuclideanLin e = e := by
      ext i; rw [hsub, toEuclideanLin_ofLp_apply]
      have huniv : (Finset.univ : Finset ({a} : Finset (Fin 6))) = {i} := by
        ext j; simp [Subtype.ext_iff, Finset.mem_singleton.mp j.2, Finset.mem_singleton.mp i.2]
      rw [huniv]; simp [Matrix.one_apply]
    have hbound := ContinuousLinearMap.le_opNorm
      (G.submatrix (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)
        (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)).toEuclideanLin.toContinuousLinearMap e
    change ‖(G.submatrix (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)
        (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)).toEuclideanLin e‖ ≤
      Matrix.l2OpNorm (G.submatrix (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)
        (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)) * ‖e‖ at hbound
    rw [h1, he, mul_one] at hbound
    exact hbound
  have heq :
      Matrix.l2OpNorm
          (G.submatrix (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)
            (Subtype.val : ({a} : Finset (Fin 6)) → Fin 6)) =
        1 :=
    le_antisymm hle hge
  exact ⟨heq, by rw [heq, homLiePartitionBound_eval.2.2.2.2.2]⟩

/-- For a `(6, 3)` biangular tight frame, each frame vector has squared norm `1`, its
Parseval-scaled vector `v_j = (1 / √2) • Φ_j` has squared norm `1 / 2`, and the singleton
principal submatrix of the real Gram matrix has operator norm `1`. -/
theorem biangularRealGram63_singleton_norm (Φ : BiangularRealGram63) [DecidableRel Φ.graph₁.Adj]
    (j : Fin 6) :
    ‖Φ.frame j‖ ^ 2 = 1 ∧ ‖((1 / Real.sqrt 2 : ℝ) • Φ.frame j)‖ ^ 2 = 1 / 2 ∧
      Matrix.l2OpNorm
          (Φ.realGram.submatrix (Subtype.val : ({j} : Finset (Fin 6)) → Fin 6)
            (Subtype.val : ({j} : Finset (Fin 6)) → Fin 6)) = 1 := by
  have h1 : ‖Φ.frame j‖ ^ 2 = 1 := by rw [Φ.isUnitNorm j, one_pow]
  have h2 : ‖((1 / Real.sqrt 2 : ℝ) • Φ.frame j)‖ ^ 2 = 1 / 2 := by
    rw [norm_smul, Φ.isUnitNorm j, mul_one, Real.norm_of_nonneg (by positivity),
      div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hdiag : ∀ i : Fin 6, Φ.realGram i i = 1 := fun i => by
    simp [BiangularRealGram63.realGram_def, BiangularRealGram63.adjMat₁_def,
      BiangularRealGram63.adjMat₂_def, SimpleGraph.adjMatrix_apply]
  exact ⟨h1, h2, (singleton_gram_opNorm_eq_one Φ.realGram hdiag {j} (Finset.card_singleton j)).1⟩

end Papers.arxiv_2609_00215
end
end
