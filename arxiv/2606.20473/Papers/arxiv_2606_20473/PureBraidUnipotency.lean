module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20473.BraidFlipFunctor

import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coisotropic Star Subspaces, Diagonal Gauge Equivalence, and Pure Braid Unipotency

This module establishes the structural linear algebra behind Section 2.4 (`main-en.tex` L484--496),
Section 3 (`main-en.tex` L501), and Appendix B (`main-en.tex` L600--959) of `arXiv:2606.20473`:

1. **Unipotent determinant identity (`det_one_add_of_sq_eq_zero`)**: over any field $K$, if
   $N^2 = 0$, then $\det(1 + N) = 1$.
2. **Invariant quadratic pairing and vertex star vectors (`triEdgeProd`, `starCoeff`,
   `quadPairing_rationalSingleFlipOp`, `rationalSingleFlipOp_starAmb`)**: every flip operator
   preserves the weighted quadratic pairing $\sum_{t \in H} f(t) \Delta_\zeta(t)^{-1} g(t)$ and
   transports vertex star vectors $u_{H, v}$ equivariantly.
3. **Coisotropy and degree-2 unipotency (`closedHom_rational_unipotent`)**:
   every pair of closed flip loops $g_1, g_2 : \langle H \rangle \longrightarrow \langle H \rangle$
   at any relabeling of `stdBaseFlipTriangulation n` satisfies $(M_1 - 1)(M_2 - 1) = 0$,
   $(M_1 - 1)^2 = 0$, $\det M_1 = 1$, $M_1 M_2 = M_2 M_1$, and (in characteristic $0$)
   $M_1 k k = 1$ for all $k$.
4. **Diagonal gauge equivalence (`orthogFlipMatrix_eq_gauge_conj`, `closedWord_orthog_unipotent`)**:
   `orthogFlipMatrix` is conjugate to `rationalFlipMatrix` via the diagonal matrix of triangle
   weights `cSqrtRat (triEdgeProd ζ t)`, transferring unipotency, unit determinant, unit main
   diagonal, skew-symmetry $(M - 1)^{\mathsf{T}} = -(M - 1)$, and commutativity to
   `orthogRepFunctor` and `colBraidOrthogRep`.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory EuclideanGeometry Matrix

/-! ### 1. Determinant of Degree-2 Unipotent Matrices over Any Field -/

/-- Over any field `K`, a matrix `1 + N` with `N * N = 0` has determinant `1`. -/
theorem det_one_add_of_sq_eq_zero {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (N : Matrix m m K) (hN : N * N = 0) :
    (1 + N).det = 1 := by
  let Nc : Matrix m m (Polynomial K) := (Polynomial.C : K →+* Polynomial K).mapMatrix N
  have hNc : Nc * Nc = 0 := by
    dsimp only [Nc]
    rw [← map_mul, hN, map_zero]
  let Xm : Matrix m m (Polynomial K) := Matrix.diagonal (fun _ ↦ Polynomial.X)
  have hcomm : Xm * Nc = Nc * Xm := by
    ext i j
    simp [Xm, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hXN_sq : (Xm * Nc) * (Xm * Nc) = 0 := by
    calc (Xm * Nc) * (Xm * Nc)
      _ = Xm * (Nc * Xm) * Nc := by simp only [Matrix.mul_assoc]
      _ = Xm * (Xm * Nc) * Nc := by rw [← hcomm]
      _ = (Xm * Xm) * (Nc * Nc) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hNc, Matrix.mul_zero]
  let P : Matrix m m (Polynomial K) := 1 + Xm * Nc
  let Q : Matrix m m (Polynomial K) := 1 - Xm * Nc
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [mul_sub, add_mul, add_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul,
      sub_add_eq_sub_sub, hXN_sq, sub_zero, add_sub_cancel_right]
  have hdet_mul : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have hunit : IsUnit P.det := isUnit_iff_exists_inv.mpr ⟨Q.det, hdet_mul⟩
  obtain ⟨r, _, hr_eq⟩ := Polynomial.isUnit_iff.mp hunit
  have hev0 := (Polynomial.evalRingHom (0 : K)).map_det P
  have hP0 : (Polynomial.evalRingHom (0 : K)).mapMatrix P = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [P, Xm, Nc, hij, Matrix.one_apply]
  rw [hP0, Matrix.det_one, ← hr_eq, Polynomial.coe_evalRingHom, Polynomial.eval_C] at hev0
  have hev1 := (Polynomial.evalRingHom (1 : K)).map_det P
  have hP1 : (Polynomial.evalRingHom (1 : K)).mapMatrix P = 1 + N := by
    ext i j
    by_cases hij : i = j <;> simp [P, Xm, Nc, hij]
  rw [hP1, ← hr_eq, hev0, Polynomial.coe_evalRingHom, Polynomial.eval_C] at hev1
  exact hev1.symm

/-! ### 2. Triangle Edge Product, Vertex Star Coefficients, and Rational Flip Invariance -/

/-- Cyclic product $(\zeta_b - \zeta_a)(\zeta_c - \zeta_b)(\zeta_a - \zeta_c)$ of directed edge
differences around an `OrientedTriangle`. -/
@[expose] def triEdgeProd {m : ℕ} {R : Type*} [CommRing R] (ζ : Fin m → R)
    (t : OrientedTriangle (Fin m)) : R :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ t.hasDirectedEdge p.1 p.2), (ζ p.2 - ζ p.1)

theorem triEdgeProd_mk {m : ℕ} {R : Type*} [CommRing R] (ζ : Fin m → R)
    (a b c : Fin m) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    triEdgeProd ζ (OrientedTriangle.mk a b c hab hbc hca) =
      (ζ b - ζ a) * (ζ c - ζ b) * (ζ a - ζ c) := by
  unfold triEdgeProd
  have hfilt : Finset.univ.filter (fun p : Fin m × Fin m ↦
      (OrientedTriangle.mk a b c hab hbc hca).hasDirectedEdge p.1 p.2) =
      {(a, b), (b, c), (c, a)} := by
    ext ⟨x, y⟩
    simp [OrientedTriangle.hasDirectedEdge_mk]
  rw [hfilt, Finset.prod_insert (by simp [hab, hca.symm]),
    Finset.prod_insert (by simp [hbc]), Finset.prod_singleton, mul_assoc]

theorem triEdgeProd_ne_zero {m : ℕ} {K : Type*} [Field K] {ζ : Fin m → K}
    (hζ : Function.Injective ζ) (t : OrientedTriangle (Fin m)) :
    triEdgeProd ζ t ≠ 0 := by
  obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := t.exists_mk
  rw [triEdgeProd_mk]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hζ.ne hab.symm))
    (sub_ne_zero.mpr (hζ.ne hbc.symm))) (sub_ne_zero.mpr (hζ.ne hca.symm))

/-- Opposite-edge difference $\zeta_y - \zeta_x$ of `t` across vertex `v` when `t = (v, x, y)` in
counterclockwise order, and `0` if `v` is not a vertex of `t`. -/
@[expose] def starCoeff {m : ℕ} {R : Type*} [Ring R] (ζ : Fin m → R) (v : Fin m)
    (t : OrientedTriangle (Fin m)) : R :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦
    t.hasDirectedEdge v p.1 ∧ t.hasDirectedEdge p.1 p.2), (ζ p.2 - ζ p.1)

private lemma starCoeff_mk_first {m : ℕ} {R : Type*} [Ring R] (ζ : Fin m → R)
    (a b c : Fin m) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    starCoeff ζ a (OrientedTriangle.mk a b c hab hbc hca) = ζ c - ζ b := by
  unfold starCoeff
  have hfilt : Finset.univ.filter (fun p : Fin m × Fin m ↦
      (OrientedTriangle.mk a b c hab hbc hca).hasDirectedEdge a p.1 ∧
      (OrientedTriangle.mk a b c hab hbc hca).hasDirectedEdge p.1 p.2) = {(b, c)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      OrientedTriangle.hasDirectedEdge_mk]
    constructor
    · rintro ⟨⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩, ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩⟩
      · exact absurd h' hab.symm
      · exact ⟨rfl, rfl⟩
      · exact absurd h' hbc
      · exact absurd h hab
      · exact absurd h hab
      · exact absurd h hab
      · exact absurd h hca.symm
      · exact absurd h hca.symm
      · exact absurd h hca.symm
    · rintro ⟨rfl, rfl⟩
      simp
  rw [hfilt, Finset.sum_singleton]

theorem starCoeff_mk {m : ℕ} {R : Type*} [Ring R] (ζ : Fin m → R) (v a b c : Fin m)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    starCoeff ζ v (OrientedTriangle.mk a b c hab hbc hca) =
      if v = a then ζ c - ζ b
      else if v = b then ζ a - ζ c
      else if v = c then ζ b - ζ a
      else 0 := by
  split_ifs with hva hvb hvc
  · subst hva; exact starCoeff_mk_first ζ v b c hab hbc hca
  · subst hvb
    rw [OrientedTriangle.mk_cyclic a v c hab hbc hca]
    exact starCoeff_mk_first ζ v c a hbc hca hab
  · subst hvc
    rw [← OrientedTriangle.mk_cyclic v a b hca hab hbc]
    exact starCoeff_mk_first ζ v a b hca hab hbc
  · unfold starCoeff
    apply Finset.sum_eq_zero
    intro ⟨x, y⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      OrientedTriangle.hasDirectedEdge_mk] at hmem
    rcases hmem.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact absurd rfl hva
    · exact absurd rfl hvb
    · exact absurd rfl hvc

/-- Weighted symmetric bilinear pairing $\sum_{t \in H} f(t) \Delta_\zeta(t)^{-1} g(t)$ on ambient
triangle functions. -/
@[expose] noncomputable def quadPairing {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (H : FlipTriangulation n outer) (ζ : Fin (n + 3) → K)
    (f g : OrientedTriangle (Fin (n + 3)) → K) : K :=
  ∑ t ∈ H.tri.tris, f t * (triEdgeProd ζ t)⁻¹ * g t

/-- Ambient vertex star vector supported on `H.tri.tris`. -/
@[expose] def starAmb {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {R : Type*} [Ring R]
    (H : FlipTriangulation n outer) (ζ : Fin (n + 3) → R) (v : Fin (n + 3)) :
    OrientedTriangle (Fin (n + 3)) → R :=
  fun t ↦ if t ∈ H.tri.tris then starCoeff ζ v t else 0

/-- Every single-flip operator `rationalSingleFlipOp` is an isometry of `quadPairing`. -/
theorem quadPairing_rationalSingleFlipOp {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*}
    [Field K] (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂)
    (f g : OrientedTriangle (Fin (n + 3)) → K) :
    quadPairing H₂ ζ (rationalSingleFlipOp ζ h f) (rationalSingleFlipOp ζ h g) =
      quadPairing H₁ ζ f g := by
  obtain ⟨u, v, w, z, hp⟩ := id h
  have hvz_not1 : s(v, z) ∉ H₁.tri.edges := isFlipPair_notMem_edges_and_tris hp
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨huv, hvw, hwu, hwz, hzu, hvz, -, ht1, ht2, ht1', ht2', hrest⟩
  rw [rationalSingleFlipOp_eq_quad ζ hζ h hp huv hvw hwu hwz hzu hvz]
  let t1 := OrientedTriangle.mk u v w huv hvw hwu
  let t2 := OrientedTriangle.mk u w z hwu.symm hwz hzu
  let t1' := OrientedTriangle.mk u v z huv hvz hzu
  let t2' := OrientedTriangle.mk v w z hvw hwz hvz.symm
  obtain ⟨hne12, _, _, _, _, hne12'⟩ := quad_four_tris_distinct u v w z huv hvw hwu hwz hzu hvz
  let R_set := (H₁.tri.tris.erase t1).erase t2
  have hH₁_eq : H₁.tri.tris = insert t1 (insert t2 R_set) := by
    have ht2_er : t2 ∈ H₁.tri.tris.erase t1 := Finset.mem_erase.mpr ⟨hne12.symm, ht2⟩
    rw [Finset.insert_erase ht2_er, Finset.insert_erase ht1]
  have hH₂_eq : H₂.tri.tris = insert t1' (insert t2' R_set) := by
    dsimp only [R_set]
    rw [hrest]
    have ht2'_er : t2' ∈ H₂.tri.tris.erase t1' := Finset.mem_erase.mpr ⟨hne12'.symm, ht2'⟩
    rw [Finset.insert_erase ht2'_er, Finset.insert_erase ht1']
  have ht1_not : t1 ∉ insert t2 R_set := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hmR
    · exact hne12 heq
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmR).2).1 rfl
  have ht2_notR : t2 ∉ R_set := fun hmR ↦ (Finset.mem_erase.mp hmR).1 rfl
  have ht1'_not : t1' ∉ insert t2' R_set := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hmR
    · exact hne12' heq
    · dsimp only [R_set, t1, t2] at hmR
      rw [hrest] at hmR
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmR).2).1 rfl
  have ht2'_notR : t2' ∉ R_set := fun hmR ↦ by
    dsimp only [R_set, t1, t2] at hmR
    rw [hrest] at hmR
    exact (Finset.mem_erase.mp hmR).1 rfl
  unfold quadPairing
  rw [hH₁_eq, hH₂_eq, Finset.sum_insert ht1'_not, Finset.sum_insert ht2'_notR,
    Finset.sum_insert ht1_not, Finset.sum_insert ht2_notR]
  let Q := rationalQuadOp ζ u v w z huv hvw hwu hwz hzu hvz
  have hR_sum : ∑ t ∈ R_set, Q f t * (triEdgeProd ζ t)⁻¹ * Q g t =
      ∑ t ∈ R_set, f t * (triEdgeProd ζ t)⁻¹ * g t := by
    refine Finset.sum_congr rfl fun t htR ↦ ?_
    have ht_in1 : t ∈ H₁.tri.tris := Finset.erase_subset _ _ (Finset.erase_subset _ _ htR)
    have hne_t2 : t ≠ t2 := (Finset.mem_erase.mp htR).1
    have hne_t1 : t ≠ t1 := (Finset.mem_erase.mp (Finset.mem_erase.mp htR).2).1
    have hne_t1' : t ≠ t1' := fun heq ↦
      hvz_not1 (H₁.tri.tri_edges_subset _ (heq ▸ ht_in1) (by simp [t1']))
    have hne_t2' : t ≠ t2' := fun heq ↦
      hvz_not1 (H₁.tri.tri_edges_subset _ (heq ▸ ht_in1) (by simp [t2']))
    dsimp only [Q, rationalQuadOp_apply]
    simp [t1, t2, t1', t2', hne_t1, hne_t2, hne_t1', hne_t2']
  rw [show rationalQuadOp ζ u v w z huv hvw hwu hwz hzu hvz = Q from rfl, hR_sum,
    ← add_assoc, ← add_assoc]
  congr 1
  have hq1 : ∀ φ : OrientedTriangle (Fin (n + 3)) → K,
      Q φ t1' = ((ζ u - ζ z) / (ζ u - ζ w)) * φ t1 + ((ζ u - ζ v) / (ζ u - ζ w)) * φ t2 := by
    intro φ; dsimp only [Q, rationalQuadOp_apply, t1, t2, t1', t2']
    simp
  have hq2 : ∀ φ : OrientedTriangle (Fin (n + 3)) → K,
      Q φ t2' = ((ζ z - ζ w) / (ζ u - ζ w)) * φ t1 + ((ζ v - ζ w) / (ζ u - ζ w)) * φ t2 := by
    intro φ; dsimp only [Q, rationalQuadOp_apply, t1, t2, t1', t2']
    simp [hne12'.symm]
  rw [hq1 f, hq1 g, hq2 f, hq2 g]
  dsimp only [t1, t2, t1', t2']
  rw [triEdgeProd_mk, triEdgeProd_mk, triEdgeProd_mk, triEdgeProd_mk]
  have d_uv : ζ v - ζ u ≠ 0 := sub_ne_zero.mpr (hζ.ne huv.symm)
  have d_vw : ζ w - ζ v ≠ 0 := sub_ne_zero.mpr (hζ.ne hvw.symm)
  have d_uw : ζ u - ζ w ≠ 0 := sub_ne_zero.mpr (hζ.ne hwu.symm)
  have d_wu : ζ w - ζ u ≠ 0 := sub_ne_zero.mpr (hζ.ne hwu)
  have d_wz : ζ z - ζ w ≠ 0 := sub_ne_zero.mpr (hζ.ne hwz.symm)
  have d_zu : ζ u - ζ z ≠ 0 := sub_ne_zero.mpr (hζ.ne hzu.symm)
  have d_vz : ζ z - ζ v ≠ 0 := sub_ne_zero.mpr (hζ.ne hvz.symm)
  have d_zv : ζ v - ζ z ≠ 0 := sub_ne_zero.mpr (hζ.ne hvz)
  field_simp
  ring

/-- Every single-flip operator transports `starAmb H₁ ζ x` to `starAmb H₂ ζ x`. -/
theorem rationalSingleFlipOp_starAmb {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*}
    [Field K] (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) (x : Fin (n + 3)) :
    rationalSingleFlipOp ζ h (starAmb H₁ ζ x) = starAmb H₂ ζ x := by
  obtain ⟨u, v, w, z, hp⟩ := id h
  have huw_not2 : s(w, u) ∉ H₂.tri.edges := isFlipPair_notMem_edges_and_tris hp.symm
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨huv, hvw, hwu, hwz, hzu, hvz, -, ht1, ht2, ht1', ht2', hrest⟩
  rw [rationalSingleFlipOp_eq_quad ζ hζ h hp huv hvw hwu hwz hzu hvz]
  ext t
  let t1 := OrientedTriangle.mk u v w huv hvw hwu
  let t2 := OrientedTriangle.mk u w z hwu.symm hwz hzu
  let t1' := OrientedTriangle.mk u v z huv hvz hzu
  let t2' := OrientedTriangle.mk v w z hvw hwz hvz.symm
  obtain ⟨_, _, _, _, _, hne12'⟩ := quad_four_tris_distinct u v w z huv hvw hwu hwz hzu hvz
  have duw : ζ u - ζ w ≠ 0 := sub_ne_zero.mpr (hζ.ne hwu.symm)
  have hvu : v ≠ u := huv.symm
  have hwv : w ≠ v := hvw.symm
  have huw : u ≠ w := hwu.symm
  have hzw : z ≠ w := hwz.symm
  have huz : u ≠ z := hzu.symm
  have hzv : z ≠ v := hvz.symm
  dsimp only [rationalQuadOp_apply]
  by_cases hc1' : t = t1'
  · subst hc1'
    dsimp only [t1']
    simp only [↓reduceIte, starAmb, ht1, ht2, ht1']
    rw [starCoeff_mk, starCoeff_mk, starCoeff_mk]
    by_cases hxu : x = u
    · subst hxu; split_ifs <;> first | contradiction | (field_simp; ring)
    · by_cases hxv : x = v
      · subst hxv; split_ifs <;> first | contradiction | (field_simp; ring)
      · by_cases hxw : x = w
        · subst hxw; split_ifs <;> first | contradiction | (field_simp; ring)
        · by_cases hxz : x = z
          · subst hxz; split_ifs <;> first | contradiction | (field_simp; ring)
          · split_ifs; ring
  · by_cases hc2' : t = t2'
    · subst hc2'
      dsimp only [t2']
      simp only [hne12'.symm, ↓reduceIte, starAmb, ht1, ht2, ht2']
      rw [starCoeff_mk, starCoeff_mk, starCoeff_mk]
      by_cases hxu : x = u
      · subst hxu; split_ifs <;> first | contradiction | (field_simp; ring)
      · by_cases hxv : x = v
        · subst hxv; split_ifs <;> first | contradiction | (field_simp; ring)
        · by_cases hxw : x = w
          · subst hxw; split_ifs <;> first | contradiction | (field_simp; ring)
          · by_cases hxz : x = z
            · subst hxz; split_ifs <;> first | contradiction | (field_simp; ring)
            · split_ifs; ring
    · have hc1'' : t ≠ OrientedTriangle.mk u v z huv hvz hzu := hc1'
      have hc2'' : t ≠ OrientedTriangle.mk v w z hvw hwz hvz.symm := hc2'
      simp only [hc1'', hc2'', ↓reduceIte]
      by_cases hor : t = OrientedTriangle.mk u v w huv hvw hwu ∨
          t = OrientedTriangle.mk u w z hwu.symm hwz hzu
      · simp only [hor, ↓reduceIte, starAmb]
        have ht_not2 : t ∉ H₂.tri.tris := by
          intro hm2
          rcases hor with rfl | rfl
          · exact huw_not2 (H₂.tri.tri_edges_subset _ hm2 (by simp))
          · exact huw_not2 (H₂.tri.tri_edges_subset _ hm2
              (Sym2.eq_swap ▸ (by simp : s(u, w) ∈
                (OrientedTriangle.mk u w z hwu.symm hwz hzu).edges)))
        simp [ht_not2]
      · simp only [hor, ↓reduceIte, starAmb]
        rw [not_or] at hor
        have hmem_iff : t ∈ H₁.tri.tris ↔ t ∈ H₂.tri.tris := by
          have hm := Finset.ext_iff.mp hrest t
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hm
          exact ⟨fun h1 ↦ (hm.mp ⟨hor.2, hor.1, h1⟩).2.2,
            fun h2 ↦ (hm.mpr ⟨hc2'', hc1'', h2⟩).2.2⟩
        simp [hmem_iff]

/-! ### 3. Word-Level Ambient Operator and Coisotropy on `stdBaseFlipTriangulation n` -/

/-- Ambient `K`-linear operator along a `FlipWord`. -/
@[expose] noncomputable def evalRatAmbientWord {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K) :
    ∀ {H₁ H₂ : FlipTriangulation n outer},
      FlipWord H₁ H₂ → ((OrientedTriangle (Fin (n + 3)) → K) →ₗ[K]
        (OrientedTriangle (Fin (n + 3)) → K))
  | _, _, .nil _ => LinearMap.id
  | _, _, .cons h w => (evalRatAmbientWord ζ w).comp (rationalSingleFlipOp ζ h)

theorem evalRatAmbientWord_nil {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K) (H : FlipTriangulation n outer) :
    evalRatAmbientWord ζ (.nil H) = LinearMap.id := rfl

theorem evalRatAmbientWord_cons {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K)
    {H₁ H₂ H₃ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) (w : FlipWord H₂ H₃) :
    evalRatAmbientWord ζ (.cons h w) =
      (evalRatAmbientWord ζ w).comp (rationalSingleFlipOp ζ h) := rfl

theorem evalRatAmbientWord_supp {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂)
    (f : OrientedTriangle (Fin (n + 3)) → K) (hf : ∀ t ∉ H₁.tri.tris, f t = 0) :
    ∀ t ∉ H₂.tri.tris, evalRatAmbientWord ζ w f t = 0 := by
  induction w generalizing f with
  | nil _ => exact hf
  | cons h rest ih =>
    exact ih _ (rationalSingleFlipOp_supp ζ hζ h f hf)

theorem rationalWordMatrixProduct_eq_matOfAmbientOp {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) :
    rationalWordMatrixProduct ζ w = matOfAmbientOp H₁ H₂ (evalRatAmbientWord ζ w) := by
  induction w with
  | nil H =>
    change (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) = matOfAmbientOp H H LinearMap.id
    exact (matOfAmbientOp_id_of_eq_on H LinearMap.id fun _ _ _ _ ↦ rfl).symm
  | cons h rest ih =>
    change rationalWordMatrixProduct ζ rest * rationalFlipMatrix ζ h = _
    rw [ih, rationalFlipMatrix_def,
      matOfAmbientOp_comp _ _ _ _ _ (rationalSingleFlipOp_supp ζ hζ h)]
    rfl

theorem quadPairing_evalRatAmbientWord {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*}
    [Field K] (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂)
    (f g : OrientedTriangle (Fin (n + 3)) → K) :
    quadPairing H₂ ζ (evalRatAmbientWord ζ w f) (evalRatAmbientWord ζ w g) =
      quadPairing H₁ ζ f g := by
  induction w generalizing f g with
  | nil _ => rfl
  | cons h rest ih =>
    dsimp only [evalRatAmbientWord, LinearMap.comp_apply]
    rw [ih, quadPairing_rationalSingleFlipOp ζ hζ h]

theorem evalRatAmbientWord_starAmb {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) (x : Fin (n + 3)) :
    evalRatAmbientWord ζ w (starAmb H₁ ζ x) = starAmb H₂ ζ x := by
  induction w with
  | nil _ => rfl
  | cons h rest ih =>
    dsimp only [evalRatAmbientWord, LinearMap.comp_apply]
    rw [rationalSingleFlipOp_starAmb ζ hζ h x, ih]

theorem evalRatAmbientWord_reverse_comp {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*}
    [Field K] (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂)
    (f : OrientedTriangle (Fin (n + 3)) → K) (hf : ∀ t ∉ H₁.tri.tris, f t = 0) :
    ∀ t ∈ H₁.tri.tris, evalRatAmbientWord ζ w.reverse (evalRatAmbientWord ζ w f) t = f t := by
  have hmat : matOfAmbientOp H₁ H₁ ((evalRatAmbientWord ζ w.reverse).comp
      (evalRatAmbientWord ζ w)) = 1 := by
    rw [← matOfAmbientOp_comp H₁ H₂ H₁ _ _ (evalRatAmbientWord_supp ζ hζ w),
      ← rationalWordMatrixProduct_eq_matOfAmbientOp ζ hζ w,
      ← rationalWordMatrixProduct_eq_matOfAmbientOp ζ hζ w.reverse,
      ← rationalFieldRepFunctor_ofWord_val ζ hζ w,
      ← rationalFieldRepFunctor_ofWord_val ζ hζ w.reverse]
    change ((rationalFieldRepFunctor ζ hζ).map (AbstractFlipGroupoid.ofWord w) ≫
      (rationalFieldRepFunctor ζ hζ).map (AbstractFlipGroupoid.ofWord w.reverse)).val = 1
    rw [← CategoryTheory.Functor.map_comp, ← AbstractFlipGroupoid.ofWord_append]
    have hinv : AbstractFlipGroupoid.ofWord (w.append w.reverse) =
        𝟙 (⟨H₁⟩ : AbstractFlipGroupoid n outer) :=
      Quotient.sound (FlipWordRel.append_reverse w)
    rw [hinv, CategoryTheory.Functor.map_id]
    rfl
  intro t ht
  have hf_decomp : f = ∑ k : Fin (2 * n + 1), f (triBasisEquiv H₁ k).1 •
      triBasisInd K (triBasisEquiv H₁ k).1 := by
    ext s
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, triBasisInd_def, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hs : s ∈ H₁.tri.tris
    · let k₀ := (triBasisEquiv H₁).symm ⟨s, hs⟩
      have hk₀ : (triBasisEquiv H₁ k₀).1 = s :=
        congrArg Subtype.val ((triBasisEquiv H₁).apply_symm_apply ⟨s, hs⟩)
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne
        have hne_s : s ≠ (triBasisEquiv H₁ k).1 := fun h ↦
          hne ((triBasisEquiv H₁).injective (Subtype.ext (h.symm.trans hk₀.symm)))
        simp [hne_s]
      · intro habs; exact absurd (Finset.mem_univ k₀) habs
    · rw [hf s hs, eq_comm]
      exact Finset.sum_eq_zero fun k _ ↦
        ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ (triBasisEquiv H₁ k).2) hs
  let r₀ := (triBasisEquiv H₁).symm ⟨t, ht⟩
  have hr₀ : (triBasisEquiv H₁ r₀).1 = t :=
    congrArg Subtype.val ((triBasisEquiv H₁).apply_symm_apply ⟨t, ht⟩)
  change ((evalRatAmbientWord ζ w.reverse).comp (evalRatAmbientWord ζ w)) f t = f t
  conv_lhs => rw [hf_decomp, map_sum]
  rw [Finset.sum_apply, ← hr₀]
  rw [Finset.sum_eq_single r₀]
  · rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    have h1 := congrFun (congrFun hmat r₀) r₀
    simp only [matOfAmbientOp_def, Matrix.one_apply_eq] at h1
    rw [h1, mul_one]
  · intro c _ hne
    rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    have h0 := congrFun (congrFun hmat r₀) c
    simp only [matOfAmbientOp_def, Matrix.one_apply, hne.symm, ↓reduceIte] at h0
    rw [h0, mul_zero]
  · intro habs; exact absurd (Finset.mem_univ r₀) habs

/-- Subspace of ambient functions generated by the `n` interior vertex star vectors of
`stdBaseFlipTriangulation n`. -/
inductive IsStdInteriorStarComb (n : ℕ) {K : Type*} [Field K] (ζ : Fin (n + 3) → K) :
    (OrientedTriangle (Fin (n + 3)) → K) → Prop
  | zero : IsStdInteriorStarComb n ζ 0
  | add_smul (c : K) (j : Fin n) {y : OrientedTriangle (Fin (n + 3)) → K} :
      IsStdInteriorStarComb n ζ y →
      IsStdInteriorStarComb n ζ
        (c • starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc) + y)

private lemma quadPairing_stdBase_eq_sum {n : ℕ} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (f g : OrientedTriangle (Fin (n + 3)) → K) :
    quadPairing (stdBaseFlipTriangulation n) ζ f g =
      ∑ idx : StdTriIdx n,
        f (stdBaseTriAt n idx) * (triEdgeProd ζ (stdBaseTriAt n idx))⁻¹ *
          g (stdBaseTriAt n idx) := by
  unfold quadPairing
  rw [stdBaseFlipTriangulation_tri, stdBaseStrictTriangulation_tris, Finset.sum_map]
  rfl

private lemma quadPairing_stdBase_interior_orthog {n : ℕ} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ) (j : Fin n) (u : Fin (n + 3)) :
    quadPairing (stdBaseFlipTriangulation n) ζ
      (starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc))
      (starAmb (stdBaseFlipTriangulation n) ζ u) = 0 := by
  have hmem : ∀ idx : StdTriIdx n,
      stdBaseTriAt n idx ∈ (stdBaseFlipTriangulation n).tri.tris := fun idx ↦ by
    simp [stdBaseFlipTriangulation_tri, stdBaseStrictTriangulation_tris]
  rw [quadPairing_stdBase_eq_sum]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  let vj := vChain n j.castSucc
  by_cases hj0 : j.1 = 0
  · have hn_pos : 0 < n := by have := j.2; omega
    have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj0
    subst hj_eq
    have hvj0 : vj = vChain n 0 := rfl
    have hsum1 : ∑ m : Fin n,
        starAmb (stdBaseFlipTriangulation n) ζ vj (stdBaseTriAt n (.inr (.inl m))) *
          (triEdgeProd ζ (stdBaseTriAt n (.inr (.inl m))))⁻¹ *
          starAmb (stdBaseFlipTriangulation n) ζ u (stdBaseTriAt n (.inr (.inl m))) =
        starAmb (stdBaseFlipTriangulation n) ζ vj (stdBaseTriAt n (.inr (.inl ⟨0, hn_pos⟩))) *
          (triEdgeProd ζ (stdBaseTriAt n (.inr (.inl ⟨0, hn_pos⟩))))⁻¹ *
          starAmb (stdBaseFlipTriangulation n) ζ u (stdBaseTriAt n (.inr (.inl ⟨0, hn_pos⟩))) := by
      refine Finset.sum_eq_single (⟨0, hn_pos⟩ : Fin n) (fun m _ hm ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      have hm0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
      simp only [starAmb, hmem, ↓reduceIte]
      dsimp only [stdBaseTriAt_inr_inl]
      rw [starCoeff_mk]
      have h1 : vj ≠ 0 := vChain_ne_zero n _
      have h2 : vj ≠ vChain n m.castSucc :=
        (vChain_injective n).ne (Fin.ext_iff.not.mpr (by simp [hm0.symm]))
      have h3 : vj ≠ vChain n m.succ :=
        (vChain_injective n).ne (Fin.ext_iff.not.mpr (by simp))
      simp [h1, h2, h3]
    have hsum2 : ∑ m : Fin n,
        starAmb (stdBaseFlipTriangulation n) ζ vj (stdBaseTriAt n (.inr (.inr m))) *
          (triEdgeProd ζ (stdBaseTriAt n (.inr (.inr m))))⁻¹ *
          starAmb (stdBaseFlipTriangulation n) ζ u (stdBaseTriAt n (.inr (.inr m))) =
        starAmb (stdBaseFlipTriangulation n) ζ vj (stdBaseTriAt n (.inr (.inr ⟨0, hn_pos⟩))) *
          (triEdgeProd ζ (stdBaseTriAt n (.inr (.inr ⟨0, hn_pos⟩))))⁻¹ *
          starAmb (stdBaseFlipTriangulation n) ζ u (stdBaseTriAt n (.inr (.inr ⟨0, hn_pos⟩))) := by
      refine Finset.sum_eq_single (⟨0, hn_pos⟩ : Fin n) (fun m _ hm ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      have hm0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
      simp only [starAmb, hmem, ↓reduceIte]
      dsimp only [stdBaseTriAt_inr_inr]
      rw [starCoeff_mk]
      have h1 : vj ≠ 1 := vChain_ne_one n _
      have h2 : vj ≠ vChain n m.succ :=
        (vChain_injective n).ne (Fin.ext_iff.not.mpr (by simp))
      have h3 : vj ≠ vChain n m.castSucc :=
        (vChain_injective n).ne (Fin.ext_iff.not.mpr (by simp [hm0.symm]))
      simp [h1, h2, h3]
    rw [hsum1, hsum2]
    let v0 := vChain n 0
    let v1 := vChain n (⟨0, hn_pos⟩ : Fin n).succ
    have hvj_v0 : vj = v0 := rfl
    have h0_cs : vChain n (⟨0, hn_pos⟩ : Fin n).castSucc = v0 := rfl
    have hv0_def : vChain n 0 = v0 := rfl
    have hv1_def : vChain n (⟨0, hn_pos⟩ : Fin n).succ = v1 := rfl
    have ne01 : (0 : Fin (n + 3)) ≠ 1 := zero_ne_one_fin n
    have ne10 : (1 : Fin (n + 3)) ≠ 0 := ne01.symm
    have ne0v0 : (0 : Fin (n + 3)) ≠ v0 := (vChain_ne_zero n 0).symm
    have nev00 : v0 ≠ 0 := ne0v0.symm
    have ne1v0 : (1 : Fin (n + 3)) ≠ v0 := (vChain_ne_one n 0).symm
    have nev01 : v0 ≠ 1 := ne1v0.symm
    have ne0v1 : (0 : Fin (n + 3)) ≠ v1 := (vChain_ne_zero n _).symm
    have nev10 : v1 ≠ 0 := ne0v1.symm
    have ne1v1 : (1 : Fin (n + 3)) ≠ v1 := (vChain_ne_one n _).symm
    have nev11 : v1 ≠ 1 := ne1v1.symm
    have nev0v1 : v0 ≠ v1 := (vChain_injective n).ne (fin_castSucc_ne_succ ⟨0, hn_pos⟩)
    have nev1v0 : v1 ≠ v0 := nev0v1.symm
    simp only [PUnit.default_eq_unit, starAmb, hmem, ↓reduceIte]
    repeat rw [stdBaseTriAt_inl]
    dsimp only [stdBaseTriAt_inr_inl, stdBaseTriAt_inr_inr]
    rw [triEdgeProd_mk, triEdgeProd_mk, triEdgeProd_mk,
      starCoeff_mk ζ vj, starCoeff_mk ζ u, starCoeff_mk ζ vj, starCoeff_mk ζ u,
      starCoeff_mk ζ vj, starCoeff_mk ζ u,
      hvj_v0, h0_cs, hv0_def, hv1_def]
    have d01 : ζ 1 - ζ 0 ≠ 0 := sub_ne_zero.mpr (hζ.ne ne10)
    have d0v0 : ζ 0 - ζ v0 ≠ 0 := sub_ne_zero.mpr (hζ.ne ne0v0)
    have dv00 : ζ v0 - ζ 0 ≠ 0 := sub_ne_zero.mpr (hζ.ne nev00)
    have d1v0 : ζ v0 - ζ 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne nev01)
    have dv01 : ζ 1 - ζ v0 ≠ 0 := sub_ne_zero.mpr (hζ.ne ne1v0)
    have d0v1 : ζ 0 - ζ v1 ≠ 0 := sub_ne_zero.mpr (hζ.ne ne0v1)
    have d1v1 : ζ v1 - ζ 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne nev11)
    have dv0v1 : ζ v1 - ζ v0 ≠ 0 := sub_ne_zero.mpr (hζ.ne nev1v0)
    have dv1v0 : ζ v0 - ζ v1 ≠ 0 := sub_ne_zero.mpr (hζ.ne nev0v1)
    by_cases hu0 : u = 0
    · subst hu0; split_ifs <;> first | contradiction | (field_simp; ring)
    · by_cases hu1 : u = 1
      · subst hu1; split_ifs <;> first | contradiction | (field_simp; ring)
      · by_cases huv0 : u = v0
        · subst huv0; split_ifs; field_simp; ring
        · by_cases huv1 : u = v1
          · subst huv1; split_ifs <;> first | contradiction | (field_simp; ring)
          · split_ifs <;> first | contradiction | ring
  · have hj1 : 1 ≤ j.1 := by omega
    let jm : Fin n := ⟨j.1 - 1, by omega⟩
    have hjm_ne : jm ≠ j := Fin.ext_iff.not.mpr (by dsimp [jm]; omega)
    have hjm_succ : jm.succ = j.castSucc := Fin.ext (by simp [jm]; omega)
    have hcap : starAmb (stdBaseFlipTriangulation n) ζ vj (stdBaseTriAt n (.inl ())) = 0 := by
      simp only [starAmb, hmem, ↓reduceIte]
      repeat rw [stdBaseTriAt_inl]
      rw [starCoeff_mk]
      have h1 : vj ≠ 0 := vChain_ne_zero n _
      have h2 : vj ≠ 1 := vChain_ne_one n _
      have h3 : vj ≠ vChain n 0 :=
        (vChain_injective n).ne (Fin.ext_iff.not.mpr (by simp [hj0]))
      simp [h1, h2, h3]
    have hsum_pair : ∀ f_idx : Fin n → OrientedTriangle (Fin (n + 3)),
        (∀ m : Fin n, m ≠ jm → m ≠ j → starCoeff ζ vj (f_idx m) = 0) →
        ∑ m : Fin n,
          starAmb (stdBaseFlipTriangulation n) ζ vj (f_idx m) * (triEdgeProd ζ (f_idx m))⁻¹ *
            starAmb (stdBaseFlipTriangulation n) ζ u (f_idx m) =
        (starAmb (stdBaseFlipTriangulation n) ζ vj (f_idx jm) * (triEdgeProd ζ (f_idx jm))⁻¹ *
            starAmb (stdBaseFlipTriangulation n) ζ u (f_idx jm)) +
        (starAmb (stdBaseFlipTriangulation n) ζ vj (f_idx j) * (triEdgeProd ζ (f_idx j))⁻¹ *
            starAmb (stdBaseFlipTriangulation n) ζ u (f_idx j)) := by
      intro f_idx hzero
      rw [← Finset.sum_subset (s₁ := {jm, j}) (Finset.subset_univ _),
        Finset.sum_pair hjm_ne]
      intro m _ hm_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
      simp only [starAmb]
      split_ifs
      · rw [hzero m hm_not.1 hm_not.2, zero_mul, zero_mul]
      · ring
    have hsum1 := hsum_pair (fun m ↦ stdBaseTriAt n (.inr (.inl m))) fun m hm1 hm2 ↦ by
      dsimp only [stdBaseTriAt_inr_inl]; rw [starCoeff_mk]
      have c1 : vj ≠ 0 := vChain_ne_zero n _
      have c2 : vj ≠ vChain n m.castSucc :=
        (vChain_injective n).ne (Fin.ext_iff.not.mpr (by
          intro h; apply hm2; exact Fin.ext h.symm))
      have c3 : vj ≠ vChain n m.succ :=
        (vChain_injective n).ne (Fin.ext_iff.not.mpr (by
          intro h; apply hm1; exact Fin.ext (by simp [jm] at h ⊢; omega)))
      simp [c1, c2, c3]
    have hsum2 := hsum_pair (fun m ↦ stdBaseTriAt n (.inr (.inr m))) fun m hm1 hm2 ↦ by
      dsimp only [stdBaseTriAt_inr_inr]; rw [starCoeff_mk]
      have c1 : vj ≠ 1 := vChain_ne_one n _
      have c2 : vj ≠ vChain n m.succ :=
        (vChain_injective n).ne (Fin.ext_iff.not.mpr (by
          intro h; apply hm1; exact Fin.ext (by simp [jm] at h ⊢; omega)))
      have c3 : vj ≠ vChain n m.castSucc :=
        (vChain_injective n).ne (Fin.ext_iff.not.mpr (by
          intro h; apply hm2; exact Fin.ext h.symm))
      simp [c1, c2, c3]
    simp only [PUnit.default_eq_unit]
    rw [hcap, zero_mul, zero_mul, zero_add, hsum1, hsum2]
    let vm := vChain n jm.castSucc
    let vp := vChain n j.succ
    have h_succ_eq : vChain n jm.succ = vj := congrArg (vChain n) hjm_succ
    have hvm_def : vChain n jm.castSucc = vm := rfl
    have hvj_def : vChain n j.castSucc = vj := rfl
    have hvp_def : vChain n j.succ = vp := rfl
    have ne01 : (0 : Fin (n + 3)) ≠ 1 := zero_ne_one_fin n
    have ne10 : (1 : Fin (n + 3)) ≠ 0 := ne01.symm
    have ne0vm : (0 : Fin (n + 3)) ≠ vm := (vChain_ne_zero n _).symm
    have nevm0 : vm ≠ 0 := ne0vm.symm
    have ne1vm : (1 : Fin (n + 3)) ≠ vm := (vChain_ne_one n _).symm
    have nevm1 : vm ≠ 1 := ne1vm.symm
    have ne0vj : (0 : Fin (n + 3)) ≠ vj := (vChain_ne_zero n _).symm
    have nevj0 : vj ≠ 0 := ne0vj.symm
    have ne1vj : (1 : Fin (n + 3)) ≠ vj := (vChain_ne_one n _).symm
    have nevj1 : vj ≠ 1 := ne1vj.symm
    have ne0vp : (0 : Fin (n + 3)) ≠ vp := (vChain_ne_zero n _).symm
    have nevp0 : vp ≠ 0 := ne0vp.symm
    have ne1vp : (1 : Fin (n + 3)) ≠ vp := (vChain_ne_one n _).symm
    have nevp1 : vp ≠ 1 := ne1vp.symm
    have nevmvj : vm ≠ vj :=
      (vChain_injective n).ne (hjm_succ ▸ fin_castSucc_ne_succ jm)
    have nevjvm : vj ≠ vm := nevmvj.symm
    have nevjvp : vj ≠ vp := (vChain_injective n).ne (fin_castSucc_ne_succ j)
    have nevpvj : vp ≠ vj := nevjvp.symm
    have nevmvp : vm ≠ vp :=
      (vChain_injective n).ne (Fin.ext_iff.not.mpr (by dsimp [jm]; omega))
    have nevpvm : vp ≠ vm := nevmvp.symm
    simp only [starAmb, hmem, ↓reduceIte]
    dsimp only [stdBaseTriAt_inr_inl, stdBaseTriAt_inr_inr]
    rw [triEdgeProd_mk, triEdgeProd_mk, triEdgeProd_mk, triEdgeProd_mk,
      starCoeff_mk ζ vj, starCoeff_mk ζ u, starCoeff_mk ζ vj, starCoeff_mk ζ u,
      starCoeff_mk ζ vj, starCoeff_mk ζ u, starCoeff_mk ζ vj, starCoeff_mk ζ u,
      h_succ_eq, hvm_def, hvj_def, hvp_def]
    have d0vm : ζ vm - ζ 0 ≠ 0 := sub_ne_zero.mpr (hζ.ne nevm0)
    have dvm0 : ζ 0 - ζ vm ≠ 0 := sub_ne_zero.mpr (hζ.ne ne0vm)
    have d1vm : ζ vm - ζ 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne nevm1)
    have dvm1 : ζ 1 - ζ vm ≠ 0 := sub_ne_zero.mpr (hζ.ne ne1vm)
    have d0vj : ζ vj - ζ 0 ≠ 0 := sub_ne_zero.mpr (hζ.ne nevj0)
    have dvj0 : ζ 0 - ζ vj ≠ 0 := sub_ne_zero.mpr (hζ.ne ne0vj)
    have d1vj : ζ vj - ζ 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne nevj1)
    have dvj1 : ζ 1 - ζ vj ≠ 0 := sub_ne_zero.mpr (hζ.ne ne1vj)
    have d0vp : ζ 0 - ζ vp ≠ 0 := sub_ne_zero.mpr (hζ.ne ne0vp)
    have d1vp : ζ vp - ζ 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne nevp1)
    have dvmvj : ζ vj - ζ vm ≠ 0 := sub_ne_zero.mpr (hζ.ne nevjvm)
    have dvjvm : ζ vm - ζ vj ≠ 0 := sub_ne_zero.mpr (hζ.ne nevmvj)
    have dvjvp : ζ vp - ζ vj ≠ 0 := sub_ne_zero.mpr (hζ.ne nevpvj)
    have dvpvj : ζ vj - ζ vp ≠ 0 := sub_ne_zero.mpr (hζ.ne nevjvp)
    by_cases hu0 : u = 0
    · subst hu0; split_ifs <;> first | contradiction | (field_simp; ring)
    · by_cases hu1 : u = 1
      · subst hu1; split_ifs <;> first | contradiction | (field_simp; ring)
      · by_cases huvm : u = vm
        · subst huvm; split_ifs <;> first | contradiction | (field_simp; ring)
        · by_cases huvj : u = vj
          · subst huvj; split_ifs; field_simp; ring
          · by_cases huvp : u = vp
            · subst huvp; split_ifs <;> first | contradiction | (field_simp; ring)
            · split_ifs <;> first | contradiction | ring

private theorem isStdInteriorStarComb_props {n : ℕ} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {z : OrientedTriangle (Fin (n + 3)) → K} (hz : IsStdInteriorStarComb n ζ z) :
    (∀ t ∉ (stdBaseFlipTriangulation n).tri.tris, z t = 0) ∧
    (∀ u : Fin (n + 3),
      quadPairing (stdBaseFlipTriangulation n) ζ z
        (starAmb (stdBaseFlipTriangulation n) ζ u) = 0) ∧
    (∀ g : OrientedTriangle (Fin (n + 3)) → K,
      (∀ j : Fin n,
        quadPairing (stdBaseFlipTriangulation n) ζ g
          (starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc)) = 0) →
      quadPairing (stdBaseFlipTriangulation n) ζ g z = 0) ∧
    (∀ w : FlipWord (stdBaseFlipTriangulation n) (stdBaseFlipTriangulation n),
      evalRatAmbientWord ζ w z = z) := by
  induction hz with
  | zero =>
    refine ⟨fun _ _ ↦ rfl, fun _ ↦ ?_, fun _ _ ↦ ?_, fun w ↦ map_zero _⟩
    · unfold quadPairing; simp
    · unfold quadPairing; simp
  | @add_smul c j y _ ih =>
    obtain ⟨hsupp, horth, hright, hfix⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      simp [Pi.add_apply, Pi.smul_apply, starAmb, ht, hsupp t ht]
    · intro u
      have hlin : quadPairing (stdBaseFlipTriangulation n) ζ
          (c • starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc) + y)
          (starAmb (stdBaseFlipTriangulation n) ζ u) =
          c * quadPairing (stdBaseFlipTriangulation n) ζ
            (starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc))
            (starAmb (stdBaseFlipTriangulation n) ζ u) +
          quadPairing (stdBaseFlipTriangulation n) ζ y
            (starAmb (stdBaseFlipTriangulation n) ζ u) := by
        unfold quadPairing
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin, quadPairing_stdBase_interior_orthog ζ hζ j u, horth u, mul_zero, add_zero]
    · intro g hg
      have hlin : quadPairing (stdBaseFlipTriangulation n) ζ g
          (c • starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc) + y) =
          c * quadPairing (stdBaseFlipTriangulation n) ζ g
            (starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc)) +
          quadPairing (stdBaseFlipTriangulation n) ζ g y := by
        unfold quadPairing
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin, hg j, hright g hg, mul_zero, add_zero]
    · intro w
      rw [map_add, LinearMap.map_smul, evalRatAmbientWord_starAmb ζ hζ w, hfix w]

/-- Constructive triangular back-substitution on `stdBaseFlipTriangulation n`: any `H₀`-supported
function orthogonal under `quadPairing` to `u_0` and to all `n` interior star vectors `u_{v_j}`
is a `K`-linear combination of those `n` interior star vectors. -/
theorem mem_stdInteriorStarComb_of_orthog {n : ℕ} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    (x : OrientedTriangle (Fin (n + 3)) → K)
    (hx_supp : ∀ t ∉ (stdBaseFlipTriangulation n).tri.tris, x t = 0)
    (hx_0 : quadPairing (stdBaseFlipTriangulation n) ζ x
      (starAmb (stdBaseFlipTriangulation n) ζ 0) = 0)
    (hx_v : ∀ j : Fin n, quadPairing (stdBaseFlipTriangulation n) ζ x
      (starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc)) = 0) :
    IsStdInteriorStarComb n ζ x := by
  have hmem : ∀ {m : ℕ} (idx : StdTriIdx m),
      stdBaseTriAt m idx ∈ (stdBaseFlipTriangulation m).tri.tris := fun idx ↦ by
    simp [stdBaseFlipTriangulation_tri, stdBaseStrictTriangulation_tris]
  by_cases hn0 : n = 0
  · subst hn0
    have hx_cap : x (stdBaseTriAt 0 (.inl ())) = 0 := by
      have hp := hx_0
      rw [quadPairing_stdBase_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_unique] at hp
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, PUnit.default_eq_unit,
        starAmb, hmem, ↓reduceIte] at hp
      repeat rw [stdBaseTriAt_inl] at hp
      rw [starCoeff_mk] at hp
      simp only [↓reduceIte] at hp
      have hw_ne := inv_ne_zero (triEdgeProd_ne_zero hζ (stdBaseTriAt 0 (.inl ())))
      have hd_ne : ζ (vChain 0 0) - ζ 1 ≠ 0 :=
        sub_ne_zero.mpr (hζ.ne (vChain_ne_one 0 0))
      have hmul := mul_eq_zero.mp hp
      rcases hmul with hmul1 | hd
      · exact (mul_eq_zero.mp hmul1).resolve_right hw_ne
      · exact absurd hd hd_ne
    have hx_eq_zero : x = 0 := by
      ext t
      by_cases ht : t ∈ (stdBaseFlipTriangulation 0).tri.tris
      · simp only [stdBaseFlipTriangulation_tri, stdBaseStrictTriangulation_tris, Finset.mem_map,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at ht
        rcases ht with ⟨⟨⟩ | m | m, rfl⟩
        · exact hx_cap
        · exact m.elim0
        · exact m.elim0
      · exact hx_supp t ht
    rw [hx_eq_zero]
    exact .zero
  · have hn1 : 1 ≤ n := by omega
    -- Step 1+2: inductively kill `.inl ()` and `.inr (.inl m)` for `m.1 < r` (`0 ≤ r ≤ n - 1`).
    have kill_upper : ∀ r : ℕ, r ≤ n - 1 →
        ∃ z : OrientedTriangle (Fin (n + 3)) → K,
          IsStdInteriorStarComb n ζ z ∧
          (x - z) (stdBaseTriAt n (.inl ())) = 0 ∧
          ∀ m : Fin n, m.1 < r → (x - z) (stdBaseTriAt n (.inr (.inl m))) = 0 := by
      intro r hr
      induction r with
      | zero =>
        let j0 : Fin n := ⟨0, hn1⟩
        let c0 : K := x (stdBaseTriAt n (.inl ())) / (ζ 1 - ζ 0)
        let z0 := c0 • starAmb (stdBaseFlipTriangulation n) ζ (vChain n j0.castSucc) + 0
        refine ⟨z0, .add_smul c0 j0 .zero, ?_, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
        dsimp only [z0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        simp only [add_zero, starAmb, hmem, ↓reduceIte]
        repeat rw [stdBaseTriAt_inl]
        rw [starCoeff_mk]
        have hv0 : vChain n j0.castSucc = vChain n 0 := rfl
        rw [hv0]
        simp only [(vChain_ne_zero n 0), (vChain_ne_one n 0), ↓reduceIte]
        have hd : ζ 1 - ζ 0 ≠ 0 := sub_ne_zero.mpr (hζ.ne (zero_ne_one_fin n).symm)
        dsimp only [c0]; repeat rw [stdBaseTriAt_inl]; field_simp; ring
      | succ r ih =>
        obtain ⟨zr, hzr, hcap_r, hprev_r⟩ := ih (by omega)
        let jr : Fin n := ⟨r, by omega⟩
        let jr1 : Fin n := ⟨r + 1, by omega⟩
        have hjr_succ : jr.succ = jr1.castSucc := Fin.ext rfl
        let cr : K := (x - zr) (stdBaseTriAt n (.inr (.inl jr))) /
          (ζ (vChain n jr.castSucc) - ζ 0)
        let z_next := cr • starAmb (stdBaseFlipTriangulation n) ζ (vChain n jr1.castSucc) + zr
        refine ⟨z_next, .add_smul cr jr1 hzr, ?_, ?_⟩
        · have h0_star : starAmb (stdBaseFlipTriangulation n) ζ (vChain n jr1.castSucc)
              (stdBaseTriAt n (.inl ())) = 0 := by
            simp only [starAmb, hmem, ↓reduceIte]
            repeat rw [stdBaseTriAt_inl]
            rw [starCoeff_mk]
            have hne0 : vChain n jr1.castSucc ≠ vChain n 0 :=
              (vChain_injective n).ne (Fin.ext_iff.not.mpr (by simp [jr1]))
            simp [vChain_ne_zero n _, vChain_ne_one n _, hne0]
          change x _ - (cr * starAmb (stdBaseFlipTriangulation n) ζ (vChain n jr1.castSucc) _ +
            zr _) = 0
          rw [h0_star, mul_zero, zero_add]
          exact hcap_r
        · intro m hm
          by_cases hmr : m.1 < r
          · have h0_star :
                starAmb (stdBaseFlipTriangulation n) ζ (vChain n jr1.castSucc)
                  (stdBaseTriAt n (.inr (.inl m))) = 0 := by
              simp only [starAmb, hmem, ↓reduceIte]
              dsimp only [stdBaseTriAt_inr_inl]
              rw [starCoeff_mk]
              have c2 : vChain n jr1.castSucc ≠ vChain n m.castSucc :=
                (vChain_injective n).ne (Fin.ext_iff.not.mpr (by simp [jr1]; omega))
              have c3 : vChain n jr1.castSucc ≠ vChain n m.succ :=
                (vChain_injective n).ne (Fin.ext_iff.not.mpr (by simp [jr1]; omega))
              simp [vChain_ne_zero n _, c2, c3]
            change x _ - (cr * starAmb (stdBaseFlipTriangulation n) ζ (vChain n jr1.castSucc) _ +
              zr _) = 0
            rw [h0_star, mul_zero, zero_add]
            exact hprev_r m hmr
          · have hmeq : m = jr := Fin.ext (by dsimp only [jr]; omega)
            subst hmeq
            change x _ - (cr * starAmb (stdBaseFlipTriangulation n) ζ (vChain n jr1.castSucc) _ +
              zr _) = 0
            simp only [starAmb, hmem, ↓reduceIte]
            dsimp only [stdBaseTriAt_inr_inl]
            rw [starCoeff_mk, ← hjr_succ]
            have ne1 : vChain n jr.succ ≠ 0 := vChain_ne_zero n _
            have ne2 : vChain n jr.succ ≠ vChain n jr.castSucc :=
              (vChain_injective n).ne (fin_castSucc_ne_succ jr).symm
            simp only [ne1, ne2, ↓reduceIte]
            have hd : ζ (vChain n jr.castSucc) - ζ 0 ≠ 0 :=
              sub_ne_zero.mpr (hζ.ne (vChain_ne_zero n _))
            change x _ - (cr * (ζ (vChain n jr.castSucc) - ζ 0) + zr _) = 0
            have hcr_mul : cr * (ζ (vChain n jr.castSucc) - ζ 0) =
                (x - zr) (stdBaseTriAt n (.inr (.inl jr))) := div_mul_cancel₀ _ hd
            rw [hcr_mul]
            dsimp only [stdBaseTriAt_inr_inl, Pi.sub_apply]; ring
    obtain ⟨z, hz, hcap, hupper_lt⟩ := kill_upper (n - 1) le_rfl
    obtain ⟨hz_supp, hz_orth, _, _⟩ := isStdInteriorStarComb_props ζ hζ hz
    let y := x - z
    have hy_cap : y (stdBaseTriAt n (.inl ())) = 0 := hcap
    have hy_0 : quadPairing (stdBaseFlipTriangulation n) ζ y
        (starAmb (stdBaseFlipTriangulation n) ζ 0) = 0 := by
      have hsub : quadPairing (stdBaseFlipTriangulation n) ζ y
          (starAmb (stdBaseFlipTriangulation n) ζ 0) =
          quadPairing (stdBaseFlipTriangulation n) ζ x
            (starAmb (stdBaseFlipTriangulation n) ζ 0) -
          quadPairing (stdBaseFlipTriangulation n) ζ z
            (starAmb (stdBaseFlipTriangulation n) ζ 0) := by
        unfold quadPairing
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [y, Pi.sub_apply]; ring
      rw [hsub, hx_0, hz_orth 0, sub_zero]
    have hy_v : ∀ j : Fin n, quadPairing (stdBaseFlipTriangulation n) ζ y
        (starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc)) = 0 := by
      intro j
      have hsub : quadPairing (stdBaseFlipTriangulation n) ζ y
          (starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc)) =
          quadPairing (stdBaseFlipTriangulation n) ζ x
            (starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc)) -
          quadPairing (stdBaseFlipTriangulation n) ζ z
            (starAmb (stdBaseFlipTriangulation n) ζ (vChain n j.castSucc)) := by
        unfold quadPairing
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [y, Pi.sub_apply]; ring
      rw [hsub, hx_v j, hz_orth _, sub_zero]
    -- Step 3: `y` vanishes on the last upper triangle `⟨n - 1, _⟩` via `hy_0`.
    have hy_upper : ∀ m : Fin n, y (stdBaseTriAt n (.inr (.inl m))) = 0 := by
      intro m
      by_cases hm : m.1 < n - 1
      · exact hupper_lt m hm
      · let ml : Fin n := ⟨n - 1, by omega⟩
        have hm_eq : m = ml := Fin.ext (by have := m.2; dsimp only [ml]; omega)
        rw [hm_eq]
        have hp := hy_0
        rw [quadPairing_stdBase_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_unique] at hp
        simp only [PUnit.default_eq_unit] at hp
        rw [hy_cap, zero_mul, zero_mul, zero_add] at hp
        have hsum_inr : ∑ k : Fin n,
            y (stdBaseTriAt n (.inr (.inr k))) *
              (triEdgeProd ζ (stdBaseTriAt n (.inr (.inr k))))⁻¹ *
              starAmb (stdBaseFlipTriangulation n) ζ 0 (stdBaseTriAt n (.inr (.inr k))) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          simp only [starAmb, hmem, ↓reduceIte]
          dsimp only [stdBaseTriAt_inr_inr]
          rw [starCoeff_mk]
          simp [zero_ne_one_fin n, (vChain_ne_zero n _).symm]
        have hsum_inl : ∑ k : Fin n,
            y (stdBaseTriAt n (.inr (.inl k))) *
              (triEdgeProd ζ (stdBaseTriAt n (.inr (.inl k))))⁻¹ *
              starAmb (stdBaseFlipTriangulation n) ζ 0 (stdBaseTriAt n (.inr (.inl k))) =
            y (stdBaseTriAt n (.inr (.inl ml))) *
              (triEdgeProd ζ (stdBaseTriAt n (.inr (.inl ml))))⁻¹ *
              starAmb (stdBaseFlipTriangulation n) ζ 0 (stdBaseTriAt n (.inr (.inl ml))) := by
          refine Finset.sum_eq_single ml (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
          have hlt : k.1 < n - 1 := by
            have : k.1 ≠ n - 1 := fun he ↦ hk (Fin.ext he)
            omega
          have hyk : y (stdBaseTriAt n (.inr (.inl k))) = 0 := hupper_lt k hlt
          rw [hyk, zero_mul, zero_mul]
        rw [hsum_inl, hsum_inr, add_zero] at hp
        simp only [starAmb, hmem, ↓reduceIte] at hp
        dsimp only [stdBaseTriAt_inr_inl] at hp
        rw [starCoeff_mk] at hp
        simp only [↓reduceIte] at hp
        have hw_ne := inv_ne_zero (triEdgeProd_ne_zero hζ (stdBaseTriAt n (.inr (.inl ml))))
        have hd_ne : ζ (vChain n ml.succ) - ζ (vChain n ml.castSucc) ≠ 0 :=
          sub_ne_zero.mpr (hζ.ne ((vChain_injective n).ne (fin_castSucc_ne_succ ml).symm))
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hd_ne)).resolve_right hw_ne
    -- Step 4: `y` vanishes on all lower triangles `.inr (.inr k)` by strong induction on `k.1`.
    have hy_lower_nat : ∀ s : ℕ, ∀ k : Fin n, k.1 = s →
        y (stdBaseTriAt n (.inr (.inr k))) = 0 := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro k rfl
        have hp := hy_v k
        rw [quadPairing_stdBase_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_unique] at hp
        simp only [PUnit.default_eq_unit] at hp
        have hsum_inl : ∑ m : Fin n,
            y (stdBaseTriAt n (.inr (.inl m))) *
              (triEdgeProd ζ (stdBaseTriAt n (.inr (.inl m))))⁻¹ *
              starAmb (stdBaseFlipTriangulation n) ζ (vChain n k.castSucc)
                (stdBaseTriAt n (.inr (.inl m))) = 0 := by
          apply Finset.sum_eq_zero; intro m _; rw [hy_upper m, zero_mul, zero_mul]
        rw [hy_cap, zero_mul, zero_mul, zero_add, hsum_inl, zero_add] at hp
        have hsum_inr : ∑ m : Fin n,
            y (stdBaseTriAt n (.inr (.inr m))) *
              (triEdgeProd ζ (stdBaseTriAt n (.inr (.inr m))))⁻¹ *
              starAmb (stdBaseFlipTriangulation n) ζ (vChain n k.castSucc)
                (stdBaseTriAt n (.inr (.inr m))) =
            y (stdBaseTriAt n (.inr (.inr k))) *
              (triEdgeProd ζ (stdBaseTriAt n (.inr (.inr k))))⁻¹ *
              starAmb (stdBaseFlipTriangulation n) ζ (vChain n k.castSucc)
                (stdBaseTriAt n (.inr (.inr k))) := by
          refine Finset.sum_eq_single k (fun m _ hmk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
          by_cases hlt : m.1 < k.1
          · rw [ih m.1 hlt m rfl, zero_mul, zero_mul]
          · have hgt : k.1 < m.1 := by
              have : m.1 ≠ k.1 := fun he ↦ hmk (Fin.ext he)
              omega
            simp only [starAmb, hmem, ↓reduceIte]
            dsimp only [stdBaseTriAt_inr_inr]
            rw [starCoeff_mk]
            have c1 : vChain n k.castSucc ≠ 1 := vChain_ne_one n _
            have c2 : vChain n k.castSucc ≠ vChain n m.succ :=
              (vChain_injective n).ne (Fin.ext_iff.not.mpr (by simp; omega))
            have c3 : vChain n k.castSucc ≠ vChain n m.castSucc :=
              (vChain_injective n).ne (Fin.ext_iff.not.mpr (by simp; omega))
            simp [c1, c2, c3]
        rw [hsum_inr] at hp
        simp only [starAmb, hmem, ↓reduceIte] at hp
        dsimp only [stdBaseTriAt_inr_inr] at hp
        rw [starCoeff_mk] at hp
        have ne1 : vChain n k.castSucc ≠ 1 := vChain_ne_one n _
        have ne2 : vChain n k.castSucc ≠ vChain n k.succ :=
          (vChain_injective n).ne (fin_castSucc_ne_succ k)
        simp only [ne1, ne2, ↓reduceIte] at hp
        have hw_ne := inv_ne_zero (triEdgeProd_ne_zero hζ (stdBaseTriAt n (.inr (.inr k))))
        have hd_ne : ζ (vChain n k.succ) - ζ 1 ≠ 0 :=
          sub_ne_zero.mpr (hζ.ne (vChain_ne_one n _))
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hd_ne)).resolve_right hw_ne
    have hy_zero : y = 0 := by
      ext t
      by_cases ht : t ∈ (stdBaseFlipTriangulation n).tri.tris
      · simp only [stdBaseFlipTriangulation_tri, stdBaseStrictTriangulation_tris, Finset.mem_map,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at ht
        rcases ht with ⟨⟨⟩ | m | m, rfl⟩
        · exact hcap
        · exact hy_upper m
        · exact hy_lower_nat m.1 m rfl
      · dsimp only [y, Pi.sub_apply, Pi.zero_apply]
        rw [hx_supp t ht, hz_supp t ht, sub_zero]
    have hx_eq : x = z := sub_eq_zero.mp hy_zero
    rwa [hx_eq]

/-! ### 4. Universal Degree-2 Unipotency on Relabeled Caterpillar Triangulations -/

private lemma triEdgeProd_mapOrientedTriangle {m : ℕ} {R : Type*} [CommRing R]
    (φ : Equiv.Perm (Fin m)) (ζ : Fin m → R) (t : OrientedTriangle (Fin m)) :
    triEdgeProd ζ (mapOrientedTriangle φ t) = triEdgeProd (ζ ∘ φ) t := by
  obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := t.exists_mk
  rw [mapOrientedTriangle_mk, triEdgeProd_mk, triEdgeProd_mk]
  rfl

private lemma starCoeff_mapOrientedTriangle {m : ℕ} {R : Type*} [Ring R]
    (φ : Equiv.Perm (Fin m)) (ζ : Fin m → R) (v : Fin m) (t : OrientedTriangle (Fin m)) :
    starCoeff ζ (φ v) (mapOrientedTriangle φ t) = starCoeff (ζ ∘ φ) v t := by
  obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := t.exists_mk
  rw [mapOrientedTriangle_mk, starCoeff_mk, starCoeff_mk]
  simp only [φ.injective.eq_iff, Function.comp_apply]

/-- At any triangulation `H` obtained by relabeling `stdBaseStrictTriangulation n` via a vertex
permutation `φ : Equiv.Perm (Fin (n + 3))`, any two closed morphisms `g₁, g₂ : ⟨H⟩ ⟶ ⟨H⟩` in
`AbstractFlipGroupoid n outer` have degree-2 unipotent matrices `M₁, M₂` satisfying
`(M₁ - 1) * (M₂ - 1) = 0`, `M₁.det = 1`, `M₁ * M₂ = M₂ * M₁`, and (in characteristic `0`)
`M₁ k k = 1` for all `k`. -/
theorem closedHom_rational_unipotent {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H : FlipTriangulation n outer} (φ : Equiv.Perm (Fin (n + 3)))
    (hH : H.tri = mapStrictTriangulation φ (stdBaseStrictTriangulation n))
    (g₁ g₂ : (⟨H⟩ : AbstractFlipGroupoid n outer) ⟶ ⟨H⟩) :
    let M₁ := ((rationalFieldRepFunctor ζ hζ).map g₁).val
    let M₂ := ((rationalFieldRepFunctor ζ hζ).map g₂).val
    (M₁ - 1) * (M₂ - 1) = 0 ∧
    (M₁ - 1) * (M₁ - 1) = 0 ∧
    M₁.det = 1 ∧
    M₁ * M₂ = M₂ * M₁ ∧
    ((2 : K) ≠ 0 → ∀ k : Fin (2 * n + 1), M₁ k k = 1) := by
  obtain ⟨w₁, rfl⟩ : ∃ w₁ : FlipWord H H, g₁ = AbstractFlipGroupoid.ofWord w₁ :=
    Quotient.inductionOn g₁ fun w ↦ ⟨w, rfl⟩
  obtain ⟨w₂, rfl⟩ : ∃ w₂ : FlipWord H H, g₂ = AbstractFlipGroupoid.ofWord w₂ :=
    Quotient.inductionOn g₂ fun w ↦ ⟨w, rfl⟩
  let H₀ := stdBaseFlipTriangulation n
  let ζ₀ : Fin (n + 3) → K := ζ ∘ φ
  have hζ₀ : Function.Injective ζ₀ := hζ.comp φ.injective
  have hmem_iff : ∀ t, mapOrientedTriangle φ t ∈ H.tri.tris ↔ t ∈ H₀.tri.tris := fun t ↦ by
    simp only [hH, H₀, stdBaseFlipTriangulation_tri, mapStrictTriangulation_tris, Finset.mem_map,
      Equiv.toEmbedding_apply, mapOrientedTriangleEquiv_apply]
    exact ⟨fun ⟨t₀, ht₀, heq⟩ ↦ (mapOrientedTriangleEquiv φ).injective heq ▸ ht₀,
      fun ht ↦ ⟨t, ht, rfl⟩⟩
  have hpair_pull : ∀ f g : OrientedTriangle (Fin (n + 3)) → K,
      quadPairing H ζ f g =
        quadPairing H₀ ζ₀ (fun t ↦ f (mapOrientedTriangle φ t))
          (fun t ↦ g (mapOrientedTriangle φ t)) := fun f g ↦ by
    unfold quadPairing
    rw [hH, mapStrictTriangulation_tris, Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [Equiv.toEmbedding_apply, mapOrientedTriangleEquiv_apply]
    rw [triEdgeProd_mapOrientedTriangle]
  have hstar_pull : ∀ (v : Fin (n + 3)) (t : OrientedTriangle (Fin (n + 3))),
      starAmb H ζ (φ v) (mapOrientedTriangle φ t) = starAmb H₀ ζ₀ v t := fun v t ↦ by
    simp only [starAmb, hmem_iff, starCoeff_mapOrientedTriangle]; rfl
  -- Every closed word `w : FlipWord H H` sends any `H`-supported `f` to `f + y` where pullback
  -- of `y` lies in `IsStdInteriorStarComb n ζ₀`.
  have word_diff_in_comb : ∀ (w : FlipWord H H) (f : OrientedTriangle (Fin (n + 3)) → K),
      (∀ t ∉ H.tri.tris, f t = 0) →
      let y := fun t ↦ evalRatAmbientWord ζ w f t - f t
      IsStdInteriorStarComb n ζ₀ (fun t ↦ y (mapOrientedTriangle φ t)) := by
    intro w f hf
    let y : OrientedTriangle (Fin (n + 3)) → K := fun t ↦ evalRatAmbientWord ζ w f t - f t
    have hy_supp0 : ∀ t ∉ H₀.tri.tris, y (mapOrientedTriangle φ t) = 0 := fun t ht ↦ by
      have htH : mapOrientedTriangle φ t ∉ H.tri.tris := mt (hmem_iff t).mp ht
      dsimp only [y]
      rw [evalRatAmbientWord_supp ζ hζ w f hf _ htH, hf _ htH, sub_zero]
    have hy_orth_all : ∀ v : Fin (n + 3),
        quadPairing H₀ ζ₀ (fun t ↦ y (mapOrientedTriangle φ t)) (starAmb H₀ ζ₀ v) = 0 := by
      intro v
      have hpull := hpair_pull y (starAmb H ζ (φ v))
      have heq_star : (fun t ↦ starAmb H ζ (φ v) (mapOrientedTriangle φ t)) = starAmb H₀ ζ₀ v :=
        funext (hstar_pull v)
      rw [heq_star] at hpull
      rw [← hpull]
      have hstar_supp : ∀ t ∉ H.tri.tris, starAmb H ζ (φ v) t = 0 := fun t ht ↦ by
        simp [starAmb, ht]
      have h_lin : quadPairing H ζ y (starAmb H ζ (φ v)) =
          quadPairing H ζ (evalRatAmbientWord ζ w f) (starAmb H ζ (φ v)) -
            quadPairing H ζ f (starAmb H ζ (φ v)) := by
        unfold quadPairing
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [y]; ring
      have h_st_fix : starAmb H ζ (φ v) =
          evalRatAmbientWord ζ w (evalRatAmbientWord ζ w.reverse (starAmb H ζ (φ v))) := by
        rw [evalRatAmbientWord_starAmb ζ hζ w.reverse, evalRatAmbientWord_starAmb ζ hζ w]
      have h_iso : quadPairing H ζ (evalRatAmbientWord ζ w f) (starAmb H ζ (φ v)) =
          quadPairing H ζ f (starAmb H ζ (φ v)) := by
        conv_lhs => rw [h_st_fix]
        rw [quadPairing_evalRatAmbientWord ζ hζ w, evalRatAmbientWord_starAmb ζ hζ w.reverse]
      rw [h_lin, h_iso, sub_self]
    exact mem_stdInteriorStarComb_of_orthog ζ₀ hζ₀ _ hy_supp0 (hy_orth_all 0)
      (fun j ↦ hy_orth_all (vChain n j.castSucc))
  -- Any `y` with pullback in `IsStdInteriorStarComb n ζ₀` is fixed by `evalRatAmbientWord ζ w`
  -- and satisfies `quadPairing H ζ y y = 0`.
  have comb_fixed_and_iso : ∀ (y : OrientedTriangle (Fin (n + 3)) → K),
      IsStdInteriorStarComb n ζ₀ (fun t ↦ y (mapOrientedTriangle φ t)) →
      (∀ w : FlipWord H H, evalRatAmbientWord ζ w y = y) ∧
      quadPairing H ζ y y = 0 := by
    intro y hy
    let y₀ := fun t ↦ y (mapOrientedTriangle φ t)
    change IsStdInteriorStarComb n ζ₀ y₀ at hy
    have hpush_eq : ∀ z₀ : OrientedTriangle (Fin (n + 3)) → K,
        IsStdInteriorStarComb n ζ₀ z₀ →
        ∀ w : FlipWord H H,
          evalRatAmbientWord ζ w (fun s ↦ z₀ ((mapOrientedTriangleEquiv φ).symm s)) =
            fun s ↦ z₀ ((mapOrientedTriangleEquiv φ).symm s) := by
      intro z₀ hz₀
      induction hz₀ with
      | zero => intro w; exact map_zero _
      | @add_smul c j rest _ ih =>
        intro w
        have hfun : (fun s ↦ (c • starAmb H₀ ζ₀ (vChain n j.castSucc) + rest)
            ((mapOrientedTriangleEquiv φ).symm s)) =
            c • starAmb H ζ (φ (vChain n j.castSucc)) +
              fun s ↦ rest ((mapOrientedTriangleEquiv φ).symm s) := by
          ext s
          let t := (mapOrientedTriangleEquiv φ).symm s
          have hs_eq : s = mapOrientedTriangle φ t :=
            ((mapOrientedTriangleEquiv φ).apply_symm_apply s).symm
          change c * starAmb H₀ ζ₀ (vChain n j.castSucc) t + rest t =
            c * starAmb H ζ (φ (vChain n j.castSucc)) s + rest t
          rw [hs_eq, hstar_pull]
        rw [hfun, map_add, LinearMap.map_smul, evalRatAmbientWord_starAmb ζ hζ w, ih w]
    have hy_recover : y = fun s ↦ y₀ ((mapOrientedTriangleEquiv φ).symm s) := by
      ext s
      dsimp only [y₀]
      have hs : mapOrientedTriangle φ ((mapOrientedTriangleEquiv φ).symm s) = s :=
        (mapOrientedTriangleEquiv φ).apply_symm_apply s
      rw [hs]
    refine ⟨fun w ↦ ?_, ?_⟩
    · conv_lhs => rw [hy_recover]
      rw [hpush_eq y₀ hy w, ← hy_recover]
    · rw [hpair_pull]
      obtain ⟨_, horth0, hright0, _⟩ := isStdInteriorStarComb_props ζ₀ hζ₀ hy
      exact hright0 y₀ fun j ↦ horth0 (vChain n j.castSucc)
  -- Prove `(M₁ - 1) * (M₂ - 1) = 0` for arbitrary closed words `ua, ub : FlipWord H H`.
  have prod_sub_one_zero : ∀ (ua ub : FlipWord H H),
      (rationalWordMatrixProduct ζ ua - 1) * (rationalWordMatrixProduct ζ ub - 1) = 0 := by
    intro ua ub
    rw [rationalWordMatrixProduct_eq_matOfAmbientOp ζ hζ ua,
      rationalWordMatrixProduct_eq_matOfAmbientOp ζ hζ ub]
    let La := evalRatAmbientWord ζ ua
    let Lb := evalRatAmbientWord ζ ub
    let idK : (OrientedTriangle (Fin (n + 3)) → K) →ₗ[K]
      (OrientedTriangle (Fin (n + 3)) → K) := LinearMap.id
    have h1_eq : (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) =
        matOfAmbientOp H H ⇑idK :=
      (matOfAmbientOp_id_of_eq_on H ⇑idK fun _ _ _ _ ↦ rfl).symm
    have hsub_mat : ∀ L : (OrientedTriangle (Fin (n + 3)) → K) →ₗ[K]
        (OrientedTriangle (Fin (n + 3)) → K),
        matOfAmbientOp H H ⇑L - 1 = matOfAmbientOp H H ⇑(L - idK) := by
      intro L; rw [h1_eq]; ext r c; rfl
    rw [hsub_mat La, hsub_mat Lb, matOfAmbientOp_comp H H H (Lb - idK)
      (La - idK) (fun f hf t ht ↦ by
        simp [Lb, idK, evalRatAmbientWord_supp ζ hζ ub f hf t ht, hf t ht])]
    ext r c
    simp only [matOfAmbientOp_def, LinearMap.comp_apply, LinearMap.sub_apply, idK,
      LinearMap.id_apply, Matrix.zero_apply]
    let fc := triBasisInd K (triBasisEquiv H c).1
    have hfc_supp : ∀ t ∉ H.tri.tris, fc t = 0 := fun t ht ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ (triBasisEquiv H c).2) ht
    have hcomb := word_diff_in_comb ub fc hfc_supp
    have hfix_a := (comb_fixed_and_iso (fun t ↦ Lb fc t - fc t) hcomb).1 ua
    have hval := congrFun hfix_a (triBasisEquiv H r).1
    dsimp only [La, Lb] at hval ⊢
    exact sub_eq_zero.mpr hval
  have h12 := prod_sub_one_zero w₁ w₂
  have h11 := prod_sub_one_zero w₁ w₁
  let A₁ := rationalWordMatrixProduct ζ w₁
  let A₂ := rationalWordMatrixProduct ζ w₂
  have hdet1 : A₁.det = 1 := by
    have heq : 1 + (A₁ - 1) = A₁ := add_sub_cancel 1 A₁
    rw [← heq]
    exact det_one_add_of_sq_eq_zero (A₁ - 1) h11
  have hcomm12 : A₁ * A₂ = A₂ * A₁ := by
    have h21 := prod_sub_one_zero w₂ w₁
    have expand : ∀ X Y : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K,
        (X - 1) * (Y - 1) = X * Y - X - Y + 1 := fun X Y ↦ by
      rw [mul_sub, sub_mul, sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
      abel
    have e12 : A₁ * A₂ = A₁ + A₂ - 1 := by
      have h := h12; rw [expand] at h
      have h' := eq_of_sub_eq_zero (by
        have : A₁ * A₂ - (A₁ + A₂ - 1) = A₁ * A₂ - A₁ - A₂ + 1 := by abel
        rwa [this])
      exact h'
    have e21 : A₂ * A₁ = A₂ + A₁ - 1 := by
      have h := h21; rw [expand] at h
      exact eq_of_sub_eq_zero (by
        have : A₂ * A₁ - (A₂ + A₁ - 1) = A₂ * A₁ - A₂ - A₁ + 1 := by abel
        rwa [this])
    rw [e12, e21, add_comm A₁ A₂]
  have hdiag1 : (2 : K) ≠ 0 → ∀ k : Fin (2 * n + 1), A₁ k k = 1 := fun hchar k ↦ by
    dsimp only [A₁]
    rw [rationalWordMatrixProduct_eq_matOfAmbientOp ζ hζ w₁]
    dsimp only [matOfAmbientOp_def]
    let tk := (triBasisEquiv H k).1
    have htk_in : tk ∈ H.tri.tris := (triBasisEquiv H k).2
    let fk := triBasisInd K tk
    have hfk_supp : ∀ t ∉ H.tri.tris, fk t = 0 := fun t ht ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ htk_in) ht
    let y := fun t ↦ evalRatAmbientWord ζ w₁ fk t - fk t
    have hcomb := word_diff_in_comb w₁ fk hfk_supp
    have hy_iso : quadPairing H ζ y y = 0 := (comb_fixed_and_iso y hcomb).2
    have hL_eq : evalRatAmbientWord ζ w₁ fk = fun t ↦ fk t + y t := by
      ext t; dsimp only [y]; ring
    have hpair_eq := quadPairing_evalRatAmbientWord ζ hζ w₁ fk fk
    rw [hL_eq] at hpair_eq
    have hexpand : quadPairing H ζ (fun t ↦ fk t + y t) (fun t ↦ fk t + y t) =
        quadPairing H ζ fk fk + 2 * quadPairing H ζ fk y + quadPairing H ζ y y := by
      unfold quadPairing
      have hpt : ∀ t ∈ H.tri.tris,
          (fk t + y t) * (triEdgeProd ζ t)⁻¹ * (fk t + y t) =
            fk t * (triEdgeProd ζ t)⁻¹ * fk t +
              2 * (fk t * (triEdgeProd ζ t)⁻¹ * y t) +
              y t * (triEdgeProd ζ t)⁻¹ * y t := fun t _ ↦ by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hexpand, hy_iso, add_zero] at hpair_eq
    have h2_zero : 2 * quadPairing H ζ fk y = 0 := by
      have := sub_eq_zero.mpr hpair_eq
      linear_combination this
    have hfy_zero : quadPairing H ζ fk y = 0 := (mul_eq_zero.mp h2_zero).resolve_left hchar
    have hfk_eval : quadPairing H ζ fk y = (triEdgeProd ζ tk)⁻¹ * y tk := by
      unfold quadPairing
      rw [Finset.sum_eq_single tk]
      · simp [fk, triBasisInd_def]
      · intro t _ hne; simp [fk, triBasisInd_def, hne]
      · intro habs; exact absurd htk_in habs
    rw [hfk_eval] at hfy_zero
    have hytk : y tk = 0 :=
      (mul_eq_zero.mp hfy_zero).resolve_left (inv_ne_zero (triEdgeProd_ne_zero hζ tk))
    have hfk_tk : fk tk = 1 := by simp [fk, triBasisInd_def]
    dsimp only [y] at hytk
    rw [sub_eq_zero.mp hytk, hfk_tk]
  dsimp only [A₁, A₂] at hdet1 hcomm12 hdiag1
  rw [← rationalFieldRepFunctor_ofWord_val ζ hζ w₁,
    ← rationalFieldRepFunctor_ofWord_val ζ hζ w₂] at h12 hcomm12
  rw [← rationalFieldRepFunctor_ofWord_val ζ hζ w₁] at h11 hdet1 hdiag1
  exact ⟨h12, h11, hdet1, hcomm12, hdiag1⟩

end Papers.arxiv_2606_20473

end
