module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Erik Kalviainen, J. Shallit,
   "Brown-Gerver-Ramsey Theorems in Small Dimensions", arXiv:2609.20366,
   https://arxiv.org/abs/2609.20366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20366.ReturnWords
public import Papers.arxiv_2609_20366.WeakAbelian

/-!
# Four- and Three-Dimensional Lattice Walks and Morphic Presentations

Formalization of the remainder of Section 4 (Theorems 9 and 10 and Remark 11), Section 5 (common
morphic presentations and weak abelian power avoidance, Corollaries 12 and 13), and Section 6
(conditional five-dimensional cyclic morphism construction) of Stijn Cambie, Erik Kalviainen, and
J. Shallit, *Brown-Gerver-Ramsey Theorems in Small Dimensions* (`arXiv:2609.20366`,
`shortversion9.tex`).

## Main declarations

- **Four-dimensional standard-basis walk (Theorem 9)**:
  - `Papers.arxiv_2609_20366.walk4`, `Papers.arxiv_2609_20366.linearMap4`,
    `Papers.arxiv_2609_20366.linearMap4_walk4`: infinite standard-basis walk in `ℕ^4` driven by
    `returnStepIdx`, linear projection sending `e_r ↦ d_{r+1}`, and vertex identity
    `linearMap4 (toRealVec (walk4 k)) = (1 / 2 : ℝ) • ternaryAuxPoint (coreEnum k)`.
  - `Papers.arxiv_2609_20366.isStdBasisWalk_walk4`,
    `Papers.arxiv_2609_20366.walk4_no_four_collinear`,
    `Papers.arxiv_2609_20366.exists_walk4_no_four_collinear`: `walk4` is a standard-basis walk in
    `ℕ^4` avoiding `4` collinear points.
- **Three-dimensional standard-basis walk (Theorem 10)**:
  - `Papers.arxiv_2609_20366.equiv3`, `Papers.arxiv_2609_20366.equiv3_dVecReal_one`,
    `Papers.arxiv_2609_20366.equiv3_dVecReal_two`,
    `Papers.arxiv_2609_20366.equiv3_dVecReal_three`,
    `Papers.arxiv_2609_20366.equiv3_dVecReal_four`: explicit invertible linear transformation on
    `ℝ^3` mapping `d_1, d_2, d_3, d_4` to `e_0, e_1, e_0 + e_2, e_1 + e_2`.
  - `Papers.arxiv_2609_20366.tau3Hom`, `Papers.arxiv_2609_20366.isNonerasing_tau3Hom`,
    `Papers.arxiv_2609_20366.w3`, `Papers.arxiv_2609_20366.walk3`,
    `Papers.arxiv_2609_20366.S3Point`:
    non-erasing subdivision morphism `τ_3`, step word `w_3 = τ_3(y)`, induced walk in `ℕ^3`, and
    macro-step points `S_k = equiv3 (R_{N_k} / 2)`.
  - `Papers.arxiv_2609_20366.isStdBasisWalk_walk3`,
    `Papers.arxiv_2609_20366.no_four_collinear_S3Point`,
    `Papers.arxiv_2609_20366.walk3_at_blockEnd`,
    `Papers.arxiv_2609_20366.walk3_mem_union_translate`,
    `Papers.arxiv_2609_20366.walk3_no_seven_collinear`,
    `Papers.arxiv_2609_20366.exists_walk3_no_seven_collinear`: every vertex of `walk3` lies in
    `𝒮 ∪ (𝒮 + e_2)`, and `walk3` avoids `7` collinear points.
- **Sharpness of collinearity bounds (Remark 11)**:
  - `Papers.arxiv_2609_20366.walk3_64`, `Papers.arxiv_2609_20366.walk3_70`,
    `Papers.arxiv_2609_20366.walk3_82`, `Papers.arxiv_2609_20366.walk3_88`,
    `Papers.arxiv_2609_20366.walk3_100`, `Papers.arxiv_2609_20366.walk3_106`,
    `Papers.arxiv_2609_20366.walk3_sharpness_mem_line`,
    `Papers.arxiv_2609_20366.walk3_sharpness_injective`,
    `Papers.arxiv_2609_20366.walk3_sharpness_collinear`,
    `Papers.arxiv_2609_20366.not_walk3_no_six_collinear`: six explicit collinear vertices of `walk3`
    on a line of direction `(3, 2, 1)`.
  - `Papers.arxiv_2609_20366.walk4_two`, `Papers.arxiv_2609_20366.walk4_three`,
    `Papers.arxiv_2609_20366.walk4_four`,
    `Papers.arxiv_2609_20366.walk4_sharpness_injective`,
    `Papers.arxiv_2609_20366.walk4_sharpness_collinear`,
    `Papers.arxiv_2609_20366.not_walk4_no_three_collinear`: three explicit collinear vertices of
    `walk4`.
- **Common morphic presentations and weak abelian avoidance (Section 5, Corollaries 12 and 13)**:
  - `Papers.arxiv_2609_20366.tau4`, `Papers.arxiv_2609_20366.w4`,
    `Papers.arxiv_2609_20366.w4_eq_returnStepIdx`,
    `Papers.arxiv_2609_20366.infBasisWalkPoints_w4_eq_walk4`,
    `Papers.arxiv_2609_20366.w4_avoids_weakAbelianCubes`,
    `Papers.arxiv_2609_20366.w3_avoids_weakAbelianSixthPowers`: letter-to-letter coding `τ_4`,
    step word `w_4 = τ_4(y)`, avoidance of weak abelian cubes by `w_4`, and avoidance of weak
    abelian sixth powers by `w_3`.
  - `Papers.arxiv_2609_20366.thetaMorphism`, `Papers.arxiv_2609_20366.piCoding`,
    `Papers.arxiv_2609_20366.hIntertwine`,
    `Papers.arxiv_2609_20366.isStrictlyProlongable_thetaMorphism`,
    `Papers.arxiv_2609_20366.isNonerasing_hIntertwine`,
    `Papers.arxiv_2609_20366.isPrimitive_thetaMorphism`,
    `Papers.arxiv_2609_20366.theta_h_comm`, `Papers.arxiv_2609_20366.pi_h_eq_tau3`,
    `Papers.arxiv_2609_20366.hIntertwine_applyInf_ySeq`,
    `Papers.arxiv_2609_20366.piCoding_comp_theta_fixedPoint_eq_w3`: `8`-letter primitive prolongable
    morphism `θ`, letter-to-letter coding `π`, intertwining morphism `H`, and identity
    `π(θ^ω(a)) = w_3`.
- **Conditional five-dimensional cyclic morphism (Section 6)**:
  - `Papers.arxiv_2609_20366.shallitAlpha`, `Papers.arxiv_2609_20366.isProlongable_shallitAlpha`,
    `Papers.arxiv_2609_20366.shallitAlpha_walk_no_three_collinear_of_avoids`: `14`-uniform cyclic
    morphism `α` on `Fin 5` and conditional `3`-collinearity avoidance of its induced walk in `ℕ^5`
    under weak abelian square avoidance of `α^ω(0)`.

## Source correspondence

- `shortversion9.tex`, Section 4 (remainder):
  - Theorem 9: `walk4`, `linearMap4`, `linearMap4_walk4`, `isStdBasisWalk_walk4`,
    `walk4_no_four_collinear`, `exists_walk4_no_four_collinear`.
  - Theorem 10: `equiv3`, `tau3Hom`, `w3`, `walk3`, `S3Point`, `isStdBasisWalk_walk3`,
    `no_four_collinear_S3Point`, `walk3_at_blockEnd`, `walk3_mem_union_translate`,
    `walk3_no_seven_collinear`, `exists_walk3_no_seven_collinear`.
  - Remark 11 (sharpness): `walk3_64` through `walk3_106`, `not_walk3_no_six_collinear`,
    `walk4_two` through `walk4_four`, `not_walk4_no_three_collinear`.
- `shortversion9.tex`, Section 5:
  - Codings `τ_4`, `τ_3` and Corollaries 12–13: `tau4`, `w4`, `w4_eq_returnStepIdx`,
    `infBasisWalkPoints_w4_eq_walk4`, `w4_avoids_weakAbelianCubes`,
    `w3_avoids_weakAbelianSixthPowers`.
  - Eight-letter primitive presentation: `thetaMorphism`, `piCoding`, `hIntertwine`,
    `isStrictlyProlongable_thetaMorphism`, `isNonerasing_hIntertwine`,
    `isPrimitive_thetaMorphism`, `theta_h_comm`, `pi_h_eq_tau3`, `hIntertwine_applyInf_ySeq`,
    `piCoding_comp_theta_fixedPoint_eq_w3`.
- `shortversion9.tex`, Section 6:
  `shallitAlpha`, `isProlongable_shallitAlpha`, `shallitAlpha_walk_no_three_collinear_of_avoids`.
-/

@[expose] public section

namespace Papers.arxiv_2609_20366

/-! ### Four-Dimensional Standard-Basis Walk -/

/-- Infinite standard-basis walk in `ℕ^4` whose `k`-th step follows `returnStepIdx k`. -/
noncomputable def walk4 (k : ℕ) : Fin 4 → ℕ :=
  infBasisWalkPoints returnStepIdx k

theorem walk4_def (k : ℕ) : walk4 k = infBasisWalkPoints returnStepIdx k := rfl

@[simp, grind =]
theorem walk4_zero : walk4 0 = 0 :=
  infBasisWalkPoints_zero returnStepIdx

theorem walk4_succ (k : ℕ) : walk4 (k + 1) = walk4 k + stdBasis 4 (returnStepIdx k) :=
  infBasisWalkPoints_succ returnStepIdx k

/-- Linear map `(Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)` sending the `r`-th standard basis vector `e_r`
to `dVecReal (r.1 + 1)`. -/
noncomputable def linearMap4 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ∑ r : Fin 4, x r • dVecReal (r.1 + 1)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

theorem linearMap4_def (x : Fin 4 → ℝ) :
    linearMap4 x = ∑ r : Fin 4, x r • dVecReal (r.1 + 1) := rfl

@[simp, grind =]
theorem linearMap4_single (r : Fin 4) (c : ℝ) :
    linearMap4 (Pi.single r c) = c • dVecReal (r.1 + 1) := by
  rw [linearMap4_def]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hsr
    simp [Pi.single_eq_of_ne hsr]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

@[simp, grind =]
theorem linearMap4_toRealVec_stdBasis (r : Fin 4) :
    linearMap4 (toRealVec (stdBasis 4 r)) = dVecReal (r.1 + 1) := by
  have hsingle : toRealVec (stdBasis 4 r) = Pi.single r (1 : ℝ) := by
    ext s
    simp [Pi.single_apply]
  rw [hsingle, linearMap4_single, one_smul]

private lemma ternaryAuxPoint_zero_vec : ternaryAuxPoint 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Under `linearMap4`, the `k`-th vertex of `walk4` maps to `(1 / 2) • R_{N_k}`. -/
theorem linearMap4_walk4 (k : ℕ) :
    linearMap4 (toRealVec (walk4 k)) = (1 / 2 : ℝ) • ternaryAuxPoint (coreEnum k) := by
  induction k with
  | zero =>
    simp [ternaryAuxPoint_zero_vec]
  | succ k ih =>
    rw [walk4_succ, toRealVec_add, map_add, ih, linearMap4_toRealVec_stdBasis]
    have hdisp := ternaryAuxPoint_coreEnum_sub_returnStepIdx k
    ext i
    have hdi := congrFun hdisp i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hdi ⊢
    linarith

/-- `walk4` is an infinite standard-basis walk in `ℕ^4`. -/
theorem isStdBasisWalk_walk4 : IsStdBasisWalk 4 walk4 :=
  isStdBasisWalk_infBasisWalkPoints returnStepIdx

private lemma half_ternaryAuxPoint_coreEnum_injective :
    Function.Injective (fun k ↦ (1 / 2 : ℝ) • ternaryAuxPoint (coreEnum k)) := by
  intro k₁ k₂ h
  have h2 := congrFun h 2
  simp only [Pi.smul_apply, smul_eq_mul, ternaryAuxPoint_two] at h2
  have hcast : (coreEnum k₁ : ℝ) = (coreEnum k₂ : ℝ) := by linarith
  exact coreEnum_strictMono.injective (Nat.cast_injective hcast)

private noncomputable def halfEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := (1 / 2 : ℝ) • v
  map_add' x y := smul_add _ x y
  map_smul' c x := smul_comm _ c x
  invFun v := (2 : ℝ) • v
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp

private lemma avoidsCollinear_half_ternaryAuxPoint_coreEnum :
    AvoidsCollinearPoints 4 (fun k ↦ (1 / 2 : ℝ) • ternaryAuxPoint (coreEnum k)) := by
  refine (avoidsCollinearPointsOn_linearEquiv_iff halfEquiv).mpr ?_
  have hinj : Function.Injective (fun k ↦ ternaryAuxPoint (coreEnum k)) :=
    ternaryAuxPoint_injective.comp coreEnum_strictMono.injective
  refine (avoidsCollinearPointsOn_iff_forall_injective hinj).mpr fun f hf ↦ ?_
  exact coreSet_no_four_collinear (coreEnum_strictMono.injective.comp hf)
    (fun i ↦ coreEnum_mem (f i))

/-- The four-dimensional walk `walk4` has no `4` collinear points. -/
theorem walk4_no_four_collinear : AvoidsCollinearPoints 4 (toRealVec ∘ walk4) := by
  have hcomp : linearMap4 ∘ (toRealVec ∘ walk4) =
      fun k ↦ (1 / 2 : ℝ) • ternaryAuxPoint (coreEnum k) :=
    funext linearMap4_walk4
  refine AvoidsCollinearPointsOn.of_linearMap linearMap4 ?_ ?_
  · rw [hcomp]
    exact half_ternaryAuxPoint_coreEnum_injective
  · rw [hcomp]
    exact avoidsCollinear_half_ternaryAuxPoint_coreEnum

/-- There exists an infinite standard-basis walk in `ℕ^4` with no `4` collinear points. -/
theorem exists_walk4_no_four_collinear :
    ∃ P : ℕ → (Fin 4 → ℕ), IsStdBasisWalk 4 P ∧ AvoidsCollinearPoints 4 (toRealVec ∘ P) :=
  ⟨walk4, isStdBasisWalk_walk4, walk4_no_four_collinear⟩

/-! ### Three-Dimensional Standard-Basis Walk -/

/-- Explicit invertible linear map on `ℝ^3` sending `d_1, d_2, d_3, d_4` to
`e_0, e_1, e_0 + e_2, e_1 + e_2`, respectively. -/
noncomputable def equiv3 : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![(2 * v 0 + v 2) / 3, (-v 0 + 3 * v 1 + v 2) / 6, (-v 0 - 3 * v 1 + v 2) / 6]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  invFun u := ![u 0 - u 1 - u 2, u 1 - u 2, u 0 + 2 * u 1 + 2 * u 2]
  left_inv v := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv u := by
    ext i
    fin_cases i <;> simp <;> ring

theorem equiv3_apply (v : Fin 3 → ℝ) :
    equiv3 v =
      ![(2 * v 0 + v 2) / 3, (-v 0 + 3 * v 1 + v 2) / 6, (-v 0 - 3 * v 1 + v 2) / 6] :=
  rfl

theorem equiv3_symm_apply (u : Fin 3 → ℝ) :
    equiv3.symm u = ![u 0 - u 1 - u 2, u 1 - u 2, u 0 + 2 * u 1 + 2 * u 2] :=
  rfl

@[simp]
theorem equiv3_vec (x y z : ℝ) :
    equiv3 ![x, y, z] =
      ![(2 * x + z) / 3, (-x + 3 * y + z) / 6, (-x - 3 * y + z) / 6] :=
  rfl

@[simp]
theorem equiv3_symm_vec (u v w : ℝ) :
    equiv3.symm ![u, v, w] = ![u - v - w, v - w, u + 2 * v + 2 * w] :=
  rfl

/-- `equiv3` sends `d_1 = (1, 0, 1)` to `e_0 = (1, 0, 0)`. -/
theorem equiv3_dVecReal_one : equiv3 (dVecReal 1) = ![(1 : ℝ), 0, 0] := by
  rw [equiv3_apply]
  ext i
  fin_cases i <;> norm_num

/-- `equiv3` sends `d_2 = (-1, 1, 2)` to `e_1 = (0, 1, 0)`. -/
theorem equiv3_dVecReal_two : equiv3 (dVecReal 2) = ![(0 : ℝ), 1, 0] := by
  rw [equiv3_apply]
  ext i
  fin_cases i <;> norm_num

/-- `equiv3` sends `d_3 = (0, -1, 3)` to `e_0 + e_2 = (1, 0, 1)`. -/
theorem equiv3_dVecReal_three : equiv3 (dVecReal 3) = ![(1 : ℝ), 0, 1] := by
  rw [equiv3_apply]
  ext i
  fin_cases i <;> norm_num

/-- `equiv3` sends `d_4 = (-2, 0, 4)` to `e_1 + e_2 = (0, 1, 1)`. -/
theorem equiv3_dVecReal_four : equiv3 (dVecReal 4) = ![(0 : ℝ), 1, 1] := by
  rw [equiv3_apply]
  ext i
  fin_cases i <;> norm_num

/-- Non-erasing subdivision morphism `τ_3 : Fin 5 → (Fin 3)^*` mapping `0 ↦ [0]`, `1 ↦ [1]`,
`2 ↦ [2, 0]`, `3 ↦ [2, 1]`, and `4 ↦ [2, 1]`. -/
def tau3Hom : WordHom (Fin 5) (Fin 3) where
  map j :=
    match j with
    | 0 => [0]
    | 1 => [1]
    | 2 => [2, 0]
    | 3 => [2, 1]
    | 4 => [2, 1]

theorem tau3Hom_def (j : Fin 5) :
    tau3Hom.map j =
      match j with
      | 0 => [0]
      | 1 => [1]
      | 2 => [2, 0]
      | 3 => [2, 1]
      | 4 => [2, 1] :=
  rfl

@[simp, grind =] theorem tau3Hom_map_zero : tau3Hom.map 0 = [0] := rfl
@[simp, grind =] theorem tau3Hom_map_one : tau3Hom.map 1 = [1] := rfl
@[simp, grind =] theorem tau3Hom_map_two : tau3Hom.map 2 = [2, 0] := rfl
@[simp, grind =] theorem tau3Hom_map_three : tau3Hom.map 3 = [2, 1] := rfl
@[simp, grind =] theorem tau3Hom_map_four : tau3Hom.map 4 = [2, 1] := rfl

/-- `tau3Hom` is non-erasing. -/
theorem isNonerasing_tau3Hom : tau3Hom.IsNonerasing := by
  rw [WordHom.isNonerasing_iff]
  decide

/-- The three-letter right-infinite step word `w_3 = τ_3(y)`. -/
def w3 (n : ℕ) : Fin 3 :=
  tau3Hom.applyInf isNonerasing_tau3Hom ySeq n

theorem w3_def (n : ℕ) : w3 n = tau3Hom.applyInf isNonerasing_tau3Hom ySeq n := rfl

/-- Infinite standard-basis walk in `ℕ^3` driven by `w3`. -/
def walk3 (n : ℕ) : Fin 3 → ℕ :=
  infBasisWalkPoints w3 n

theorem walk3_def (n : ℕ) : walk3 n = infBasisWalkPoints w3 n := rfl

@[simp, grind =]
theorem walk3_zero : walk3 0 = 0 :=
  infBasisWalkPoints_zero w3

theorem walk3_succ (n : ℕ) : walk3 (n + 1) = walk3 n + stdBasis 3 (w3 n) :=
  infBasisWalkPoints_succ w3 n

/-- Macro-step point `S_k = equiv3 ((1 / 2) • R_{N_k}) ∈ ℝ^3`. -/
noncomputable def S3Point (k : ℕ) : Fin 3 → ℝ :=
  equiv3 ((1 / 2 : ℝ) • ternaryAuxPoint (coreEnum k))

theorem S3Point_def (k : ℕ) :
    S3Point k = equiv3 ((1 / 2 : ℝ) • ternaryAuxPoint (coreEnum k)) :=
  rfl

/-- `walk3` is an infinite standard-basis walk in `ℕ^3`. -/
theorem isStdBasisWalk_walk3 : IsStdBasisWalk 3 walk3 :=
  isStdBasisWalk_infBasisWalkPoints w3

/-- No `4` macro-step points `S3Point k` are collinear. -/
theorem no_four_collinear_S3Point : AvoidsCollinearPoints 4 S3Point :=
  (avoidsCollinearPointsOn_linearEquiv_iff equiv3).mpr avoidsCollinear_half_ternaryAuxPoint_coreEnum

private lemma infBasisWalkPoints_add_eq {d : ℕ} (w : ℕ → Fin d) (m l : ℕ) :
    infBasisWalkPoints w (m + l) =
      infBasisWalkPoints w m + fun a ↦ (List.infSlice w m l).count a := by
  ext a
  simp only [infBasisWalkPoints_apply, Pi.add_apply, List.infPrefix_add, List.count_append]

private lemma S3Point_succ_eq (k : ℕ) :
    S3Point (k + 1) = S3Point k + equiv3 (dVecReal ((returnStepIdx k : ℕ) + 1)) := by
  have hsub := ternaryAuxPoint_coreEnum_sub_returnStepIdx k
  have hhalf : (1 / 2 : ℝ) • ternaryAuxPoint (coreEnum (k + 1)) =
      (1 / 2 : ℝ) • ternaryAuxPoint (coreEnum k) + dVecReal ((returnStepIdx k : ℕ) + 1) := by
    ext i
    have hi := congrFun hsub i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  rw [S3Point_def, S3Point_def, hhalf, map_add]

/-- At each `τ_3`-block boundary `tau3Hom.blockEnd ySeq k`, `walk3` reaches `S3Point k`. -/
theorem walk3_at_blockEnd (k : ℕ) :
    toRealVec (walk3 (tau3Hom.blockEnd ySeq k)) = S3Point k := by
  induction k with
  | zero =>
    simp [S3Point_def, ternaryAuxPoint_zero_vec]
  | succ k ih =>
    rw [WordHom.blockEnd_succ, walk3_def, infBasisWalkPoints_add_eq, ← walk3_def,
      toRealVec_add, ih, S3Point_succ_eq]
    have hslice : List.infSlice w3 (tau3Hom.blockEnd ySeq k) (tau3Hom.map (ySeq k)).length =
        tau3Hom.map (ySeq k) := by
      simpa only [funext w3_def] using
        WordHom.infSlice_applyInf_block tau3Hom isNonerasing_tau3Hom ySeq k
    rw [hslice, returnStepIdx_eq_ySeq]
    congr 1
    generalize ySeq k = y
    fin_cases y <;>
      · ext i
        fin_cases i <;> simp [equiv3_apply] <;> norm_num

/-- Every vertex of `walk3` lies in `Set.range S3Point` or its translate by `e_2 = (0, 0, 1)`. -/
theorem walk3_mem_union_translate (n : ℕ) :
    toRealVec (walk3 n) ∈
      Set.range S3Point ∪ ((Pi.single (2 : Fin 3) (1 : ℝ) + ·) '' Set.range S3Point) := by
  obtain ⟨k, j, hj, rfl⟩ := WordHom.exists_blockEnd_add_eq isNonerasing_tau3Hom ySeq n
  rcases eq_or_ne j 0 with rfl | hj0
  · left
    simpa only [Nat.add_zero] using ⟨k, (walk3_at_blockEnd k).symm⟩
  · right
    have hlen_le : ∀ y : Fin 5, (tau3Hom.map y).length ≤ 2 := by decide
    have hj1 : j = 1 := by
      have hle := hlen_le (ySeq k)
      omega
    subst hj1
    have hw_first : w3 (tau3Hom.blockEnd ySeq k) = 2 := by
      rw [w3_def, WordHom.applyInf_blockEnd tau3Hom isNonerasing_tau3Hom ySeq k]
      generalize hy : ySeq k = y at hj ⊢
      fin_cases y <;> simp_all
    have hstep : toRealVec (stdBasis 3 2) = Pi.single (2 : Fin 3) (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    refine ⟨S3Point k, ⟨k, rfl⟩, ?_⟩
    rw [walk3_succ, toRealVec_add, walk3_at_blockEnd, hw_first, hstep, add_comm]

private lemma collinear_image_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Collinear ℝ s) (v₀ : E) :
    Collinear ℝ ((fun x ↦ x - v₀) '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  obtain ⟨p₀, v, hv⟩ := hs
  refine ⟨p₀ - v₀, v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by simp [vadd_eq_add, add_sub_assoc]⟩

/-- The three-dimensional walk `walk3` has no `7` collinear points. -/
theorem walk3_no_seven_collinear : AvoidsCollinearPoints 7 (toRealVec ∘ walk3) := by
  classical
  intro S hcard hsub hcol
  let S₁ : Finset (Fin 3 → ℝ) := S.filter (· ∈ Set.range S3Point)
  let S₂ : Finset (Fin 3 → ℝ) := S.filter (· ∉ Set.range S3Point)
  have hsum : S₁.card + S₂.card = 7 := by
    rw [← hcard]
    exact S.card_filter_add_card_filter_not (· ∈ Set.range S3Point)
  rcases (by omega : 4 ≤ S₁.card ∨ 4 ≤ S₂.card) with h1 | h2
  · obtain ⟨T, hTS₁, hTcard⟩ := Finset.exists_subset_card_eq h1
    have hTsub : (T : Set (Fin 3 → ℝ)) ⊆ Set.range S3Point := by
      intro x hx
      exact (Finset.mem_filter.mp (hTS₁ hx)).2
    have hTcol : Collinear ℝ (T : Set (Fin 3 → ℝ)) :=
      hcol.subset ((Finset.coe_subset.mpr (hTS₁.trans (Finset.filter_subset _ S))))
    exact no_four_collinear_S3Point T hTcard hTsub hTcol
  · obtain ⟨T, hTS₂, hTcard⟩ := Finset.exists_subset_card_eq h2
    let e₂ : Fin 3 → ℝ := Pi.single (2 : Fin 3) (1 : ℝ)
    let T' : Finset (Fin 3 → ℝ) := T.image (fun x ↦ x - e₂)
    have hT'card : T'.card = 4 := by
      rw [Finset.card_image_of_injective _ sub_left_injective, hTcard]
    have hT'sub : (T' : Set (Fin 3 → ℝ)) ⊆ Set.range S3Point := by
      simp only [T', Finset.coe_image]
      rintro _ ⟨x, hxT, rfl⟩
      have hxS₂ := Finset.mem_filter.mp (hTS₂ hxT)
      obtain ⟨n, rfl⟩ := hsub hxS₂.1
      rcases walk3_mem_union_translate n with hmem1 | ⟨p, hp, hp_eq⟩
      · exact absurd hmem1 hxS₂.2
      · change (toRealVec (walk3 n)) - e₂ ∈ Set.range S3Point
        rw [← hp_eq, add_sub_cancel_left]
        exact hp
    have hTcol : Collinear ℝ (T : Set (Fin 3 → ℝ)) :=
      hcol.subset ((Finset.coe_subset.mpr (hTS₂.trans (Finset.filter_subset _ S))))
    have hT'col : Collinear ℝ (T' : Set (Fin 3 → ℝ)) := by
      simpa only [T', Finset.coe_image] using collinear_image_sub hTcol e₂
    exact no_four_collinear_S3Point T' hT'card hT'sub hT'col

/-- There exists an infinite standard-basis walk in `ℕ^3` with no `7` collinear points. -/
theorem exists_walk3_no_seven_collinear :
    ∃ P : ℕ → (Fin 3 → ℕ), IsStdBasisWalk 3 P ∧ AvoidsCollinearPoints 7 (toRealVec ∘ P) :=
  ⟨walk3, isStdBasisWalk_walk3, walk3_no_seven_collinear⟩

/-! ### Sharpness of Collinearity Bounds in Dimensions 3 and 4 -/

private def w3ChunkA : List (Fin 3) :=
  tau3Hom.expand (phiMorphism.expand (phiMorphism.expand [0, 1, 0, 0, 2]))

private def w3ChunkB : List (Fin 3) :=
  tau3Hom.expand (phiMorphism.expand (phiMorphism.expand [0, 0, 1, 0, 1]))

private def w3ChunkC : List (Fin 3) :=
  tau3Hom.expand (phiMorphism.expand (phiMorphism.expand [0, 3, 4, 0, 1]))

private lemma length_w3ChunkA : w3ChunkA.length = 50 := by decide

private lemma length_w3ChunkB : w3ChunkB.length = 43 := by decide

private lemma length_w3ChunkC : w3ChunkC.length = 69 := by decide

private lemma expand_iter_five_eq_chunks :
    tau3Hom.expand (phiMorphism.iter 0 5) = w3ChunkA ++ w3ChunkB ++ w3ChunkC := by
  have hiter3 : phiMorphism.iter 0 3 =
      ([0, 1, 0, 0, 2] : List (Fin 5)) ++ [0, 0, 1, 0, 1] ++ [0, 3, 4, 0, 1] := by
    decide
  rw [WordHom.iter_succ, WordHom.iter_succ, hiter3]
  simp only [WordHom.expand_append, w3ChunkA, w3ChunkB, w3ChunkC]

private lemma infPrefix_w3_162 :
    List.infPrefix w3 162 = w3ChunkA ++ w3ChunkB ++ w3ChunkC := by
  have hy : List.infPrefix ySeq (phiMorphism.iter 0 5).length = phiMorphism.iter 0 5 := by
    rw [ySeq_def]
    exact WordHom.infPrefix_fixedPoint_length_iter phiMorphism isStrictlyProlongable_phiMorphism 5
  have hw := WordHom.infPrefix_applyInf_length_expand tau3Hom isNonerasing_tau3Hom ySeq
    (phiMorphism.iter 0 5).length
  rw [hy, expand_iter_five_eq_chunks] at hw
  have hlen : (w3ChunkA ++ w3ChunkB ++ w3ChunkC).length = 162 := by
    simp only [List.length_append, length_w3ChunkA, length_w3ChunkB, length_w3ChunkC]
  rw [hlen] at hw
  simpa only [funext w3_def] using hw

private lemma walk3_eq_of_mid_chunk {n c0 c1 c2 : ℕ} (hlo : 50 ≤ n) (hhi : n ≤ 93)
    (h0 : w3ChunkA.count 0 + (w3ChunkB.take (n - 50)).count 0 = c0)
    (h1 : w3ChunkA.count 1 + (w3ChunkB.take (n - 50)).count 1 = c1)
    (h2 : w3ChunkA.count 2 + (w3ChunkB.take (n - 50)).count 2 = c2) :
    walk3 n = ![c0, c1, c2] := by
  have hn162 : n ≤ 162 := by omega
  have htake_pre : List.infPrefix w3 n = (w3ChunkA ++ w3ChunkB ++ w3ChunkC).take n := by
    rw [← infPrefix_w3_162, List.infPrefix_take, Nat.min_eq_left hn162]
  have htake_ab : (w3ChunkA ++ w3ChunkB ++ w3ChunkC).take n =
      w3ChunkA ++ w3ChunkB.take (n - 50) := by
    have hlenAB : n ≤ (w3ChunkA ++ w3ChunkB).length := by
      simp only [List.length_append, length_w3ChunkA, length_w3ChunkB]; omega
    have hadd : n = w3ChunkA.length + (n - 50) := by rw [length_w3ChunkA]; omega
    rw [List.take_append_of_le_length hlenAB]
    conv_lhs => rw [hadd]
    rw [List.take_append]
    simp
  ext a
  rw [walk3_def, infBasisWalkPoints_apply, htake_pre, htake_ab, List.count_append]
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

private lemma walk3_eq_of_last_chunk {n c0 c1 c2 : ℕ} (hlo : 93 ≤ n) (hhi : n ≤ 162)
    (h0 : w3ChunkA.count 0 + w3ChunkB.count 0 + (w3ChunkC.take (n - 93)).count 0 = c0)
    (h1 : w3ChunkA.count 1 + w3ChunkB.count 1 + (w3ChunkC.take (n - 93)).count 1 = c1)
    (h2 : w3ChunkA.count 2 + w3ChunkB.count 2 + (w3ChunkC.take (n - 93)).count 2 = c2) :
    walk3 n = ![c0, c1, c2] := by
  have htake_pre : List.infPrefix w3 n = (w3ChunkA ++ w3ChunkB ++ w3ChunkC).take n := by
    rw [← infPrefix_w3_162, List.infPrefix_take, Nat.min_eq_left hhi]
  have htake_abc : (w3ChunkA ++ w3ChunkB ++ w3ChunkC).take n =
      w3ChunkA ++ w3ChunkB ++ w3ChunkC.take (n - 93) := by
    have hadd : n = (w3ChunkA ++ w3ChunkB).length + (n - 93) := by
      simp only [List.length_append, length_w3ChunkA, length_w3ChunkB]; omega
    conv_lhs => rw [hadd]
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  ext a
  rw [walk3_def, infBasisWalkPoints_apply, htake_pre, htake_abc, List.count_append,
    List.count_append]
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-- Vertex of `walk3` at step `64`: `(38, 13, 13)`. -/
theorem walk3_64 : walk3 64 = ![38, 13, 13] :=
  walk3_eq_of_mid_chunk (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Vertex of `walk3` at step `70`: `(41, 15, 14)`. -/
theorem walk3_70 : walk3 70 = ![41, 15, 14] :=
  walk3_eq_of_mid_chunk (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Vertex of `walk3` at step `82`: `(47, 19, 16)`. -/
theorem walk3_82 : walk3 82 = ![47, 19, 16] :=
  walk3_eq_of_mid_chunk (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Vertex of `walk3` at step `88`: `(50, 21, 17)`. -/
theorem walk3_88 : walk3 88 = ![50, 21, 17] :=
  walk3_eq_of_mid_chunk (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Vertex of `walk3` at step `100`: `(56, 25, 19)`. -/
theorem walk3_100 : walk3 100 = ![56, 25, 19] :=
  walk3_eq_of_last_chunk (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Vertex of `walk3` at step `106`: `(59, 27, 20)`. -/
theorem walk3_106 : walk3 106 = ![59, 27, 20] :=
  walk3_eq_of_last_chunk (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Each of the six vertices of `walk3` at times `64, 70, 82, 88, 100, 106` lies on the line
`(38, 13, 13) + ℝ • (3, 2, 1)`. -/
theorem walk3_sharpness_mem_line (i : Fin 6) :
    ∃ t : ℝ, toRealVec (walk3 (![64, 70, 82, 88, 100, 106] i)) =
      ![(38 : ℝ), 13, 13] + t • ![(3 : ℝ), 2, 1] := by
  fin_cases i
  · refine ⟨0, ?_⟩
    change toRealVec (walk3 64) = _
    rw [walk3_64]; ext j; fin_cases j <;> norm_num
  · refine ⟨1, ?_⟩
    change toRealVec (walk3 70) = _
    rw [walk3_70]; ext j; fin_cases j <;> norm_num
  · refine ⟨3, ?_⟩
    change toRealVec (walk3 82) = _
    rw [walk3_82]; ext j; fin_cases j <;> norm_num
  · refine ⟨4, ?_⟩
    change toRealVec (walk3 88) = _
    rw [walk3_88]; ext j; fin_cases j <;> norm_num
  · refine ⟨6, ?_⟩
    change toRealVec (walk3 100) = _
    rw [walk3_100]; ext j; fin_cases j <;> norm_num
  · refine ⟨7, ?_⟩
    change toRealVec (walk3 106) = _
    rw [walk3_106]; ext j; fin_cases j <;> norm_num

/-- The six vertices of `walk3` at times `64, 70, 82, 88, 100, 106` are pairwise distinct. -/
theorem walk3_sharpness_injective :
    Function.Injective ((toRealVec ∘ walk3) ∘ (![64, 70, 82, 88, 100, 106] : Fin 6 → ℕ)) := by
  refine isStdBasisWalk_walk3.injective_toRealVec.comp ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The six vertices of `walk3` at times `64, 70, 82, 88, 100, 106` are collinear in `ℝ^3`. -/
theorem walk3_sharpness_collinear :
    Collinear ℝ (Set.range ((toRealVec ∘ walk3) ∘ (![64, 70, 82, 88, 100, 106] : Fin 6 → ℕ))) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![(38 : ℝ), 13, 13], ![(3 : ℝ), 2, 1], ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨t, ht⟩ := walk3_sharpness_mem_line i
  exact ⟨t, by simpa only [Function.comp_apply, vadd_eq_add, add_comm] using ht⟩

/-- `walk3` does not avoid `6` collinear points. -/
theorem not_walk3_no_six_collinear : ¬ AvoidsCollinearPoints 6 (toRealVec ∘ walk3) :=
  fun h ↦ avoidsCollinearPointsOn_iff_forall_fin_injective.mp h
    ![64, 70, 82, 88, 100, 106] walk3_sharpness_injective walk3_sharpness_collinear

private lemma returnStepIdx_first_four :
    returnStepIdx 0 = 0 ∧ returnStepIdx 1 = 1 ∧ returnStepIdx 2 = 0 ∧ returnStepIdx 3 = 0 := by
  have hiter2 : phiMorphism.iter 0 2 = [0, 1, 0, 0, 2, 0] := by decide
  have hlen : 4 ≤ (phiMorphism.iter 0 2).length := by rw [hiter2]; decide
  have hy0 : ySeq 0 = 0 := by
    rw [ySeq_def, WordHom.fixedPoint_eq_getElem isStrictlyProlongable_phiMorphism
      (Nat.lt_of_lt_of_le (by decide : 0 < 4) hlen)]
    simp only [hiter2]; rfl
  have hy1 : ySeq 1 = 1 := by
    rw [ySeq_def, WordHom.fixedPoint_eq_getElem isStrictlyProlongable_phiMorphism
      (Nat.lt_of_lt_of_le (by decide : 1 < 4) hlen)]
    simp only [hiter2]; rfl
  have hy2 : ySeq 2 = 0 := by
    rw [ySeq_def, WordHom.fixedPoint_eq_getElem isStrictlyProlongable_phiMorphism
      (Nat.lt_of_lt_of_le (by decide : 2 < 4) hlen)]
    simp only [hiter2]; rfl
  have hy3 : ySeq 3 = 0 := by
    rw [ySeq_def, WordHom.fixedPoint_eq_getElem isStrictlyProlongable_phiMorphism
      (Nat.lt_of_lt_of_le (by decide : 3 < 4) hlen)]
    simp only [hiter2]; rfl
  exact ⟨by rw [returnStepIdx_eq_ySeq, hy0], by rw [returnStepIdx_eq_ySeq, hy1],
    by rw [returnStepIdx_eq_ySeq, hy2], by rw [returnStepIdx_eq_ySeq, hy3]⟩

/-- Vertex of `walk4` at step `2`: `(1, 1, 0, 0)`. -/
theorem walk4_two : walk4 2 = ![1, 1, 0, 0] := by
  obtain ⟨h0, h1, -, -⟩ := returnStepIdx_first_four
  rw [walk4_succ 1, walk4_succ 0, walk4_zero, h0, h1]
  ext i
  fin_cases i <;> simp

/-- Vertex of `walk4` at step `3`: `(2, 1, 0, 0)`. -/
theorem walk4_three : walk4 3 = ![2, 1, 0, 0] := by
  obtain ⟨-, -, h2, -⟩ := returnStepIdx_first_four
  rw [walk4_succ 2, walk4_two, h2]
  ext i
  fin_cases i <;> simp

/-- Vertex of `walk4` at step `4`: `(3, 1, 0, 0)`. -/
theorem walk4_four : walk4 4 = ![3, 1, 0, 0] := by
  obtain ⟨-, -, -, h3⟩ := returnStepIdx_first_four
  rw [walk4_succ 3, walk4_three, h3]
  ext i
  fin_cases i <;> simp

/-- The three vertices of `walk4` at times `2, 3, 4` are pairwise distinct. -/
theorem walk4_sharpness_injective :
    Function.Injective ((toRealVec ∘ walk4) ∘ (![2, 3, 4] : Fin 3 → ℕ)) := by
  refine isStdBasisWalk_walk4.injective_toRealVec.comp ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The three vertices of `walk4` at times `2, 3, 4` are collinear in `ℝ^4`. -/
theorem walk4_sharpness_collinear :
    Collinear ℝ (Set.range ((toRealVec ∘ walk4) ∘ (![2, 3, 4] : Fin 3 → ℕ))) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![(1 : ℝ), 1, 0, 0], ![(1 : ℝ), 0, 0, 0], ?_⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · refine ⟨0, ?_⟩
    change toRealVec (walk4 2) = (0 : ℝ) • ![(1 : ℝ), 0, 0, 0] +ᵥ ![(1 : ℝ), 1, 0, 0]
    rw [walk4_two]; ext j; fin_cases j <;> norm_num
  · refine ⟨1, ?_⟩
    change toRealVec (walk4 3) = (1 : ℝ) • ![(1 : ℝ), 0, 0, 0] +ᵥ ![(1 : ℝ), 1, 0, 0]
    rw [walk4_three]; ext j; fin_cases j <;> norm_num
  · refine ⟨2, ?_⟩
    change toRealVec (walk4 4) = (2 : ℝ) • ![(1 : ℝ), 0, 0, 0] +ᵥ ![(1 : ℝ), 1, 0, 0]
    rw [walk4_four]; ext j; fin_cases j <;> norm_num

/-- `walk4` does not avoid `3` collinear points. -/
theorem not_walk4_no_three_collinear : ¬ AvoidsCollinearPoints 3 (toRealVec ∘ walk4) :=
  fun h ↦ avoidsCollinearPointsOn_iff_forall_fin_injective.mp h
    ![2, 3, 4] walk4_sharpness_injective walk4_sharpness_collinear

/-! ### Common Morphic Presentations and Weak Abelian Avoidance -/

/-- Letter-to-letter coding `τ_4 : Fin 5 → Fin 4` mapping `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2`, `3 ↦ 3`,
and `4 ↦ 3`. -/
def tau4 (j : Fin 5) : Fin 4 :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 3

theorem tau4_def (j : Fin 5) :
    tau4 j =
      match j with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 3 :=
  rfl

@[simp, grind =] theorem tau4_zero : tau4 0 = 0 := rfl
@[simp, grind =] theorem tau4_one : tau4 1 = 1 := rfl
@[simp, grind =] theorem tau4_two : tau4 2 = 2 := rfl
@[simp, grind =] theorem tau4_three : tau4 3 = 3 := rfl
@[simp, grind =] theorem tau4_four : tau4 4 = 3 := rfl

/-- The four-letter right-infinite step word `w_4 = τ_4(y)`. -/
def w4 (n : ℕ) : Fin 4 :=
  tau4 (ySeq n)

theorem w4_def (n : ℕ) : w4 n = tau4 (ySeq n) := rfl

/-- The morphic coding `w4` coincides with the zero-based return step sequence `returnStepIdx`. -/
theorem w4_eq_returnStepIdx : w4 = returnStepIdx := by
  funext k
  rw [w4_def, returnStepIdx_eq_ySeq]
  generalize ySeq k = y
  fin_cases y <;> rfl

/-- The lattice walk generated by `w4` equals `walk4`. -/
theorem infBasisWalkPoints_w4_eq_walk4 : infBasisWalkPoints w4 = walk4 := by
  funext k
  rw [walk4_def, w4_eq_returnStepIdx]

/-- The infinite word `w4 = τ_4(φ^ω(0))` avoids weak abelian cubes. -/
theorem w4_avoids_weakAbelianCubes : InfAvoidsWeakAbelianPower 3 w4 := by
  rw [← avoidsCollinear_infBasisWalkPoints_iff (by decide : 1 ≤ 3) w4,
    infBasisWalkPoints_w4_eq_walk4]
  exact walk4_no_four_collinear

/-- The infinite word `w3 = τ_3(φ^ω(0))` avoids weak abelian sixth powers. -/
theorem w3_avoids_weakAbelianSixthPowers : InfAvoidsWeakAbelianPower 6 w3 := by
  rw [← avoidsCollinear_infBasisWalkPoints_iff (by decide : 1 ≤ 6) w3,
    ← funext walk3_def]
  exact walk3_no_seven_collinear

/-- Eight-letter endomorphism `θ` on `Fin 8` (`a, …, h` encoded as `0, …, 7`):
`0 ↦ [0, 1]`, `1 ↦ [0, 0, 2, 3, 0]`, `2 ↦ [0]`, `3 ↦ [4, 5, 6, 7]`, `4 ↦ [0]`,
`5 ↦ [0, 2, 3, 2, 3, 6, 7]`, `6 ↦ [0]`, `7 ↦ [4, 5, 2, 3, 2, 3, 0]`. -/
def thetaMorphism : WordHom (Fin 8) (Fin 8) where
  map a :=
    match a with
    | 0 => [0, 1]
    | 1 => [0, 0, 2, 3, 0]
    | 2 => [0]
    | 3 => [4, 5, 6, 7]
    | 4 => [0]
    | 5 => [0, 2, 3, 2, 3, 6, 7]
    | 6 => [0]
    | 7 => [4, 5, 2, 3, 2, 3, 0]

theorem thetaMorphism_def (a : Fin 8) :
    thetaMorphism.map a =
      match a with
      | 0 => [0, 1]
      | 1 => [0, 0, 2, 3, 0]
      | 2 => [0]
      | 3 => [4, 5, 6, 7]
      | 4 => [0]
      | 5 => [0, 2, 3, 2, 3, 6, 7]
      | 6 => [0]
      | 7 => [4, 5, 2, 3, 2, 3, 0] :=
  rfl

@[simp, grind =] theorem thetaMorphism_map_zero : thetaMorphism.map 0 = [0, 1] := rfl
@[simp, grind =] theorem thetaMorphism_map_one : thetaMorphism.map 1 = [0, 0, 2, 3, 0] := rfl
@[simp, grind =] theorem thetaMorphism_map_two : thetaMorphism.map 2 = [0] := rfl
@[simp, grind =] theorem thetaMorphism_map_three : thetaMorphism.map 3 = [4, 5, 6, 7] := rfl
@[simp, grind =] theorem thetaMorphism_map_four : thetaMorphism.map 4 = [0] := rfl
@[simp, grind =]
theorem thetaMorphism_map_five : thetaMorphism.map 5 = [0, 2, 3, 2, 3, 6, 7] := rfl
@[simp, grind =] theorem thetaMorphism_map_six : thetaMorphism.map 6 = [0] := rfl
@[simp, grind =]
theorem thetaMorphism_map_seven : thetaMorphism.map 7 = [4, 5, 2, 3, 2, 3, 0] := rfl

/-- Letter-to-letter coding `π : Fin 8 → Fin 3` mapping `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2`, `3 ↦ 0`,
`4 ↦ 2`, `5 ↦ 1`, `6 ↦ 2`, and `7 ↦ 1`. -/
def piCoding (a : Fin 8) : Fin 3 :=
  match a with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 2
  | 5 => 1
  | 6 => 2
  | 7 => 1

theorem piCoding_def (a : Fin 8) :
    piCoding a =
      match a with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 0
      | 4 => 2
      | 5 => 1
      | 6 => 2
      | 7 => 1 :=
  rfl

@[simp, grind =] theorem piCoding_zero : piCoding 0 = 0 := rfl
@[simp, grind =] theorem piCoding_one : piCoding 1 = 1 := rfl
@[simp, grind =] theorem piCoding_two : piCoding 2 = 2 := rfl
@[simp, grind =] theorem piCoding_three : piCoding 3 = 0 := rfl
@[simp, grind =] theorem piCoding_four : piCoding 4 = 2 := rfl
@[simp, grind =] theorem piCoding_five : piCoding 5 = 1 := rfl
@[simp, grind =] theorem piCoding_six : piCoding 6 = 2 := rfl
@[simp, grind =] theorem piCoding_seven : piCoding 7 = 1 := rfl

/-- Intertwining word homomorphism `H : Fin 5 → (Fin 8)^*` given by `0 ↦ [0]`, `1 ↦ [1]`,
`2 ↦ [2, 3]`, `3 ↦ [4, 5]`, and `4 ↦ [6, 7]`. -/
def hIntertwine : WordHom (Fin 5) (Fin 8) where
  map j :=
    match j with
    | 0 => [0]
    | 1 => [1]
    | 2 => [2, 3]
    | 3 => [4, 5]
    | 4 => [6, 7]

theorem hIntertwine_def (j : Fin 5) :
    hIntertwine.map j =
      match j with
      | 0 => [0]
      | 1 => [1]
      | 2 => [2, 3]
      | 3 => [4, 5]
      | 4 => [6, 7] :=
  rfl

@[simp, grind =] theorem hIntertwine_map_zero : hIntertwine.map 0 = [0] := rfl
@[simp, grind =] theorem hIntertwine_map_one : hIntertwine.map 1 = [1] := rfl
@[simp, grind =] theorem hIntertwine_map_two : hIntertwine.map 2 = [2, 3] := rfl
@[simp, grind =] theorem hIntertwine_map_three : hIntertwine.map 3 = [4, 5] := rfl
@[simp, grind =] theorem hIntertwine_map_four : hIntertwine.map 4 = [6, 7] := rfl

/-- `thetaMorphism` is strictly prolongable at `0` (`a`). -/
theorem isStrictlyProlongable_thetaMorphism : thetaMorphism.IsStrictlyProlongable 0 :=
  ⟨by rw [WordHom.isNonerasing_iff]; decide, [1], by decide, rfl⟩

/-- `hIntertwine` is non-erasing. -/
theorem isNonerasing_hIntertwine : hIntertwine.IsNonerasing := by
  rw [WordHom.isNonerasing_iff]
  decide

/-- `thetaMorphism` is primitive (every letter reaches all eight letters in `4` steps). -/
theorem isPrimitive_thetaMorphism : thetaMorphism.IsPrimitiveMorphism :=
  WordHom.isPrimitiveMorphism_of_stepLetters (m := 4) (by decide) (by decide)

/-- Intertwining relation `θ(H(j)) = H(φ(j))` for all `j : Fin 5`. -/
theorem theta_h_comm (j : Fin 5) :
    thetaMorphism.expand (hIntertwine.map j) = hIntertwine.expand (phiMorphism.map j) := by
  revert j
  decide

/-- Coding factorization `(WordHom.ofFun piCoding).comp hIntertwine = tau3Hom` (`π ∘ H = τ_3`). -/
theorem pi_h_eq_tau3 : (WordHom.ofFun piCoding).comp hIntertwine = tau3Hom := by
  ext j
  fin_cases j <;> rfl

/-- Applying `hIntertwine` to `ySeq = φ^ω(0)` yields the unique fixed point `θ^ω(0)`. -/
theorem hIntertwine_applyInf_ySeq :
    hIntertwine.applyInf isNonerasing_hIntertwine ySeq =
      thetaMorphism.fixedPoint isStrictlyProlongable_thetaMorphism :=
  WordHom.applyInf_fixedPoint_of_comm hIntertwine
    isStrictlyProlongable_phiMorphism isStrictlyProlongable_thetaMorphism
    isNonerasing_hIntertwine theta_h_comm ⟨[], rfl⟩

/-- Eight-letter coding presentation of `w3`: `π ∘ θ^ω(0) = w_3`. -/
theorem piCoding_comp_theta_fixedPoint_eq_w3 :
    piCoding ∘ thetaMorphism.fixedPoint isStrictlyProlongable_thetaMorphism = w3 := by
  calc
    piCoding ∘ thetaMorphism.fixedPoint isStrictlyProlongable_thetaMorphism
        = (WordHom.ofFun piCoding).applyInf (WordHom.ofFun_isNonerasing piCoding)
            (hIntertwine.applyInf isNonerasing_hIntertwine ySeq) := by
          rw [hIntertwine_applyInf_ySeq, WordHom.applyInf_ofFun]
    _ = ((WordHom.ofFun piCoding).comp hIntertwine).applyInf
          ((WordHom.ofFun_isNonerasing piCoding).comp isNonerasing_hIntertwine) ySeq :=
          (WordHom.applyInf_comp _ _ _ _ ySeq).symm
    _ = tau3Hom.applyInf isNonerasing_tau3Hom ySeq :=
          WordHom.applyInf_congr pi_h_eq_tau3 _ _ ySeq
    _ = w3 := (funext w3_def).symm

/-! ### Conditional Five-Dimensional Cyclic Morphism Construction -/

/-- Cyclic `14`-uniform morphism `α` on `Fin 5` whose `0`-block is
`[0, 1, 2, 1, 3, 1, 0, 1, 3, 1, 4, 3, 1, 0]` and whose `i`-block adds `i` modulo `5` to each
entry of the `0`-block. -/
def shallitAlpha : TauCeti.UniformMorphism 14 (Fin 5) where
  block i d := i + (![0, 1, 2, 1, 3, 1, 0, 1, 3, 1, 4, 3, 1, 0] : Fin 14 → Fin 5) d

theorem shallitAlpha_def (i : Fin 5) (d : Fin 14) :
    shallitAlpha.block i d =
      i + (![0, 1, 2, 1, 3, 1, 0, 1, 3, 1, 4, 3, 1, 0] : Fin 14 → Fin 5) d :=
  rfl

@[simp, grind =]
theorem shallitAlpha_wordBlock_zero :
    shallitAlpha.wordBlock 0 = [0, 1, 2, 1, 3, 1, 0, 1, 3, 1, 4, 3, 1, 0] := by
  rw [TauCeti.UniformMorphism.wordBlock_def]
  decide

/-- Cyclic shift property `α(i)_d = i + α(0)_d` in `Fin 5` for every `i : Fin 5` and
`d : Fin 14`. -/
theorem shallitAlpha_block_eq_add_block_zero (i : Fin 5) (d : Fin 14) :
    shallitAlpha.block i d = i + shallitAlpha.block 0 d := by
  rw [shallitAlpha_def, shallitAlpha_def, zero_add]

/-- `shallitAlpha` is prolongable at `0`. -/
theorem isProlongable_shallitAlpha : shallitAlpha.IsProlongable 0 :=
  (TauCeti.UniformMorphism.isProlongable_iff shallitAlpha 0).mpr rfl

/-- If the infinite fixed point `shallitAlpha.fixedPoint 0` avoids weak abelian squares, then its
induced standard-basis lattice walk in `ℕ^5` avoids `3` collinear points. -/
theorem shallitAlpha_walk_no_three_collinear_of_avoids
    (h : InfAvoidsWeakAbelianPower 2 (shallitAlpha.fixedPoint 0)) :
    AvoidsCollinearPoints 3 (toRealVec ∘ infBasisWalkPoints (shallitAlpha.fixedPoint 0)) :=
  (avoidsCollinear_infBasisWalkPoints_iff (by decide : 1 ≤ 2) (shallitAlpha.fixedPoint 0)).mpr h

end Papers.arxiv_2609_20366
