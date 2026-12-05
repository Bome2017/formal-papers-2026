module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitomi Mori, Yuta Kikuchi, Marcello
   Benedetti, Matthias Rosenkranz, "Sparsity-dependent Complexity Lower Bound of Quantum Linear
   System Solvers", arXiv:2601.16697, https://arxiv.org/abs/2601.16697, DOI:
   https://doi.org/10.1088/2058-9565/ae89e0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16697.ParityOrUpperBound
public import Papers.arxiv_2601_16697.SparseOracleConstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses and Brute-Force QLS Solver

Explicit intended-domain inhabitation witnesses proving that the QLS oracle model (`SolvesQLS`)
and the main query-complexity lower bounds (`qls_precision_lower_bound`,
`qls_sparsity_lower_bound`, and Lemmas 1–4) are jointly non-vacuous.

In particular, `exists_solvesQLS_of_injOn` constructs an explicit `N²`-query `SparseMatrixAlg`
that queries every matrix entry `(i, j)` via `𝒫_A^val`, stores the encoded matrix in workspace
by swapping the `z`-register with workspace cell `(i, j)`, and prepares the exact solution
`|x⟩ = A⁻¹|b⟩ / ‖A⁻¹|b⟩‖` via a phase-aligned Householder reflection, achieving error `0 ≤ ε`.

## Main results

* `Papers.arxiv_2601_16697.exists_unitary_map_ket`: for any two unit vectors `e₀, u ∈ ℂ^N`,
  there is a linear isometry `R : ℂ^N →ₗᵢ[ℂ] ℂ^N` satisfying `R e₀ = u`.
* `Papers.arxiv_2601_16697.exists_solvesQLS_of_injOn`: universal non-vacuity of `SolvesQLS`
  whenever the `b`-bit encoding `enc : ℂ → BitString b` is injective on the representable entry
  set `ValSet`.
* `Papers.arxiv_2601_16697.qls_precision_lower_bound_nonvacuous`: concrete joint-hypothesis
  witness for Theorem 1 (`lem:qls_unbounded`) at `κ = 10, ε = 1 / 10, b = 2`.
* `Papers.arxiv_2601_16697.qls_sparsity_lower_bound_nonvacuous`: concrete joint-hypothesis
  witness for Theorem 2 (`lem:qls_bounded`) at `κ = 12, s = 6, ε = 1 / 5, b = 3`.
-/

public section

namespace Papers.arxiv_2601_16697

open Finset Matrix Cslib Cslib.Quantum

/-- **Phase-aligned Householder isometry**: for any two unit vectors `e₀, u` in a finite-dimensional
complex Euclidean space `EuclideanSpace ℂ ι`, there exists a linear isometry `R` mapping `e₀` to
`u`. -/
theorem exists_unitary_map_ket {ι : Type*} [Fintype ι]
    {e₀ u : EuclideanSpace ℂ ι} (he₀ : ‖e₀‖ = 1) (hu : ‖u‖ = 1) :
    ∃ R : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι, R e₀ = u := by
  classical
  -- Choose unit phase `ω` (`‖ω‖ = 1`) such that `inner ℂ e₀ (ω • u) = ‖inner ℂ e₀ u‖ ∈ ℝ≥0`.
  let z : ℂ := inner ℂ e₀ u
  let ω : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    by_cases hz : z = 0
    · simp [ω, hz]
    · simp only [ω, hz, ↓reduceIte, norm_div, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr hz)
  have hω_ne : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω_norm; norm_num at hω_norm
  have hω_inv_norm : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω_norm, inv_one]
  let u' : EuclideanSpace ℂ ι := ω • u
  have hu'_norm : ‖u'‖ = 1 := by rw [norm_smul, hω_norm, hu, mul_one]
  have hinner_u' : inner ℂ e₀ u' = (‖z‖ : ℂ) := by
    rw [inner_smul_right]
    by_cases hz : z = 0
    · simp [ω, z, hz]
    · simp only [ω, hz, ↓reduceIte]
      have hmul : (starRingEnd ℂ) z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
        have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hnz, sq]
      simpa [Complex.star_def, z] using hmul
  by_cases heq : e₀ = u'
  · refine ⟨{ toLinearMap := ω⁻¹ • LinearMap.id
              norm_map' := fun x => by
                simp only [LinearMap.smul_apply, LinearMap.id_apply, norm_smul, hω_inv_norm,
                  one_mul] }, ?_⟩
    simp [heq, u', smul_smul, mul_inv_cancel₀ hω_ne]
  · let d : EuclideanSpace ℂ ι := e₀ - u'
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr heq
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    let v : EuclideanSpace ℂ ι := (((‖d‖⁻¹ : ℝ) : ℂ)) • d
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
        inv_mul_cancel₀ hd_pos.ne']
    let H : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
      { toFun := fun x => ω⁻¹ • (x - (2 * inner ℂ v x) • v)
        map_add' := fun x y => by
          simp only [inner_add_right, mul_add, add_smul, smul_sub, smul_add]
          abel
        map_smul' := fun c x => by
          simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
          congr 1
          · congr 1; ring
          · congr 1; ring
        norm_map' := fun x => by
          change ‖ω⁻¹ • (x - (2 * inner ℂ v x) • v)‖ = ‖x‖
          rw [norm_smul, hω_inv_norm, one_mul]
          have hsq : ‖x - (2 * inner ℂ v x) • v‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [@norm_sub_sq ℂ, norm_smul, hv_norm, mul_one, norm_mul, Complex.norm_ofNat,
              mul_pow, inner_smul_right]
            have hre : RCLike.re (2 * inner ℂ v x * inner ℂ x v) = 2 * ‖inner ℂ v x‖ ^ 2 := by
              change (2 * inner ℂ v x * inner ℂ x v).re = _
              rw [← inner_conj_symm x v, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                show (2 : ℂ) * ((‖inner ℂ v x‖ ^ 2 : ℝ) : ℂ) =
                  ((2 * ‖inner ℂ v x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
            rw [hre]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    refine ⟨H, ?_⟩
    -- Verify `2 * ⟨v, e₀⟩ • v = d = e₀ - u'`, so `H e₀ = ω⁻¹ • u' = u`.
    have hd_sq : (‖d‖ ^ 2 : ℂ) = 2 - 2 * (‖z‖ : ℂ) := by
      have hreal : ‖d‖ ^ 2 = 2 - 2 * ‖z‖ := by
        rw [show d = e₀ - u' by rfl, @norm_sub_sq ℂ, he₀, hu'_norm, hinner_u']
        simp only [RCLike.re_to_complex, Complex.ofReal_re]
        ring
      exact_mod_cast hreal
    have hinner_d : inner ℂ d e₀ = 1 - (‖z‖ : ℂ) := by
      rw [show d = e₀ - u' by rfl, inner_sub_left, inner_self_eq_norm_sq_to_K, he₀,
        ← inner_conj_symm, hinner_u', Complex.conj_ofReal]
      norm_num
    have h2inner : 2 * inner ℂ v e₀ = (‖d‖ : ℂ) := by
      simp only [v, inner_smul_left, hinner_d, Complex.conj_ofReal]
      have hnz : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      have h2d : (2 : ℂ) * (1 - (‖z‖ : ℂ)) = (‖d‖ : ℂ) * (‖d‖ : ℂ) := by
        rw [← sq]; linear_combination -hd_sq
      calc (2 : ℂ) * (((‖d‖⁻¹ : ℝ) : ℂ) * (1 - (‖z‖ : ℂ)))
          = ((‖d‖⁻¹ : ℝ) : ℂ) * ((2 : ℂ) * (1 - (‖z‖ : ℂ))) := by ring
        _ = ((‖d‖⁻¹ : ℝ) : ℂ) * ((‖d‖ : ℂ) * (‖d‖ : ℂ)) := by rw [h2d]
        _ = (‖d‖ : ℂ) := by
            push_cast
            field_simp [hnz]
    change ω⁻¹ • (e₀ - (2 * inner ℂ v e₀) • v) = u
    rw [h2inner]
    have hv_mul : (‖d‖ : ℂ) • v = d := by
      simp only [v, smul_smul]
      have hcancel : (‖d‖ : ℂ) * ((‖d‖⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ hd_pos.ne'
      rw [hcancel, one_smul]
    rw [hv_mul, show d = e₀ - u' by rfl, sub_sub_cancel, show u' = ω • u by rfl, smul_smul,
      inv_mul_cancel₀ hω_ne, one_smul]

/-- **Universal non-vacuity of `SolvesQLS`**: for ANY `N > 0`, `s > 0`, bit-length `b`,
representable entry domain `ValSet : Set ℂ`, encoding `enc : ℂ → BitString b` injective on
`ValSet`, condition number bound `κ`, unit vector `b_vec : EuclideanSpace ℂ (Fin N)`, and target
error `ε ≥ 0`, there exists a finite workspace `W` and an explicit `N²`-query `SparseMatrixAlg`
solving `SolvesQLS ValSet alg enc κ b_vec ε` with exact error `0`. -/
theorem exists_solvesQLS_of_injOn {N s b : ℕ} (hN : 0 < N) (hs : 0 < s)
    {ValSet : Set ℂ} {enc : ℂ → BitString b} (hinj : Set.InjOn enc ValSet)
    (κ : ℝ) {b_vec : EuclideanSpace ℂ (Fin N)} (hb : ‖b_vec‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (W : Type) (_ : Fintype W) (alg : SparseMatrixAlg N s b W),
      alg.queries = N * N ∧ SolvesQLS ValSet alg enc κ b_vec ε := by
  classical
  -- Left inverse `decode` of `enc` on `ValSet`.
  let decode : BitString b → ℂ := fun bs =>
    if h : ∃ c ∈ ValSet, enc c = bs then h.choose else 0
  have hdecode (c : ℂ) (hc : c ∈ ValSet) : decode (enc c) = c := by
    have hex : ∃ c' ∈ ValSet, enc c' = enc c := ⟨c, hc, rfl⟩
    simp only [decode, hex, ↓reduceDIte]
    exact hinj hex.choose_spec.1 hc hex.choose_spec.2
  let W := Matrix (Fin N) (Fin N) (BitString b)
  let i₀ : Fin N := ⟨0, hN⟩
  let ν₀ : Fin s := ⟨0, hs⟩
  let z₀ : BitString b := fun _ => false
  let w₀ : W := fun _ _ => z₀
  let ψ₀ : SparseState N s b W := ket (i₀, .val, i₀, ν₀, z₀, w₀)
  -- Swap `z` with workspace entry `w i j` (bijection storing the queried entry and resetting `z`).
  let setEntry (w : W) (i j : Fin N) (z : BitString b) : W :=
    fun i' j' => if i' = i ∧ j' = j then z else w i' j'
  let swapEntryPerm : Equiv.Perm (Fin N × SparseAux N s b W) :=
    { toFun := fun (i, op, j, ν, z, w) => (i, op, j, ν, w i j, setEntry w i j z)
      invFun := fun (i, op, j, ν, z, w) => (i, op, j, ν, w i j, setEntry w i j z)
      left_inv := fun (i, op, j, ν, z, w) => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))))
        · simp [setEntry]
        · ext i' j' k
          by_cases h : i' = i ∧ j' = j
          · rcases h with ⟨rfl, rfl⟩; simp [setEntry]
          · simp [setEntry, h]
      right_inv := fun (i, op, j, ν, z, w) => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))))
        · simp [setEntry]
        · ext i' j' k
          by_cases h : i' = i ∧ j' = j
          · rcases h with ⟨rfl, rfl⟩; simp [setEntry]
          · simp [setEntry, h] }
  let swapEntry : SparseState N s b W →ₗᵢ[ℂ] SparseState N s b W :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapEntryPerm).toLinearIsometry
  -- Coordinate shift permutation mapping `(i₀, j₀)` to `finProdFinEquiv.symm ⟨t, ht⟩`.
  let pairAt (t : ℕ) : Fin N × Fin N :=
    if h : t < N * N then finProdFinEquiv.symm ⟨t, h⟩ else (i₀, i₀)
  let moveCoord (p q : Fin N × Fin N) : SparseState N s b W →ₗᵢ[ℂ] SparseState N s b W :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      { toFun := fun (i, op, j, ν, z, w) =>
          (finAddMod (finSubMod i p.1) q.1, op, finAddMod (finSubMod j p.2) q.2, ν, z, w)
        invFun := fun (i, op, j, ν, z, w) =>
          (finAddMod (finSubMod i q.1) p.1, op, finAddMod (finSubMod j q.2) p.2, ν, z, w)
        left_inv := fun (i, op, j, ν, z, w) => by
          simp [finSubMod_finAddMod, finAddMod_finSubMod]
        right_inv := fun (i, op, j, ν, z, w) => by
          simp [finSubMod_finAddMod, finAddMod_finSubMod] }).toLinearIsometry
  have hmove_ket (p q : Fin N × Fin N) (op : OracleOp) (ν : Fin s) (z : BitString b) (w : W) :
      moveCoord p q (ket (p.1, op, p.2, ν, z, w)) = ket (q.1, op, q.2, ν, z, w) := by
    ext ⟨i, op', j, ν', z', w'⟩
    simp only [moveCoord, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.coe_fn_symm_mk,
      ket_apply, Prod.mk.injEq]
    have h1 : finAddMod (finSubMod i q.1) p.1 = p.1 ↔ i = q.1 := by
      constructor
      · intro h
        have h' := congrArg (fun u => finSubMod u p.1) h
        rw [finSubMod_finAddMod] at h'
        have h0 : finSubMod p.1 p.1 = i₀ := by
          have := finSubMod_finAddMod i₀ p.1; simpa [i₀, finAddMod_zero_left] using this
        rw [h0] at h'
        have := congrArg (fun u => finAddMod u q.1) h'
        rw [finAddMod_finSubMod] at this
        simpa [i₀, finAddMod_zero_left] using this
      · rintro rfl
        have h0 : finSubMod q.1 q.1 = i₀ := by
          have := finSubMod_finAddMod i₀ q.1; simpa [i₀, finAddMod_zero_left] using this
        rw [h0]; simp [i₀, finAddMod_zero_left]
    have h2 : finAddMod (finSubMod j q.2) p.2 = p.2 ↔ j = q.2 := by
      constructor
      · intro h
        have h' := congrArg (fun u => finSubMod u p.2) h
        rw [finSubMod_finAddMod] at h'
        have h0 : finSubMod p.2 p.2 = i₀ := by
          have := finSubMod_finAddMod i₀ p.2; simpa [i₀, finAddMod_zero_left] using this
        rw [h0] at h'
        have := congrArg (fun u => finAddMod u q.2) h'
        rw [finAddMod_finSubMod] at this
        simpa [i₀, finAddMod_zero_left] using this
      · rintro rfl
        have h0 : finSubMod q.2 q.2 = i₀ := by
          have := finSubMod_finAddMod i₀ q.2; simpa [i₀, finAddMod_zero_left] using this
        rw [h0]; simp [i₀, finAddMod_zero_left]
    simp [h1, h2]
  -- Final controlled unitary preparing `qlsTargetState (M.map decode) b_vec` on the first register.
  let targetRot (M : W) : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
    let A' : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => decode (M i j)
    if h : IsUnit A'.det then
      (exists_unitary_map_ket (norm_ket i₀) (norm_qlsTargetState h hb)).choose
    else LinearIsometry.id
  have htargetRot_spec (M : W) (h : IsUnit (Matrix.of fun i j => decode (M i j)).det) :
      targetRot M (ket i₀) = qlsTargetState (Matrix.of fun i j => decode (M i j)) b_vec := by
    simp only [targetRot, h, ↓reduceDIte]
    exact (exists_unitary_map_ket (norm_ket i₀) (norm_qlsTargetState h hb)).choose_spec
  let finalPrepare : SparseState N s b W →ₗᵢ[ℂ] SparseState N s b W :=
    { toFun := fun ψ => WithLp.toLp 2 fun (i, op, j, ν, z, w) =>
        (targetRot w (WithLp.toLp 2 fun i' => ψ.ofLp (i', op, j, ν, z, w))).ofLp i
      map_add' := fun ψ₁ ψ₂ => by
        ext ⟨i, op, j, ν, z, w⟩
        have harg : (WithLp.toLp 2 fun i' => (ψ₁ + ψ₂).ofLp (i', op, j, ν, z, w)) =
            (WithLp.toLp 2 fun i' => ψ₁.ofLp (i', op, j, ν, z, w)) +
            (WithLp.toLp 2 fun i' => ψ₂.ofLp (i', op, j, ν, z, w)) := by ext _; rfl
        change (targetRot w _).ofLp i = _
        rw [harg, map_add]; rfl
      map_smul' := fun c ψ => by
        ext ⟨i, op, j, ν, z, w⟩
        have harg : (WithLp.toLp 2 fun i' => (c • ψ).ofLp (i', op, j, ν, z, w)) =
            c • (WithLp.toLp 2 fun i' => ψ.ofLp (i', op, j, ν, z, w)) := by ext _; rfl
        change (targetRot w _).ofLp i = _
        rw [harg, map_smul]; rfl
      norm_map' := fun ψ => by
        have hsq : ‖(WithLp.toLp 2 fun (i, op, j, ν, z, w) =>
            (targetRot w (WithLp.toLp 2 fun i' => ψ.ofLp (i', op, j, ν, z, w))).ofLp i :
              SparseState N s b W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
            Fintype.sum_prod_type, sum_comm]
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun ⟨op, j, ν, z, w⟩ _ => ?_
          have hR := congrArg (· ^ 2) ((targetRot w).norm_map
            (WithLp.toLp 2 fun i' => ψ.ofLp (i', op, j, ν, z, w)))
          simpa only [EuclideanSpace.norm_sq_eq] using hR
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  -- Assemble the `N * N`-query `SparseMatrixAlg`.
  let stepFn : ℕ → SparseState N s b W →ₗᵢ[ℂ] SparseState N s b W := fun t =>
    if t = 0 then moveCoord (i₀, i₀) (pairAt 0)
    else if t < N * N then (moveCoord (pairAt (t - 1)) (pairAt t)).comp swapEntry
    else if t = N * N then
      finalPrepare.comp ((moveCoord (pairAt (N * N - 1)) (i₀, i₀)).comp swapEntry)
    else LinearIsometry.id
  let alg : SparseMatrixAlg N s b W :=
    { queries := N * N
      init := ψ₀
      norm_init := norm_ket _
      step := stepFn }
  refine ⟨W, inferInstance, alg, rfl, solvesQLS_iff.mpr fun A pos hdet _ _ hVal _ => ?_⟩
  -- Partial recorded matrix after `t` queries (`0 ≤ t ≤ N * N`).
  let recMat (t : ℕ) : W := fun i j =>
    if (finProdFinEquiv (i, j)).val < t then enc (A i j) else z₀
  have horacle_val (p : Fin N × Fin N) (w : W) :
      sparseOracleStep pos enc A (ket (p.1, .val, p.2, ν₀, z₀, w)) =
        ket (p.1, .val, p.2, ν₀, enc (A p.1 p.2), w) := by
    ext ⟨i, op, j, ν, z, w'⟩
    simp only [sparseOracleStep_apply, ket_apply]
    cases op with
    | pos =>
      rw [sparseOraclePerm_symm_pos]
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false, ↓reduceIte]
    | posInv =>
      rw [sparseOraclePerm_symm_posInv]
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false, ↓reduceIte]
    | noop =>
      rw [sparseOraclePerm_symm_noop]
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false, ↓reduceIte]
    | val =>
      rw [sparseOraclePerm_symm_val]
      simp only [Prod.mk.injEq, true_and]
      have hxor : (fun k => z k ^^ enc (A i j) k) = z₀ ↔ z = enc (A i j) := by
        constructor
        · intro h; funext k; have hk := congrFun h k
          cases hz : z k <;> cases ha : enc (A i j) k <;> simp_all [z₀]
        · rintro rfl; funext k; simp [z₀]
      by_cases hcoord : i = p.1 ∧ j = p.2 ∧ ν = ν₀ ∧ w' = w
      · rcases hcoord with ⟨rfl, rfl, rfl, rfl⟩; simp [hxor]
      · have h1 : ¬(i = p.1 ∧ j = p.2 ∧ ν = ν₀ ∧
            (fun k => z k ^^ enc (A i j) k) = z₀ ∧ w' = w) :=
          fun h => hcoord ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
        have h2 : ¬(i = p.1 ∧ j = p.2 ∧ ν = ν₀ ∧ z = enc (A p.1 p.2) ∧ w' = w) :=
          fun h => hcoord ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
        simp [h1, h2]
  have hrec_step (t : ℕ) (ht_lt : t < N * N) :
      setEntry (recMat t) (pairAt t).1 (pairAt t).2 (enc (A (pairAt t).1 (pairAt t).2)) =
        recMat (t + 1) := by
    ext i j k
    have hidx_t : finProdFinEquiv (pairAt t) = ⟨t, ht_lt⟩ := by
      simp only [pairAt, ht_lt, ↓reduceDIte, Equiv.apply_symm_apply]
    by_cases hpair : i = (pairAt t).1 ∧ j = (pairAt t).2
    · rcases hpair with ⟨rfl, rfl⟩
      have hval : (finProdFinEquiv (pairAt t)).val = t := congrArg Fin.val hidx_t
      simp only [setEntry, recMat, and_self, ↓reduceIte, hval, lt_add_iff_pos_right,
        Nat.zero_lt_one]
    · have hne : (finProdFinEquiv (i, j)).val ≠ t := by
        intro hv
        have hfin : finProdFinEquiv (i, j) = finProdFinEquiv (pairAt t) :=
          Fin.ext (hv.trans (congrArg Fin.val hidx_t).symm)
        have hpeq := finProdFinEquiv.injective hfin
        exact hpair ⟨(Prod.mk.inj hpeq).1, (Prod.mk.inj hpeq).2⟩
      have hlt_iff : (finProdFinEquiv (i, j)).val < t + 1 ↔
          (finProdFinEquiv (i, j)).val < t := by omega
      simp only [setEntry, recMat, hpair, ↓reduceIte, hlt_iff]
  have hinv : ∀ t < N * N,
      runSparseAlgSteps alg pos enc A t =
        ket ((pairAt t).1, .val, (pairAt t).2, ν₀, z₀, recMat t) := by
    intro t ht
    induction t with
    | zero =>
      simp only [runSparseAlgSteps_zero, alg, stepFn, ↓reduceIte, ψ₀]
      have hr0 : recMat 0 = w₀ := by ext i j; simp [recMat, w₀]
      rw [hr0]
      exact hmove_ket (i₀, i₀) (pairAt 0) .val ν₀ z₀ w₀
    | succ t ih =>
      have ht_lt : t < N * N := by omega
      rw [runSparseAlgSteps_succ, ih ht_lt]
      simp only [alg, stepFn, Nat.succ_ne_zero, ht, ↓reduceIte, LinearIsometry.coe_comp,
        Function.comp_apply, Nat.add_sub_cancel]
      rw [horacle_val]
      have hrec_eq := hrec_step t ht_lt
      have hcur_zero : recMat t (pairAt t).1 (pairAt t).2 = z₀ := by
        have hidx_t : (finProdFinEquiv (pairAt t)).val = t := by
          simp only [pairAt, ht_lt, ↓reduceDIte, Equiv.apply_symm_apply]
        simp only [recMat, hidx_t, lt_self_iff_false, ↓reduceIte]
      have hswap : swapEntry (ket ((pairAt t).1, .val, (pairAt t).2, ν₀,
          enc (A (pairAt t).1 (pairAt t).2), recMat t)) =
          ket ((pairAt t).1, .val, (pairAt t).2, ν₀, z₀, recMat (t + 1)) := by
        ext p
        simp only [swapEntry, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, ket_apply]
        have hto : swapEntryPerm ((pairAt t).1, .val, (pairAt t).2, ν₀,
            enc (A (pairAt t).1 (pairAt t).2), recMat t) =
            ((pairAt t).1, .val, (pairAt t).2, ν₀, z₀, recMat (t + 1)) := by
          simp only [swapEntryPerm, Equiv.coe_fn_mk, hcur_zero, hrec_eq]
        simp only [Equiv.symm_apply_eq, hto]
      rw [hswap]
      exact hmove_ket (pairAt t) (pairAt (t + 1)) .val ν₀ z₀ (recMat (t + 1))
  -- Evaluate the final `N * N`-th step.
  have hNN_pos : 0 < N * N := Nat.mul_pos hN hN
  let wFull : W := fun i j => enc (A i j)
  let finalAux : SparseAux N s b W := (.val, i₀, ν₀, z₀, wFull)
  refine solvesQLSInstance_iff.mpr ⟨ket finalAux, norm_ket _, ?_⟩
  have hfinal_state : runSparseAlg alg pos enc A =
      tensorVec (qlsTargetState A b_vec) (ket finalAux) := by
    have hrec_full : recMat (N * N) = wFull := by
      ext i j; simp only [recMat, wFull, (finProdFinEquiv (i, j)).isLt, ↓reduceIte]
    cases hNN : N * N with
    | zero => omega
    | succ M' =>
      rw [runSparseAlg_eq_steps, show alg.queries = M' + 1 from hNN, runSparseAlgSteps_succ]
      have hprev := hinv M' (by omega)
      rw [hprev]
      simp only [alg, stepFn, hNN, Nat.succ_ne_zero, lt_self_iff_false, ↓reduceIte,
        LinearIsometry.coe_comp, Function.comp_apply, Nat.add_sub_cancel]
      have hM'_lt : M' < N * N := by omega
      rw [horacle_val]
      have hrec_eq : setEntry (recMat M') (pairAt M').1 (pairAt M').2
          (enc (A (pairAt M').1 (pairAt M').2)) = wFull := by
        rw [hrec_step M' hM'_lt, ← hNN, hrec_full]
      have hcur_zero : recMat M' (pairAt M').1 (pairAt M').2 = z₀ := by
        have hidx_M : (finProdFinEquiv (pairAt M')).val = M' := by
          simp only [pairAt, hM'_lt, ↓reduceDIte, Equiv.apply_symm_apply]
        simp only [recMat, hidx_M, lt_self_iff_false, ↓reduceIte]
      have hswap : swapEntry (ket ((pairAt M').1, .val, (pairAt M').2, ν₀,
          enc (A (pairAt M').1 (pairAt M').2), recMat M')) =
          ket ((pairAt M').1, .val, (pairAt M').2, ν₀, z₀, wFull) := by
        ext p
        simp only [swapEntry, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, ket_apply]
        have hto : swapEntryPerm ((pairAt M').1, .val, (pairAt M').2, ν₀,
            enc (A (pairAt M').1 (pairAt M').2), recMat M') =
            ((pairAt M').1, .val, (pairAt M').2, ν₀, z₀, wFull) := by
          simp only [swapEntryPerm, Equiv.coe_fn_mk, hcur_zero, hrec_eq]
        simp only [Equiv.symm_apply_eq, hto]
      rw [hswap, hmove_ket (pairAt M') (i₀, i₀) .val ν₀ z₀ wFull]
      -- Apply `finalPrepare` to `ket (i₀, finalAux)`.
      have hdec_mat : (Matrix.of fun i j => decode (wFull i j)) = A := by
        ext i j; exact hdecode (A i j) (hVal i j)
      ext ⟨i, op, j, ν, z, w⟩
      change (targetRot w (WithLp.toLp 2 fun i' =>
        (ket (i₀, .val, i₀, ν₀, z₀, wFull)).ofLp (i', op, j, ν, z, w))).ofLp i = _
      by_cases haux : (op, j, ν, z, w) = finalAux
      · rcases Prod.mk.inj haux with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
        rcases Prod.mk.inj hrest2 with ⟨rfl, hrest3⟩
        rcases Prod.mk.inj hrest3 with ⟨rfl, rfl⟩
        have harg : (WithLp.toLp 2 fun i' =>
            (ket (i₀, OracleOp.val, i₀, ν₀, z₀, wFull)).ofLp
              (i', OracleOp.val, i₀, ν₀, z₀, wFull)) = ket i₀ := by
          ext i'; simp [ket_apply]
        rw [harg, htargetRot_spec wFull (hdec_mat ▸ hdet), hdec_mat]
        simp [tensorVec_ofLp, ket_apply, finalAux]
      · have harg : (WithLp.toLp 2 fun i' =>
            (ket (i₀, OracleOp.val, i₀, ν₀, z₀, wFull)).ofLp (i', op, j, ν, z, w)) = 0 := by
          ext i'
          simp only [ket_apply, Prod.mk.injEq, PiLp.zero_apply]
          exact ite_eq_right_iff.mpr fun h =>
            absurd (Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1
              (Prod.ext h.2.2.2.2.1 h.2.2.2.2.2)))) haux
        rw [harg, map_zero]
        simp [tensorVec_ofLp, ket_apply, haux]
  rw [hfinal_state, sub_self, norm_zero]
  exact hε

/-- Helper: any `Finset ℂ` of cardinality `≤ 2 ^ b` admits an encoding `enc : ℂ → BitString b`
injective on `(S : Set ℂ)`. -/
theorem exists_injOn_bitString_of_card_le {b : ℕ} (S : Finset ℂ) (hS : S.card ≤ 2 ^ b) :
    ∃ enc : ℂ → BitString b, Set.InjOn enc (S : Set ℂ) := by
  classical
  have hcard : Fintype.card S ≤ Fintype.card (BitString b) := by
    simpa [Fintype.card_coe, Fintype.card_fin] using hS
  obtain ⟨f, hf⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun c => if h : c ∈ S then f ⟨c, h⟩ else fun _ => false, fun a ha b' hb hab => ?_⟩
  have ha' : a ∈ S := ha
  have hb' : b' ∈ S := hb
  simp only [ha', hb', ↓reduceDIte] at hab
  exact congrArg Subtype.val (hf hab)

/-- **Joint non-vacuity witness for Theorem 1 (`lem:qls_unbounded`)**: at `κ = 10`, `ε = 1 / 10`,
and `b = 2` bits, there exist `N > 0`, unit `b_vec`, representable entry set `ValSet`, an
injective encoding `enc : ℂ → BitString 2` on `ValSet`, and an explicit `SparseMatrixAlg` solving
`SolvesQLS ValSet alg enc 10 b_vec (1 / 10)` whose query count satisfies the Theorem 1 lower bound
`(1 / 40) * 10 * log 10 ≤ alg.queries`. -/
theorem qls_precision_lower_bound_nonvacuous :
    ∃ (N : ℕ) (b_vec : EuclideanSpace ℂ (Fin N)) (ValSet : Set ℂ)
      (enc : ℂ → BitString 2) (W : Type) (_ : Fintype W) (alg : SparseMatrixAlg N 3 2 W),
      0 < N ∧ ‖b_vec‖ = 1 ∧ Set.InjOn enc ValSet ∧
      SolvesQLS ValSet alg enc 10 b_vec (1 / 10) ∧
      (1 / 40 : ℝ) * 10 * Real.log (1 / (1 / 10 : ℝ)) ≤ alg.queries := by
  obtain ⟨N, b_vec, S_ent, hN, hb, hScard, hlb⟩ :=
    qls_precision_lower_bound (κ := 10) (ε := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨enc, hinj⟩ := exists_injOn_bitString_of_card_le (b := 2) S_ent (by omega)
  obtain ⟨W, hW, alg, _, hsolve⟩ :=
    exists_solvesQLS_of_injOn hN (by norm_num : 0 < 3) hinj 10 hb (by norm_num : (0 : ℝ) ≤ 1 / 10)
  exact ⟨N, b_vec, (S_ent : Set ℂ), enc, W, hW, alg, hN, hb, hinj, hsolve,
    hlb (S_ent : Set ℂ) enc alg subset_rfl hsolve⟩

/-- **Joint non-vacuity witness for Theorem 2 (`lem:qls_bounded`)**: at `κ = 12`, `s = 6`,
`ε = 1 / 5`, and `b = 3` bits, there exist `N > 0`, unit `b_vec`, representable entry set `ValSet`,
an injective encoding `enc : ℂ → BitString 3` on `ValSet`, and an explicit `SparseMatrixAlg`
solving `SolvesQLS ValSet alg enc 12 b_vec (1 / 5)` whose query count satisfies the Theorem 2
lower bound. -/
theorem qls_sparsity_lower_bound_nonvacuous :
    ∃ (N : ℕ) (b_vec : EuclideanSpace ℂ (Fin N)) (ValSet : Set ℂ)
      (enc : ℂ → BitString 3) (W : Type) (_ : Fintype W) (alg : SparseMatrixAlg N 6 3 W),
      0 < N ∧ ‖b_vec‖ = 1 ∧ Set.InjOn enc ValSet ∧
      SolvesQLS ValSet alg enc 12 b_vec (1 / 5) ∧
      ((1 / 9 - 2 * (1 / 5 : ℝ) ^ 2) / 4) ^ 2 / (24 * Real.sqrt 8) * 12 * Real.sqrt 6 ≤
        alg.queries := by
  obtain ⟨N, b_vec, S_ent, hN, hb, hScard, hlb⟩ :=
    qls_sparsity_lower_bound (ε := 1 / 5) (κ := 12) (s := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨enc, hinj⟩ := exists_injOn_bitString_of_card_le (b := 3) S_ent (by omega)
  obtain ⟨W, hW, alg, _, hsolve⟩ :=
    exists_solvesQLS_of_injOn hN (by norm_num : 0 < 6) hinj 12 hb (by norm_num : (0 : ℝ) ≤ 1 / 5)
  exact ⟨N, b_vec, (S_ent : Set ℂ), enc, W, hW, alg, hN, hb, hinj, hsolve,
    hlb (S_ent : Set ℂ) enc alg subset_rfl hsolve⟩

end Papers.arxiv_2601_16697
