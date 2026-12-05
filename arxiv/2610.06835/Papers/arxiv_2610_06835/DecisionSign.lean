module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.FidelityCharacterization

/-!
# Decision-Problem Sign Characterization

This module formalizes `lem:decision-sign-characterization` of arXiv:2610.06835.
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix ComplexOrder Cslib.Quantum
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### Decision sign characterization (`lem:decision-sign-characterization`) -/

section DecisionSignCharacterization

variable {Dom ι : Type*}

/-- Identity `F(Ψ ⊙ |μ⟩⟨μ|, S_g ⊙ |μ⟩⟨μ|) = ‖∑_x μ(x) (-1)^{g(x)} |ψ_x⟩‖` for any Gram
realization `ψ` of `Ψ`. -/
theorem rootFidelity_decSignMat_eq_norm [Fintype Dom] [DecidableEq Dom] {α : Type*} [Fintype α]
    {μ : Dom → ℝ} (hμ : IsProbDist μ) (g : Dom → Bool)
    {Ψ : Matrix Dom Dom ℂ} (ψ : Dom → EuclideanSpace ℂ α)
    (hψ : ∀ x y : Dom, inner ℂ (ψ x) (ψ y) = Ψ x y) :
    rootFidelity (Ψ ⊙ distProj μ) (decSignMat g ⊙ distProj μ) =
      ‖∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) • ψ x‖ := by
  let σ : Dom → ℂ := fun x => (((if g x then (-1 : ℝ) else 1) * Real.sqrt (μ x) : ℝ) : ℂ)
  have hσnorm : ∑ x : Dom, star (σ x) * σ x = 1 := by
    have h1 : ∀ x : Dom, star (σ x) * σ x = ((μ x : ℝ) : ℂ) := fun x => by
      simp only [σ, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      cases g x <;> simp [Real.mul_self_sqrt (hμ.1 x)]
    simp_rw [h1, ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]
  let P : Matrix Dom Dom ℂ := Matrix.of fun x y => σ x * star (σ y)
  have hPeq : decSignMat g ⊙ distProj μ = P := by
    ext x y
    simp only [P, decSignMat_apply, distProj_apply, Matrix.hadamard_apply, Matrix.of_apply,
      σ, Complex.star_def, Complex.conj_ofReal]
    cases g x <;> cases g y <;> simp
  have hPpsd : P.PosSemidef := by
    rw [← hPeq]
    exact (decSignMat_isGramMatrix g).1.hadamard (distProj_posSemidef μ)
  have hP2 : P * P = P := by
    ext x y
    simp only [Matrix.mul_apply, P, Matrix.of_apply]
    calc ∑ z : Dom, σ x * star (σ z) * (σ z * star (σ y))
        = σ x * (∑ z : Dom, star (σ z) * σ z) * star (σ y) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => by ring
      _ = σ x * star (σ y) := by rw [hσnorm, mul_one]
  have hsqrtP : CFC.sqrt P = P :=
    (CFC.sqrt_eq_iff P P (Matrix.nonneg_iff_posSemidef.mpr hPpsd)
      (Matrix.nonneg_iff_posSemidef.mpr hPpsd)).mpr hP2
  let A : Matrix Dom Dom ℂ := Ψ ⊙ distProj μ
  have hApsd : A.PosSemidef := by
    have hΨpsd : Ψ.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext x y; simp [conjTranspose_apply, ← hψ, inner_conj_symm], fun z => ?_⟩
      have hsum : star z ⬝ᵥ (Ψ *ᵥ z) = inner ℂ (∑ x, z x • ψ x) (∑ y, z y • ψ y) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, sum_inner, inner_sum,
          inner_smul_left, inner_smul_right, Finset.mul_sum, hψ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          simp only [starRingEnd_apply]; ring
      rw [hsum, Complex.nonneg_iff]
      refine ⟨?_, (inner_self_im (𝕜 := ℂ) _).symm⟩
      have hre := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ x, z x • ψ x)
      change 0 ≤ RCLike.re (inner ℂ _ _); rw [hre]; positivity
    exact hΨpsd.hadamard (distProj_posSemidef μ)
  let c : ℝ := ‖∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) • ψ x‖
  have hc_sq : (c : ℂ) ^ 2 = star σ ⬝ᵥ (A *ᵥ σ) := by
    have hre : c ^ 2 = (star σ ⬝ᵥ (A *ᵥ σ)).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hinner : inner ℂ (∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) • ψ x)
          (∑ y : Dom, (((if g y then (-1 : ℝ) else 1) * μ y : ℝ) : ℂ) • ψ y) =
          star σ ⬝ᵥ (A *ᵥ σ) := by
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hψ,
          dotProduct, Matrix.mulVec, A, Matrix.hadamard_apply, distProj_apply,
          σ, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hmx : ((Real.sqrt (μ x) : ℝ) : ℂ) * ((Real.sqrt (μ x) : ℝ) : ℂ) = ((μ x : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x)]
        have hmy : ((Real.sqrt (μ y) : ℝ) : ℂ) * ((Real.sqrt (μ y) : ℝ) : ℂ) = ((μ y : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 y)]
        cases g x <;> cases g y <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] <;>
          push_cast <;> rw [← hmx, ← hmy] <;> ring
      rw [hinner]; rfl
    have him : (star σ ⬝ᵥ (A *ᵥ σ)).im = 0 :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hApsd).2 σ)).2.symm
    rw [← Complex.ofReal_pow]
    exact Complex.ext (by rw [Complex.ofReal_re]; exact hre)
      (by rw [Complex.ofReal_im]; exact him.symm)
  have hPAp : P * A * P = ((c : ℂ) ^ 2) • P := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, P, Matrix.of_apply]
    have hinner : ∑ k : Dom, (∑ j : Dom, σ x * star (σ j) * A j k) * (σ k * star (σ y)) =
        (star σ ⬝ᵥ (A *ᵥ σ)) * (σ x * star (σ y)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hinner, ← hc_sq]
  have hM : (CFC.sqrt A * CFC.sqrt P)ᴴ * (CFC.sqrt A * CFC.sqrt P) = ((c : ℂ) ^ 2) • P := by
    have hRA_H : (CFC.sqrt A).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    rw [hsqrtP, Matrix.conjTranspose_mul, hPpsd.isHermitian.eq, hRA_H.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A) P,
      CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hApsd), ← Matrix.mul_assoc, hPAp]
  have hsqrtM : CFC.sqrt (((c : ℂ) ^ 2) • P) = (c : ℂ) • P := by
    have hc_nn : 0 ≤ c := norm_nonneg _
    have hcP_psd : ((c : ℂ) • P).PosSemidef := hPpsd.smul (Complex.nonneg_iff.mpr ⟨hc_nn, rfl⟩)
    have hc2P_psd : (((c : ℂ) ^ 2) • P).PosSemidef :=
      hPpsd.smul (by rw [← Complex.ofReal_pow, Complex.nonneg_iff]; exact ⟨sq_nonneg c, rfl⟩)
    exact (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr hc2P_psd)
      (Matrix.nonneg_iff_posSemidef.mpr hcP_psd)).mpr
      (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2, sq])
  have htrP : P.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, P, Matrix.of_apply]
    simpa [mul_comm] using hσnorm
  rw [hPeq]
  change (CFC.sqrt A * CFC.sqrt P).traceNorm = c
  simp only [Matrix.traceNorm, hM, hsqrtM, Matrix.trace_smul, htrP, smul_eq_mul, mul_one,
    Complex.ofReal_re]

private lemma gramMat_cast [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} {T₁ T₂ d : ℕ} (h : T₁ = T₂) (a : QueryAlgorithm inp T₁ d) :
    (h ▸ a).gramMat = a.gramMat := by
  subst h; rfl

/-- Lemma 3.6 (`lem:decision-sign-characterization`), upper direction: a `T`-query algorithm
for decision problem `g` with error `≤ (1 - β)/2` yields a `2T`-query Gram matrix `Ψ` with
`F(Ψ ⊙ |μ⟩⟨μ|, S_g ⊙ |μ⟩⟨μ|) ≥ β`. -/
theorem decision_sign_characterization_upper [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} (g : Dom → Bool) {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {β : ℝ} {T : ℕ}
    (hcomp : ComputesWithError inp (fun x => {g x}) μ ((1 - β) / 2) T) :
    ∃ Ψ : Matrix Dom Dom ℂ, IsGramMatrix Ψ ∧
      β ≤ rootFidelity (Ψ ⊙ distProj μ) (decSignMat g ⊙ distProj μ) ∧
      CanConvert inp (allOnes Dom) Ψ (2 * T) := by
  rcases hcomp with ⟨d, alg, M, hsucc⟩
  let V : Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ :=
    M.proj false - M.proj true
  have hV : V ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ := by
    have hsum : M.proj false + M.proj true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using M.sum_eq_one
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hVH : Vᴴ = V := by
      simp [V, Matrix.conjTranspose_sub, (M.isHermitian false).eq, (M.isHermitian true).eq]
    rw [hVH]
    calc (M.proj false - M.proj true) * (M.proj false - M.proj true)
        = M.proj false * M.proj false - M.proj false * M.proj true -
          M.proj true * M.proj false + M.proj true * M.proj true := by noncomm_ring
      _ = M.proj false + M.proj true := by
          rw [M.idempotent false, M.idempotent true, M.ortho false true Bool.false_ne_true,
            M.ortho true false Bool.false_ne_true.symm]
          simp
      _ = 1 := hsum
  let alg2 : QueryAlgorithm inp (T + T) d := (alg.compFinal V hV).compose alg.reverse
  have h2T : T + T = 2 * T := by omega
  let alg2' : QueryAlgorithm inp (2 * T) d := h2T ▸ alg2
  have hgram_eq : alg2'.gramMat = alg2.gramMat := gramMat_cast h2T alg2
  refine ⟨alg2.gramMat, alg2.gramMat_isGramMatrix, ?_, ?_⟩
  · have hφ : ∀ x : Dom, alg2.finalState x =
        applyMat ((alg.totalUnitary x)ᴴ * V * alg.totalUnitary x) (QueryAlgorithm.initVec ι d) :=
      fun x => by
        simp only [QueryAlgorithm.finalState_def, QueryAlgorithm.stateAt_def]
        change applyMat (alg2.totalUnitary x) (QueryAlgorithm.initVec ι d) = _
        rw [QueryAlgorithm.totalUnitary_compose, alg.totalUnitary_reverse,
          alg.totalUnitary_compFinal, Matrix.mul_assoc]
    have hinner0 : ∀ x : Dom,
        inner ℂ (QueryAlgorithm.initVec ι d) (alg2.finalState x) =
          star (alg.finalState x : _ → ℂ) ⬝ᵥ (M.proj false *ᵥ (alg.finalState x : _ → ℂ)) -
          star (alg.finalState x : _ → ℂ) ⬝ᵥ (M.proj true *ᵥ (alg.finalState x : _ → ℂ)) :=
      fun x => by
        rw [hφ x, applyMat_mul, applyMat_mul]
        have hUh : (alg.totalUnitary x)ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
          have h1 := (Matrix.mem_unitaryGroup_iff).mp (alg.totalUnitary_mem_unitaryGroup x)
          rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_conjTranspose]
          simpa [Matrix.star_eq_conjTranspose] using h1
        have hUinv : applyMat (alg.totalUnitary x)
            (applyMat (alg.totalUnitary x)ᴴ (applyMat V (applyMat (alg.totalUnitary x)
              (QueryAlgorithm.initVec ι d)))) =
            applyMat V (alg.finalState x) := by
          rw [← applyMat_mul]
          have h1 : alg.totalUnitary x * (alg.totalUnitary x)ᴴ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              (Matrix.mem_unitaryGroup_iff).mp (alg.totalUnitary_mem_unitaryGroup x)
          rw [h1, applyMat_one]; rfl
        calc inner ℂ (QueryAlgorithm.initVec ι d)
              (applyMat (alg.totalUnitary x)ᴴ (applyMat V (applyMat (alg.totalUnitary x)
                (QueryAlgorithm.initVec ι d))))
            = inner ℂ (applyMat (alg.totalUnitary x) (QueryAlgorithm.initVec ι d))
                (applyMat (alg.totalUnitary x) (applyMat (alg.totalUnitary x)ᴴ
                  (applyMat V (applyMat (alg.totalUnitary x) (QueryAlgorithm.initVec ι d))))) :=
              (inner_applyMat_unitary (alg.totalUnitary_mem_unitaryGroup x) _ _).symm
          _ = inner ℂ (alg.finalState x) (applyMat V (alg.finalState x)) := by rw [hUinv]; rfl
          _ = _ := by
              rw [inner_eq_star_dotProduct_left]
              change star (alg.finalState x : _ → ℂ) ⬝ᵥ
                  ((M.proj false - M.proj true) *ᵥ (alg.finalState x : _ → ℂ)) = _
              rw [Matrix.sub_mulVec, dotProduct_sub]
    have hprob_sum : ∀ x : Dom,
        (star (alg.finalState x : _ → ℂ) ⬝ᵥ (M.proj false *ᵥ (alg.finalState x : _ → ℂ))).re +
        (star (alg.finalState x : _ → ℂ) ⬝ᵥ (M.proj true *ᵥ (alg.finalState x : _ → ℂ))).re = 1 :=
      fun x => by
        have hsum : M.proj false + M.proj true = 1 := by
          simpa [Fintype.sum_bool, add_comm] using M.sum_eq_one
        have h1 : star (alg.finalState x : _ → ℂ) ⬝ᵥ (M.proj false *ᵥ (alg.finalState x : _ → ℂ)) +
            star (alg.finalState x : _ → ℂ) ⬝ᵥ (M.proj true *ᵥ (alg.finalState x : _ → ℂ)) = 1 := by
          rw [← dotProduct_add, ← Matrix.add_mulVec, hsum, Matrix.one_mulVec,
            ← inner_eq_star_dotProduct_left]
          have hre := inner_self_eq_norm_sq (𝕜 := ℂ) (alg.finalState x)
          have him := inner_self_im (𝕜 := ℂ) (alg.finalState x)
          apply Complex.ext
          · change RCLike.re (inner ℂ _ _) = 1; rw [hre, alg.norm_finalState x]; norm_num
          · change RCLike.im (inner ℂ _ _) = 0; rw [him]
        have := congrArg Complex.re h1
        simpa using this
    have hF_eq := rootFidelity_decSignMat_eq_norm (Ψ := alg2.gramMat) hμ g alg2.finalState
      (fun x y => rfl)
    rw [hF_eq]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (QueryAlgorithm.initVec ι d)
      (∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) • alg2.finalState x)
    rw [QueryAlgorithm.norm_initVec d, one_mul] at hcs
    have hre_le : (inner ℂ (QueryAlgorithm.initVec ι d)
        (∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) • alg2.finalState x)).re ≤
        ‖∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) • alg2.finalState x‖ :=
      le_trans (Complex.re_le_norm _) hcs
    have hre_val : (inner ℂ (QueryAlgorithm.initVec ι d)
        (∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) • alg2.finalState x)).re =
        2 * successProb alg M (fun x => {g x}) μ - 1 := by
      simp only [inner_sum, inner_smul_right, hinner0, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
      have hsucc_eq : successProb alg M (fun x => {g x}) μ =
          ∑ x : Dom, μ x * (star (alg.finalState x : _ → ℂ) ⬝ᵥ
            (M.proj (g x) *ᵥ (alg.finalState x : _ → ℂ))).re := by
        simp only [successProb_def]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        rw [Finset.sum_eq_single (g x)]
        · simp
        · intro s _ hs; simp [Set.mem_singleton_iff, hs]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsucc_eq, Finset.mul_sum]
      conv_rhs => rw [← hμ.2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hs := hprob_sum x
      cases hgx : g x
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        linear_combination -μ x * hs
      · simp only [↓reduceIte, neg_mul, one_mul]
        linear_combination -μ x * hs
    linarith
  · exact (canConvert_allOnes_iff inp alg2.gramMat (2 * T)).mpr ⟨d, alg2', hgram_eq⟩

/-- Controlled unitary on `Option ι × (Bool × Fin (d + 1))` applying `1` on the `false` branch
and `U` on the `true` branch. -/
private def ctrlBranchU [DecidableEq ι] {d : ℕ}
    (U : Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ) :
    Matrix (Option ι × (Bool × Fin (d + 1))) (Option ι × (Bool × Fin (d + 1))) ℂ :=
  Matrix.of fun p q =>
    match p.2.1, q.2.1 with
    | false, false => if p.1 = q.1 ∧ p.2.2 = q.2.2 then 1 else 0
    | true, true => U (p.1, p.2.2) (q.1, q.2.2)
    | _, _ => 0

private lemma ctrlBranchU_mem_unitaryGroup [Fintype ι] [DecidableEq ι] {d : ℕ}
    {U : Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ) :
    ctrlBranchU U ∈ Matrix.unitaryGroup (Option ι × (Bool × Fin (d + 1))) ℂ := by
  have hUu : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rcases p with ⟨kp, ⟨bp, jp⟩⟩; rcases q with ⟨kq, ⟨bq, jq⟩⟩
  cases bp <;> cases bq
  · rw [Finset.sum_eq_single kp]
    · simp only [Fintype.sum_bool, ctrlBranchU, Matrix.of_apply, star_zero, zero_mul,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single jp]
      · by_cases h : kp = kq ∧ jp = jq
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hne : (kp, (false, jp)) ≠ (kq, (false, jq)) := fun heq =>
            h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
          simp [h, hne]
      · intro r _ hr; simp [hr]
      · intro h; exact (h (Finset.mem_univ jp)).elim
    · intro k _ hk
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
      cases b <;> simp [ctrlBranchU, hk]
    · intro h; exact (h (Finset.mem_univ kp)).elim
  · simp [ctrlBranchU]
  · simp [ctrlBranchU]
  · have hsum : (∑ k : Option ι, ∑ b : Bool, ∑ r : Fin (d + 1),
        star (ctrlBranchU U (k, (b, r)) (kp, (true, jp))) *
          ctrlBranchU U (k, (b, r)) (kq, (true, jq))) =
        (Uᴴ * U) (kp, jp) (kq, jq) := by
      simp only [Fintype.sum_bool, ctrlBranchU, Matrix.of_apply, star_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.mul_apply, conjTranspose_apply,
        Fintype.sum_prod_type]
    rw [hsum, hUu, Matrix.one_apply]
    by_cases h : (kp, jp) = (kq, jq)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have hne : (kp, (true, jp)) ≠ (kq, (true, jq)) := fun heq =>
        h (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2)
      simp [h, hne]

/-- Hadamard unitary on the `Bool` control qubit at every `(k, j)`. -/
private noncomputable def ctrlHadamard [DecidableEq ι] (d : ℕ) :
    Matrix (Option ι × (Bool × Fin (d + 1))) (Option ι × (Bool × Fin (d + 1))) ℂ :=
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.2 = q.2.2 then
      if p.2.1 = true ∧ q.2.1 = true then -c else c
    else 0

private lemma ctrlHadamard_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (d : ℕ) :
    ctrlHadamard (ι := ι) d ∈ Matrix.unitaryGroup (Option ι × (Bool × Fin (d + 1))) ℂ := by
  have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rcases p with ⟨kp, ⟨bp, jp⟩⟩; rcases q with ⟨kq, ⟨bq, jq⟩⟩
  by_cases hkj : kp = kq ∧ jp = jq
  · rcases hkj with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single kp]
    · simp only [Fintype.sum_bool]
      have h1 : (∑ r : Fin (d + 1),
          star (ctrlHadamard (ι := ι) d (kp, (true, r)) (kp, (bp, jp))) *
            ctrlHadamard (ι := ι) d (kp, (true, r)) (kp, (bq, jp))) =
          star (ctrlHadamard (ι := ι) d (kp, (true, jp)) (kp, (bp, jp))) *
            ctrlHadamard (ι := ι) d (kp, (true, jp)) (kp, (bq, jp)) := by
        rw [Finset.sum_eq_single jp]
        · intro r _ hr; simp [ctrlHadamard, hr]
        · intro h; exact (h (Finset.mem_univ jp)).elim
      have h2 : (∑ r : Fin (d + 1),
          star (ctrlHadamard (ι := ι) d (kp, (false, r)) (kp, (bp, jp))) *
            ctrlHadamard (ι := ι) d (kp, (false, r)) (kp, (bq, jp))) =
          star (ctrlHadamard (ι := ι) d (kp, (false, jp)) (kp, (bp, jp))) *
            ctrlHadamard (ι := ι) d (kp, (false, jp)) (kp, (bq, jp)) := by
        rw [Finset.sum_eq_single jp]
        · intro r _ hr; simp [ctrlHadamard, hr]
        · intro h; exact (h (Finset.mem_univ jp)).elim
      rw [h1, h2]
      cases bp <;> cases bq
      · simp only [ctrlHadamard, Matrix.of_apply, and_self, ↓reduceIte, Bool.false_eq_true,
          and_false, Complex.star_def, Complex.conj_ofReal]
        rw [hc2]; norm_num
      · simp [ctrlHadamard]
      · simp [ctrlHadamard]
      · simp only [ctrlHadamard, Matrix.of_apply, and_self, ↓reduceIte, Complex.star_def,
          map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg, Bool.false_eq_true, false_and]
        rw [hc2]; norm_num
    · intro k _ hk
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by simp [ctrlHadamard, hk]
    · intro h; exact (h (Finset.mem_univ kp)).elim
  · have hne : (kp, (bp, jp)) ≠ (kq, (bq, jq)) := fun h =>
      hkj ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : k = kp ∧ r = jp
    · rcases h1 with ⟨rfl, rfl⟩; simp [ctrlHadamard, hkj]
    · simp [ctrlHadamard, h1]

/-- Lemma 3.6 (`lem:decision-sign-characterization`), lower direction: any `T`-query Gram matrix
`Ψ` with `F(Ψ ⊙ |μ⟩⟨μ|, S_g ⊙ |μ⟩⟨μ|) ≥ β > 0` yields a `T`-query decision algorithm for `g`
with error `≤ (1 - β) / 2`. -/
theorem decision_sign_characterization_lower [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} (g : Dom → Bool) {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {β : ℝ} (hβ : 0 < β) {Ψ : Matrix Dom Dom ℂ} {T : ℕ}
    (hF : β ≤ rootFidelity (Ψ ⊙ distProj μ) (decSignMat g ⊙ distProj μ))
    (hConv : CanConvert inp (allOnes Dom) Ψ T) :
    ComputesWithError inp (fun x => {g x}) μ ((1 - β) / 2) T := by
  obtain ⟨d, alg, hgram⟩ := (canConvert_allOnes_iff inp Ψ T).mp hConv
  let F : ℝ := rootFidelity (Ψ ⊙ distProj μ) (decSignMat g ⊙ distProj μ)
  have hF_pos : 0 < F := lt_of_lt_of_le hβ hF
  have hF_norm : F = ‖∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) •
      alg.finalState x‖ :=
    rootFidelity_decSignMat_eq_norm hμ g alg.finalState fun x y => by
      have h := congrFun (congrFun hgram x) y
      simpa [QueryAlgorithm.gramMat_def, QueryAlgorithm.gramMatAt_apply,
        QueryAlgorithm.finalState_def] using h
  let η : EuclideanSpace ℂ (Option ι × Fin (d + 1)) :=
    (F⁻¹ : ℝ) • ∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) • alg.finalState x
  have hη_norm : ‖η‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hF_pos)), ← hF_norm,
      inv_mul_cancel₀ (ne_of_gt hF_pos)]
  obtain ⟨W, hW, hWmap⟩ := exists_unitary_mapping_unit_vec hη_norm
    (QueryAlgorithm.norm_initVec (ι := ι) d)
  let algW := alg.compFinal W hW
  let d' : ℕ := 2 * (d + 1) - 1
  have hd'_eq : Fintype.card (Bool × Fin (d + 1)) = d' + 1 := by
    simp [d']; omega
  let e0 : Bool × Fin (d + 1) ≃ Fin (d' + 1) :=
    (Fintype.equivFin (Bool × Fin (d + 1))).trans (finCongr hd'_eq)
  let e : Bool × Fin (d + 1) ≃ Fin (d' + 1) := e0.trans (Equiv.swap (e0 (false, 0)) 0)
  have he0 : e (false, 0) = 0 := by simp [e]
  let Uctrl : Fin (T + 1) →
      Matrix (Option ι × (Bool × Fin (d + 1))) (Option ι × (Bool × Fin (d + 1))) ℂ := fun t =>
    if t.1 = 0 then ctrlBranchU (algW.unitaries 0) * ctrlHadamard (ι := ι) d
    else ctrlBranchU (algW.unitaries t)
  have hUctrl : ∀ t, Uctrl t ∈ Matrix.unitaryGroup (Option ι × (Bool × Fin (d + 1))) ℂ :=
    fun t => by
    simp only [Uctrl]; split_ifs
    · exact Submonoid.mul_mem _ (ctrlBranchU_mem_unitaryGroup (algW.unitary_mem 0))
        (ctrlHadamard_mem_unitaryGroup d)
    · exact ctrlBranchU_mem_unitaryGroup (algW.unitary_mem t)
  let ctrlAlg : QueryAlgorithm inp T d' := QueryAlgorithm.ofEquiv (inp := inp) e Uctrl hUctrl
  have hexec_ctrl : ∀ (x : Dom) (t : ℕ) (ht : t ≤ T) (p : Option ι × (Bool × Fin (d + 1))),
      (QueryAlgorithm.execOn inp Uctrl x t ht *ᵥ
        (EuclideanSpace.single (none, (false, (0 : Fin (d + 1)))) (1 : ℂ) : _ → ℂ)) p =
      ((Real.sqrt 2)⁻¹ : ℝ) *
        match p.2.1 with
        | false => if p.1 = none ∧ p.2.2 = 0 then 1 else 0
        | true => (algW.stateAt x t ht : _ → ℂ) (p.1, p.2.2) := by
    intro x t; induction t with
    | zero =>
      intro _ p
      have hsingle : ∀ q : Option ι × (Bool × Fin (d + 1)),
          (EuclideanSpace.single (none, (false, (0 : Fin (d + 1)))) (1 : ℂ) : _ → ℂ) q =
            if q = (none, (false, 0)) then 1 else 0 := fun q => by
        simp [EuclideanSpace.single, PiLp.single_apply]
      have hH : ∀ r : Option ι × (Bool × Fin (d + 1)),
          ctrlHadamard (ι := ι) d r (none, (false, 0)) =
            if r.1 = none ∧ r.2.2 = 0 then ((Real.sqrt 2)⁻¹ : ℝ) else 0 := fun r => by
        by_cases h : r.1 = none ∧ r.2.2 = 0 <;> simp [ctrlHadamard, h]
      simp only [QueryAlgorithm.execOn_zero, Uctrl, Fin.val_zero,
        ↓reduceIte, Matrix.mulVec, dotProduct,
        hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        Matrix.mul_apply, hH, Fintype.sum_prod_type]
      rcases p with ⟨kp, ⟨bp, jp⟩⟩
      cases bp
      · simp only [ctrlBranchU, Matrix.of_apply, Fintype.sum_bool, zero_mul, Finset.sum_const_zero,
          zero_add]
        rw [Finset.sum_eq_single none]
        · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
          · by_cases h : kp = none ∧ jp = 0 <;> simp [h]
          · intro r _ hr; simp [hr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro k _ hk; exact Finset.sum_eq_zero fun r _ => by simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [ctrlBranchU, Matrix.of_apply, Fintype.sum_bool, zero_mul, Finset.sum_const_zero,
          add_zero]
        rw [Finset.sum_eq_single none]
        · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
          · simp only [and_self, ↓reduceIte]
            change algW.unitaries 0 (kp, jp) (none, 0) * ((Real.sqrt 2)⁻¹ : ℝ) =
              ((Real.sqrt 2)⁻¹ : ℝ) *
                (algW.unitaries 0 *ᵥ (QueryAlgorithm.initVec ι d).ofLp) (kp, jp)
            simp [Matrix.mulVec, dotProduct, QueryAlgorithm.initVec_def, EuclideanSpace.single,
              PiLp.single_apply, mul_comm]
          · intro r _ hr; simp [hr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro k _ hk; exact Finset.sum_eq_zero fun r _ => by simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k ih =>
      intro ht p
      rw [QueryAlgorithm.execOn_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hUsucc : Uctrl ⟨k + 1, Nat.lt_succ_of_le ht⟩ =
          ctrlBranchU (algW.unitaries ⟨k + 1, Nat.lt_succ_of_le ht⟩) := by
        simp [Uctrl]
      rw [hUsucc]
      have hstep : (ctrlBranchU (algW.unitaries ⟨k + 1, Nat.lt_succ_of_le ht⟩) *ᵥ
          (coherentOracleOn inp x *ᵥ
            (QueryAlgorithm.execOn inp Uctrl x k (Nat.le_of_succ_le ht) *ᵥ
              (EuclideanSpace.single (none, (false, (0 : Fin (d + 1)))) (1 : ℂ)).ofLp))) p =
          ∑ q : Option ι × (Bool × Fin (d + 1)),
            ctrlBranchU (algW.unitaries ⟨k + 1, Nat.lt_succ_of_le ht⟩) p q *
              (oraclePhase inp x q.1 *
                (QueryAlgorithm.execOn inp Uctrl x k (Nat.le_of_succ_le ht) *ᵥ
                  (EuclideanSpace.single (none, (false, (0 : Fin (d + 1)))) (1 : ℂ)).ofLp) q) := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun q _ => by rw [coherentOracleOn_def, Matrix.mulVec_diagonal]
      rw [hstep]
      simp_rw [ih (Nat.le_of_succ_le ht)]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rcases p with ⟨kp, ⟨bp, jp⟩⟩
      cases bp
      · simp only [ctrlBranchU, Matrix.of_apply, Fintype.sum_bool, zero_mul, Finset.sum_const_zero,
          zero_add]
        rw [Finset.sum_eq_single none]
        · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
          · by_cases h : kp = none ∧ jp = 0 <;> simp [h, oraclePhase_none]
          · intro r _ hr; simp [hr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro c _ hc; exact Finset.sum_eq_zero fun r _ => by simp [hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [ctrlBranchU, Matrix.of_apply, Fintype.sum_bool, zero_mul, Finset.sum_const_zero,
          add_zero]
        have hstate : (algW.stateAt x (k + 1) ht : _ → ℂ) (kp, jp) =
            ∑ c : Option ι, ∑ r : Fin (d + 1),
              algW.unitaries ⟨k + 1, Nat.lt_succ_of_le ht⟩ (kp, jp) (c, r) *
                (oraclePhase inp x c * (algW.stateAt x k (Nat.le_of_succ_le ht) : _ →
                  ℂ) (c, r)) := by
          change (algW.execUpTo x (k + 1) ht *ᵥ (QueryAlgorithm.initVec ι d).ofLp) (kp, jp) = _
          rw [QueryAlgorithm.execUpTo_def, QueryAlgorithm.execOn_succ, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
          rw [coherentOracleOn_def, Matrix.mulVec_diagonal]; rfl
        rw [hstate, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
  let σ : Option ι × Fin (d' + 1) ≃ Option ι × (Bool × Fin (d + 1)) :=
    Equiv.prodCongr (Equiv.refl _) e.symm
  let Hsub : Matrix (Option ι × Fin (d' + 1)) (Option ι × Fin (d' + 1)) ℂ :=
    (ctrlHadamard (ι := ι) d).submatrix σ σ
  have hHsub_unit : Hsub ∈ Matrix.unitaryGroup (Option ι × Fin (d' + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]
    have h1 : (ctrlHadamard (ι := ι) d)ᴴ * ctrlHadamard (ι := ι) d = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp (ctrlHadamard_mem_unitaryGroup (ι := ι) d)
    rw [h1, Matrix.submatrix_one_equiv]
  let algFinal : QueryAlgorithm inp T d' := ctrlAlg.compFinal Hsub hHsub_unit
  let M : ProjMeas (Option ι × Fin (d' + 1)) Bool := {
    proj := fun b => Matrix.diagonal fun p => if (σ p).2.1 = b then 1 else 0
    isHermitian := fun b => by
      ext p q; simp only [conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; split_ifs <;> simp
      · simp [hpq, Ne.symm hpq]
    idempotent := fun b => by
      ext p q; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; split_ifs <;> simp
      · simp [hpq]
    ortho := fun b c hbc => by
      ext p q; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
      by_cases hpq : p = q
      · subst hpq; by_cases h : (σ p).2.1 = b <;> simp [h, hbc]
      · simp [hpq]
    sum_eq_one := by
      ext p q; simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq; cases (σ p).2.1 <;> simp
      · simp [hpq] }
  have hfin_val : ∀ (x : Dom) (p : Option ι × Fin (d' + 1)),
      (algFinal.finalState x : _ → ℂ) p =
        (2 : ℂ)⁻¹ *
          ((if (σ p).1 = none ∧ (σ p).2.2 = 0 then (1 : ℂ) else 0) +
            (if (σ p).2.1 then (-1 : ℂ) else 1) * (algW.finalState x : _ →
              ℂ) ((σ p).1, (σ p).2.2)) := by
    intro x p
    have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hctrl_val : ∀ q : Option ι × Fin (d' + 1),
        (ctrlAlg.finalState x : _ → ℂ) q =
          (QueryAlgorithm.execOn inp Uctrl x T le_rfl *ᵥ
            (EuclideanSpace.single (none, (false, (0 : Fin (d + 1)))) (1 : ℂ) : _ → ℂ)) (σ q) := by
      intro q
      have hU := QueryAlgorithm.execUpTo_ofEquiv (inp := inp) e Uctrl hUctrl x T le_rfl
      have hσ0 : σ (none, (0 : Fin (d' + 1))) = (none, (false, (0 : Fin (d + 1)))) :=
        Prod.ext rfl (by change e.symm 0 = (false, 0); rw [← he0, Equiv.symm_apply_apply])
      change (ctrlAlg.execUpTo x T le_rfl *ᵥ (QueryAlgorithm.initVec ι d').ofLp) q = _
      rw [hU, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      rw [Finset.sum_eq_single (none, (0 : Fin (d' + 1))),
        Finset.sum_eq_single (none, (false, (0 : Fin (d + 1))))]
      · simp only [QueryAlgorithm.initVec_def, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
          mul_one, Matrix.submatrix_apply]
        exact congrArg (QueryAlgorithm.execOn inp Uctrl x T le_rfl (σ q)) hσ0
      · intro r _ hr; simp [EuclideanSpace.single, hr]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r _ hr; simp [QueryAlgorithm.initVec_def, EuclideanSpace.single, hr]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hstep1 : (algFinal.finalState x : _ → ℂ) p =
        ∑ r : Option ι × (Bool × Fin (d + 1)),
          ctrlHadamard (ι := ι) d (σ p) r *
            (QueryAlgorithm.execOn inp Uctrl x T le_rfl *ᵥ
              (EuclideanSpace.single (none, (false, (0 : Fin (d + 1)))) (1 : ℂ) : _ → ℂ)) r := by
      have hfin : algFinal.finalState x = applyMat Hsub (ctrlAlg.finalState x) := by
        simp only [QueryAlgorithm.finalState_def, QueryAlgorithm.stateAt_def]
        change applyMat ((ctrlAlg.compFinal Hsub hHsub_unit).totalUnitary x) _ = _
        rw [ctrlAlg.totalUnitary_compFinal Hsub hHsub_unit x, applyMat_mul]; rfl
      rw [hfin]
      change ∑ q : Option ι × Fin (d' + 1), Hsub p q * (ctrlAlg.finalState x : _ → ℂ) q = _
      simp_rw [hctrl_val]
      exact Fintype.sum_equiv σ _ _ fun q => rfl
    rw [hstep1, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (σ p).1]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      have hT : (∑ j : Fin (d + 1),
          ctrlHadamard (ι := ι) d (σ p) ((σ p).1, (true, j)) *
            (QueryAlgorithm.execOn inp Uctrl x T le_rfl *ᵥ
              (EuclideanSpace.single (none, (false, (0 : Fin (d + 1)))) (1 : ℂ) : _ → ℂ))
              ((σ p).1, (true, j))) =
          ctrlHadamard (ι := ι) d (σ p) ((σ p).1, (true, (σ p).2.2)) *
            (((Real.sqrt 2)⁻¹ : ℝ) * (algW.finalState x : _ → ℂ) ((σ p).1, (σ p).2.2)) := by
        rw [Finset.sum_eq_single (σ p).2.2]
        · rw [hexec_ctrl x T le_rfl]; rfl
        · intro j _ hj; simp [ctrlHadamard, Ne.symm hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hF' : (∑ j : Fin (d + 1),
          ctrlHadamard (ι := ι) d (σ p) ((σ p).1, (false, j)) *
            (QueryAlgorithm.execOn inp Uctrl x T le_rfl *ᵥ
              (EuclideanSpace.single (none, (false, (0 : Fin (d + 1)))) (1 : ℂ) : _ → ℂ))
              ((σ p).1, (false, j))) =
          ctrlHadamard (ι := ι) d (σ p) ((σ p).1, (false, (σ p).2.2)) *
            (((Real.sqrt 2)⁻¹ : ℝ) * (if (σ p).1 = none ∧ (σ p).2.2 = 0 then 1 else 0)) := by
        rw [Finset.sum_eq_single (σ p).2.2]
        · rw [hexec_ctrl x T le_rfl]
        · intro j _ hj; simp [ctrlHadamard, Ne.symm hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hT, hF']
      cases hb : (σ p).2.1
      · simp only [ctrlHadamard, Matrix.of_apply, and_self, ↓reduceIte, hb, Bool.false_eq_true,
          false_and, one_mul]
        calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (algW.finalState x : _ → ℂ) ((σ p).1, (σ p).2.2)) +
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                if (σ p).1 = none ∧ (σ p).2.2 = 0 then 1 else 0)
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                ((if (σ p).1 = none ∧ (σ p).2.2 = 0 then 1 else 0) +
                  (algW.finalState x : _ → ℂ) ((σ p).1, (σ p).2.2)) := by ring
          _ = _ := by rw [hc2]
      · simp only [ctrlHadamard, Matrix.of_apply, and_self, ↓reduceIte, hb,
          Bool.false_eq_true, and_false]
        calc -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (algW.finalState x : _ → ℂ) ((σ p).1, (σ p).2.2)) +
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                if (σ p).1 = none ∧ (σ p).2.2 = 0 then 1 else 0)
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                ((if (σ p).1 = none ∧ (σ p).2.2 = 0 then 1 else 0) +
                  (-1 : ℂ) * (algW.finalState x : _ → ℂ) ((σ p).1, (σ p).2.2)) := by ring
          _ = _ := by rw [hc2]
    · intro k _ hk
      exact Finset.sum_eq_zero fun r _ => by simp [ctrlHadamard, Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨d', algFinal, M, ?_⟩
  have hprob_x : ∀ x : Dom,
      (∑ s : Bool, if s ∈ ({g x} : Set Bool) then
        (star (algFinal.finalState x : _ → ℂ) ⬝ᵥ
          (M.proj s *ᵥ (algFinal.finalState x : _ → ℂ))).re else 0) =
      (1 + (if g x then (-1 : ℝ) else 1) * (inner ℂ η (alg.finalState x)).re) / 2 := by
    intro x
    rw [Finset.sum_eq_single (g x)]
    · simp only [Set.mem_singleton_iff, ↓reduceIte, M, dotProduct, Matrix.mulVec_diagonal,
        Pi.star_apply]
      have hsum_eq : (∑ p : Option ι × Fin (d' + 1),
          star ((algFinal.finalState x : _ → ℂ) p) *
            ((if (σ p).2.1 = g x then (1 : ℂ) else 0) * (algFinal.finalState x : _ → ℂ) p)) =
          ∑ q : Option ι × Fin (d + 1),
            star ((2 : ℂ)⁻¹ * ((if q = (none, 0) then 1 else 0) +
              (if g x then (-1 : ℂ) else 1) * (algW.finalState x : _ → ℂ) q)) *
            ((2 : ℂ)⁻¹ * ((if q = (none, 0) then 1 else 0) +
              (if g x then (-1 : ℂ) else 1) * (algW.finalState x : _ → ℂ) q)) := by
        have h1 : (∑ p : Option ι × Fin (d' + 1),
            star ((algFinal.finalState x : _ → ℂ) p) *
              ((if (σ p).2.1 = g x then (1 : ℂ) else 0) * (algFinal.finalState x : _ → ℂ) p)) =
            ∑ r : Option ι × (Bool × Fin (d + 1)),
              if r.2.1 = g x then
                star ((2 : ℂ)⁻¹ * ((if r.1 = none ∧ r.2.2 = 0 then (1 : ℂ) else 0) +
                  (if r.2.1 then (-1 : ℂ) else 1) * (algW.finalState x : _ → ℂ) (r.1, r.2.2))) *
                ((2 : ℂ)⁻¹ * ((if r.1 = none ∧ r.2.2 = 0 then (1 : ℂ) else 0) +
                  (if r.2.1 then (-1 : ℂ) else 1) * (algW.finalState x : _ → ℂ) (r.1, r.2.2)))
              else 0 := by
          refine Fintype.sum_equiv σ _ _ fun p => ?_
          rw [hfin_val x p]; split_ifs <;> simp
        rw [h1, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (g x)]
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [↓reduceIte, Prod.mk.injEq]
        · intro b _ hb; exact Finset.sum_eq_zero fun j _ => by simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum_eq]
      let sgn : ℂ := if g x then -1 else 1
      have hsgn_star : star sgn = sgn := by cases hgx : g x <;> simp [sgn, hgx]
      have hnorm_init : (∑ q : Option ι × Fin (d + 1),
          star (if q = (none, (0 : Fin (d + 1))) then (1 : ℂ) else 0) *
            (if q = (none, 0) then 1 else 0)) = 1 := by
        rw [Finset.sum_eq_single (none, (0 : Fin (d + 1)))]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hnorm_W : (∑ q : Option ι × Fin (d + 1),
          star ((algW.finalState x : _ → ℂ) q) * (algW.finalState x : _ → ℂ) q) = 1 := by
        change star (algW.finalState x).ofLp ⬝ᵥ (algW.finalState x).ofLp = 1
        rw [← inner_eq_star_dotProduct_left]
        have hre := inner_self_eq_norm_sq (𝕜 := ℂ) (algW.finalState x)
        have him := inner_self_im (𝕜 := ℂ) (algW.finalState x)
        apply Complex.ext
        · change RCLike.re (inner ℂ _ _) = 1; rw [hre, algW.norm_finalState x]; norm_num
        · change RCLike.im (inner ℂ _ _) = 0; rw [him]
      have hcross : (∑ q : Option ι × Fin (d + 1),
          star (if q = (none, (0 : Fin (d + 1))) then (1 : ℂ) else 0) *
            (algW.finalState x : _ → ℂ) q) = inner ℂ η (alg.finalState x) := by
        have h1 : (∑ q : Option ι × Fin (d + 1),
            star (if q = (none, (0 : Fin (d + 1))) then (1 : ℂ) else 0) *
              (algW.finalState x : _ → ℂ) q) =
            inner ℂ (QueryAlgorithm.initVec ι d) (algW.finalState x) := by
          rw [inner_eq_star_dotProduct_left]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hq : q = (none, (0 : Fin (d + 1)))
          · subst hq; simp [QueryAlgorithm.initVec_def, EuclideanSpace.single]
          · simp [QueryAlgorithm.initVec_def, EuclideanSpace.single, hq]
        have h2 : algW.finalState x = applyMat W (alg.finalState x) := by
          simp only [algW, QueryAlgorithm.finalState_def, QueryAlgorithm.stateAt_def]
          change applyMat ((alg.compFinal W hW).totalUnitary x) _ = _
          rw [alg.totalUnitary_compFinal W hW x, applyMat_mul]; rfl
        rw [h1, h2, ← hWmap, inner_applyMat_unitary hW]
      have hcross_conj : (∑ q : Option ι × Fin (d + 1),
          star ((algW.finalState x : _ → ℂ) q) *
            (if q = (none, (0 : Fin (d + 1))) then (1 : ℂ) else 0)) =
          star (inner ℂ η (alg.finalState x)) := by
        rw [← hcross, star_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : q = (none, (0 : Fin (d + 1)))
        · subst hq; simp
        · simp [hq]
      have hexpand : (∑ q : Option ι × Fin (d + 1),
          star ((2 : ℂ)⁻¹ * ((if q = (none, 0) then 1 else 0) +
            sgn * (algW.finalState x : _ → ℂ) q)) *
          ((2 : ℂ)⁻¹ * ((if q = (none, 0) then 1 else 0) +
            sgn * (algW.finalState x : _ → ℂ) q))) =
          (4 : ℂ)⁻¹ * (2 + sgn * (inner ℂ η (alg.finalState x) +
            star (inner ℂ η (alg.finalState x)))) := by
        have hterm : ∀ q : Option ι × Fin (d + 1),
            star ((2 : ℂ)⁻¹ * ((if q = (none, 0) then 1 else 0) +
              sgn * (algW.finalState x : _ → ℂ) q)) *
            ((2 : ℂ)⁻¹ * ((if q = (none, 0) then 1 else 0) +
              sgn * (algW.finalState x : _ → ℂ) q)) =
            (4 : ℂ)⁻¹ * (star (if q = (none, 0) then (1 : ℂ) else 0) *
                (if q = (none, 0) then 1 else 0) +
              sgn * (star (if q = (none, 0) then (1 : ℂ) else 0) * (algW.finalState x : _ → ℂ) q) +
              sgn * (star ((algW.finalState x : _ → ℂ) q) * (if q = (none, 0) then 1 else 0)) +
              star ((algW.finalState x : _ → ℂ) q) * (algW.finalState x : _ → ℂ) q) := fun q => by
          have h2inv : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
          simp only [star_mul', star_add, h2inv, hsgn_star]
          have h4 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
          have hsg2 : sgn * sgn = 1 := by cases hgx : g x <;> simp [sgn, hgx]
          linear_combination
            (star (if q = (none, 0) then (1 : ℂ) else 0) * (if q = (none, 0) then 1 else 0) +
             sgn * (star (if q = (none, 0) then (1 : ℂ) else 0) * (algW.finalState x : _ → ℂ) q) +
             sgn * (star ((algW.finalState x : _ → ℂ) q) * (if q = (none, 0) then 1 else 0)) +
             star ((algW.finalState x : _ → ℂ) q) * (algW.finalState x : _ → ℂ) q) * h4 +
            ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (star ((algW.finalState x : _ → ℂ) q) *
              (algW.finalState x : _ → ℂ) q)) * hsg2
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          hnorm_init, hnorm_W, hcross, hcross_conj]
        ring
      rw [hexpand]
      have hre_add : (inner ℂ η (alg.finalState x) + star (inner ℂ η (alg.finalState x))).re =
          2 * (inner ℂ η (alg.finalState x)).re := by
        rw [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
      cases hgx : g x
      · simp only [sgn, hgx, Bool.false_eq_true, ↓reduceIte, one_mul]
        have h4re : ((4 : ℂ)⁻¹ : ℂ).re = (4 : ℝ)⁻¹ := by norm_num
        have h4im : ((4 : ℂ)⁻¹ : ℂ).im = 0 := by norm_num
        simp only [Complex.mul_re, Complex.add_re, h4re, h4im, hre_add, zero_mul, sub_zero,
          Complex.re_ofNat]
        ring
      · simp only [sgn, hgx, ↓reduceIte, neg_mul, one_mul]
        have h4re : ((4 : ℂ)⁻¹ : ℂ).re = (4 : ℝ)⁻¹ := by norm_num
        have h4im : ((4 : ℂ)⁻¹ : ℂ).im = 0 := by norm_num
        simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, h4re, h4im, hre_add,
          zero_mul, sub_zero, Complex.re_ofNat]
        ring
    · intro s _ hs; simp [Set.mem_singleton_iff, hs]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [successProb_def]
  simp_rw [hprob_x]
  have hsum_val : (∑ x : Dom, μ x * ((1 + (if g x then (-1 : ℝ) else 1) *
      (inner ℂ η (alg.finalState x)).re) / 2)) = (1 + F) / 2 := by
    have h1 : (∑ x : Dom, μ x * ((1 + (if g x then (-1 : ℝ) else 1) *
        (inner ℂ η (alg.finalState x)).re) / 2)) =
        (∑ x : Dom, μ x + ∑ x : Dom, ((if g x then (-1 : ℝ) else 1) * μ x) *
          (inner ℂ η (alg.finalState x)).re) / 2 := by
      rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x : Dom, ((if g x then (-1 : ℝ) else 1) * μ x) *
        (inner ℂ η (alg.finalState x)).re = F := by
      have hinner_η : inner ℂ η
          (∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) • alg.finalState x) =
          (F : ℂ) := by
        have hsum_eq : (∑ x : Dom, (((if g x then (-1 : ℝ) else 1) * μ x : ℝ) : ℂ) •
            alg.finalState x) = (F : ℂ) • η := by
          rw [Complex.coe_smul]
          simp only [η, smul_smul, mul_inv_cancel₀ (ne_of_gt hF_pos), one_smul]
        rw [hsum_eq, inner_smul_right]
        have hre := inner_self_eq_norm_sq (𝕜 := ℂ) η
        have him := inner_self_im (𝕜 := ℂ) η
        have hη1 : inner ℂ η η = 1 := Complex.ext
          (by change RCLike.re (inner ℂ η η) = 1; rw [hre, hη_norm]; norm_num)
          (by change RCLike.im (inner ℂ η η) = 0; rw [him])
        rw [hη1, mul_one]
      have h := congrArg Complex.re hinner_η
      simp only [inner_sum, inner_smul_right, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
      exact h
    rw [h1, hμ.2, h2]
  rw [hsum_val]
  linarith

/-- Lemma 3.6 (`lem:decision-sign-characterization`): combined double inequality in `ℕ`
(for feasible decision problems, e.g. when `inp` is injective). -/
theorem decision_sign_characterization [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} (g : Dom → Bool) {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {β : ℝ} (hβ0 : 0 < β)
    (hfeas : ∃ T : ℕ, ComputesWithError inp (fun x => {g x}) μ ((1 - β) / 2) T) :
    let opt := sInf {T : ℕ | ∃ Ψ : Matrix Dom Dom ℂ, IsGramMatrix Ψ ∧
      β ≤ rootFidelity (Ψ ⊙ distProj μ) (decSignMat g ⊙ distProj μ) ∧
      CanConvert inp (allOnes Dom) Ψ T}
    distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2) ≤ opt ∧
      opt ≤ 2 * distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2) := by
  dsimp only
  have hQmem : ComputesWithError inp (fun x => {g x}) μ ((1 - β) / 2)
      (distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2)) :=
    Nat.sInf_mem (s := {T : ℕ | ComputesWithError inp (fun x => {g x}) μ ((1 - β) / 2) T}) hfeas
  obtain ⟨Ψ₀, hG₀, hF₀, hConv₀⟩ := decision_sign_characterization_upper g hμ hQmem
  have hne_opt : {T : ℕ | ∃ Ψ : Matrix Dom Dom ℂ, IsGramMatrix Ψ ∧
      β ≤ rootFidelity (Ψ ⊙ distProj μ) (decSignMat g ⊙ distProj μ) ∧
      CanConvert inp (allOnes Dom) Ψ T}.Nonempty :=
    ⟨2 * distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2), Ψ₀, hG₀, hF₀, hConv₀⟩
  refine ⟨?_, Nat.sInf_le ⟨Ψ₀, hG₀, hF₀, hConv₀⟩⟩
  obtain ⟨Ψ₁, _, hF₁, hConv₁⟩ := Nat.sInf_mem hne_opt
  exact Nat.sInf_le (decision_sign_characterization_lower g hμ hβ0 hF₁ hConv₁)

end DecisionSignCharacterization

end Papers.arxiv_2610_06835
