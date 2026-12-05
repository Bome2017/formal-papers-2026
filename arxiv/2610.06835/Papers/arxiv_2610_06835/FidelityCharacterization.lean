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

public import Papers.arxiv_2610_06835.WitnessSets

/-!
# Fidelity Characterization and Trace-Norm Bounds

This module formalizes `thm:fidelity-charecterization` and
`lem:trace-norm-upper-bound-for-boolean-functions` of arXiv:2610.06835.
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix ComplexOrder Cslib.Quantum
open scoped BigOperators InnerProductSpace MatrixOrder

private lemma star_ofReal_c (r : ℝ) : star ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by
  simp

private lemma distProj_diag_of_nonneg {Dom : Type*} {μ : Dom → ℝ} {x : Dom} (hx : 0 ≤ μ x) :
    distProj μ x x = ((μ x : ℝ) : ℂ) := by
  simp only [distProj_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private lemma posSemidef_mul_conjTranspose_self {α β : Type*} [Fintype β] (X : Matrix α β ℂ) :
    (X * Xᴴ).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self Xᴴ

private lemma trace_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix α β ℂ) (C : Matrix β α ℂ) (D : Matrix β β ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks]

/-! ### Fidelity characterization (`thm:fidelity-charecterization`) -/

section FidelityCharacterization

variable {Dom ι Ω : Type*}

/-- Pure Gram-matrix measurement construction: given `Ψ ∈ G_ε^μ(f)`, any Gram realization
`ψ : Dom → ℂ^β` of `Ψ` whose Hilbert space has `|Ω × Dom| ≤ |β|` admits a unitary `U ∈ U(β)`
and projective measurement `M` on `β` with success probability `≥ 1 - ε` under `μ`. -/
theorem exists_unitary_projMeas_of_validGram [Fintype Dom] [DecidableEq Dom]
    [Fintype Ω] {β : Type*} [Fintype β] [DecidableEq β]
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε1 : ε ≤ 1)
    {Ψ : Matrix Dom Dom ℂ} (hΨ : Ψ ∈ validGramSet f μ ε)
    (ψ : Dom → EuclideanSpace ℂ β) (hψ : ∀ x y : Dom, inner ℂ (ψ x) (ψ y) = Ψ x y)
    (hcard : Fintype.card (Ω × Dom) ≤ Fintype.card β) :
    ∃ (U : Matrix β β ℂ) (_ : U ∈ Matrix.unitaryGroup β ℂ) (M : ProjMeas β Ω),
      1 - ε ≤ ∑ x : Dom, μ x * ∑ s : Ω,
        @ite ℝ (s ∈ f x) (Classical.propDecidable _)
          (star (applyMat U (ψ x) : β → ℂ) ⬝ᵥ
            (M.proj s *ᵥ (applyMat U (ψ x) : β → ℂ))).re 0 := by
  classical
  rcases hΨ with ⟨hGram, W, ⟨W', hWpsd, hWzero, hWsum, hWtr⟩, hF⟩
  have hΩne : Nonempty Ω := by
    by_contra h
    have : IsEmpty Ω := not_nonempty_iff.mp h
    have hW0 : W = 0 := by rw [← hWsum]; simp
    rw [hW0] at hWtr; simp at hWtr
  obtain ⟨s₀⟩ := hΩne
  choose φs hφs using fun s => exists_gram_vectors (hWpsd s)
  have hφs_zero : ∀ (x : Dom) (s : Ω), s ∉ f x → φs s x = 0 := fun x s hs => by
    have hnorm : ‖φs s x‖ ^ 2 = 0 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hφs s x x, hWzero x s hs, map_zero]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (φs s x)])
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let owner : β → Ω := fun p =>
    if h : ∃ q : Ω × Dom, emb q = p then h.choose.1 else s₀
  have howner_emb : ∀ (s : Ω) (k : Dom), owner (emb (s, k)) = s := fun s k => by
    have hex : ∃ q : Ω × Dom, emb q = emb (s, k) := ⟨(s, k), rfl⟩
    simp only [owner, hex, ↓reduceDIte]
    have hq : hex.choose = (s, k) := emb.injective hex.choose_spec
    rw [hq]
  let ψμ : Dom → EuclideanSpace ℂ β := fun x => ((Real.sqrt (μ x) : ℝ) : ℂ) • ψ x
  let φμ : Dom → EuclideanSpace ℂ β := fun x =>
    (EuclideanSpace.equiv β ℂ).symm fun p =>
      if h : ∃ q : Ω × Dom, emb q = p then
        ((Real.sqrt (μ x) : ℝ) : ℂ) * (φs h.choose.1 x : Dom → ℂ) h.choose.2
      else 0
  have hφμ_emb : ∀ (x : Dom) (s : Ω) (k : Dom),
      (φμ x : β → ℂ) (emb (s, k)) = ((Real.sqrt (μ x) : ℝ) : ℂ) * (φs s x : Dom → ℂ) k := by
    intro x s k
    have hex : ∃ q : Ω × Dom, emb q = emb (s, k) := ⟨(s, k), rfl⟩
    change (if h : ∃ q : Ω × Dom, emb q = emb (s, k) then
      ((Real.sqrt (μ x) : ℝ) : ℂ) * (φs h.choose.1 x : Dom → ℂ) h.choose.2 else 0) = _
    simp only [hex, ↓reduceDIte]
    have hq : hex.choose = (s, k) := emb.injective hex.choose_spec
    rw [hq]
  have hA : ampMat ψμ * (ampMat ψμ)ᴴ = (Ψ ⊙ distProj μ)ᵀ := by
    ext x y
    rw [ampMat_mul_conjTranspose_apply]
    simp only [ψμ, inner_smul_left, inner_smul_right, hψ, transpose_apply, Matrix.hadamard_apply,
      distProj_apply, Complex.conj_ofReal]
    ring
  have hB : ampMat φμ * (ampMat φμ)ᴴ = (W ⊙ distProj μ)ᵀ := by
    ext x y
    rw [ampMat_mul_conjTranspose_apply, inner_eq_star_dotProduct_left]
    simp only [dotProduct, Pi.star_apply, transpose_apply, Matrix.hadamard_apply,
      distProj_apply, ← hWsum, Matrix.sum_apply]
    have hsum_img : (∑ p : β, star ((φμ y : β → ℂ) p) * (φμ x : β → ℂ) p) =
        ∑ q : Ω × Dom, star ((φμ y : β → ℂ) (emb q)) * (φμ x : β → ℂ) (emb q) := by
      rw [← Finset.sum_image (f := fun p => star ((φμ y : β → ℂ) p) * (φμ x : β → ℂ) p)
        (g := emb) (fun _ _ _ _ h => emb.injective h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      have hne : ¬∃ q : Ω × Dom, emb q = p := by
        rintro ⟨q, rfl⟩; exact hp (Finset.mem_image_of_mem emb (Finset.mem_univ q))
      have h0 : (φμ x : β → ℂ) p = 0 := by
        change (if h : ∃ q : Ω × Dom, emb q = p then
          ((Real.sqrt (μ x) : ℝ) : ℂ) * (φs h.choose.1 x : Dom → ℂ) h.choose.2 else 0) = 0
        exact dite_eq_right_iff.mpr fun h => (hne h).elim
      rw [h0, mul_zero]
    rw [hsum_img, Fintype.sum_prod_type]
    have hinner_s : ∀ s : Ω,
        (∑ k : Dom, star ((φμ y : β → ℂ) (emb (s, k))) * (φμ x : β → ℂ) (emb (s, k))) =
        W' s y x * (((Real.sqrt (μ x) : ℝ) : ℂ) * ((Real.sqrt (μ y) : ℝ) : ℂ)) := fun s => by
      simp_rw [hφμ_emb]
      have h1 : (∑ k : Dom,
          star (((Real.sqrt (μ y) : ℝ) : ℂ) * (φs s y : Dom → ℂ) k) *
            (((Real.sqrt (μ x) : ℝ) : ℂ) * (φs s x : Dom → ℂ) k)) =
          (∑ k : Dom, star ((φs s y : Dom → ℂ) k) * (φs s x : Dom → ℂ) k) *
            (((Real.sqrt (μ x) : ℝ) : ℂ) * ((Real.sqrt (μ y) : ℝ) : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [star_mul', star_ofReal_c]; ring
      have hdot : (∑ k : Dom, star ((φs s y : Dom → ℂ) k) * (φs s x : Dom → ℂ) k) =
          inner ℂ (φs s y) (φs s x) := (inner_eq_star_dotProduct_left (φs s y) (φs s x)).symm
      rw [h1, hdot, hφs s y x]
    simp_rw [hinner_s, ← Finset.sum_mul]
    ring
  obtain ⟨U, hU, hUhl⟩ := uhlmann_exists_unitary ψμ φμ
  let M : ProjMeas β Ω := {
    proj := fun s => Matrix.diagonal fun p => if owner p = s then 1 else 0
    isHermitian := fun s => by
      ext p q; simp only [conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; split_ifs <;> simp
      · simp [hpq, Ne.symm hpq]
    idempotent := fun s => by
      ext p q
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; split_ifs <;> simp
      · simp [hpq]
    ortho := fun s t hst => by
      ext p q
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
      by_cases hpq : p = q
      · subst hpq; by_cases h : owner p = s <;> simp [h, hst]
      · simp [hpq]
    sum_eq_one := by
      ext p q
      simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq; simp [Finset.sum_ite_eq]
      · simp [hpq] }
  refine ⟨U, hU, M, ?_⟩
  let Px : Dom → Matrix β β ℂ := fun x =>
    Matrix.diagonal fun p => if owner p ∈ f x then (1 : ℂ) else 0
  have hPx_phi : ∀ x : Dom, applyMat (Px x) (φμ x) = φμ x := fun x => by
    apply (EuclideanSpace.equiv β ℂ).injective; ext p
    change (Px x *ᵥ (φμ x : β → ℂ)) p = (φμ x : β → ℂ) p
    simp only [Px, Matrix.mulVec_diagonal]
    by_cases hp : owner p ∈ f x
    · simp [hp]
    · simp only [hp, ↓reduceIte, zero_mul]
      symm
      change (if h : ∃ q : Ω × Dom, emb q = p then _ else 0) = 0
      split_ifs with hex
      · rcases hq : hex.choose with ⟨s, k⟩
        have hpeq : emb (s, k) = p := hq ▸ hex.choose_spec
        have hs : s ∉ f x := by
          intro hsin; exact hp (by rw [← hpeq, howner_emb]; exact hsin)
        simp [hφs_zero x s hs]
      · rfl
  have hPx_herm : ∀ x : Dom, (Px x)ᴴ = Px x := fun x => by
    ext p q; simp only [Px, conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; split_ifs <;> simp
    · simp [hpq, Ne.symm hpq]
  have hinner_eq : ∀ x : Dom,
      inner ℂ (φμ x) (applyMat U (ψμ x)) =
        inner ℂ (φμ x) (applyMat (Px x) (applyMat U (ψμ x))) := fun x => by
    conv_lhs => rw [← hPx_phi x]
    rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
    change star (Px x *ᵥ (φμ x : β → ℂ)) ⬝ᵥ (applyMat U (ψμ x) : β → ℂ) =
      star (φμ x : β → ℂ) ⬝ᵥ (Px x *ᵥ (applyMat U (ψμ x) : β → ℂ))
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hPx_herm x]
  have hCS : ‖∑ x : Dom, inner ℂ (φμ x) (applyMat U (ψμ x))‖ ^ 2 ≤
      (∑ x : Dom, ‖φμ x‖ ^ 2) * (∑ x : Dom, ‖applyMat (Px x) (applyMat U (ψμ x))‖ ^ 2) := by
    calc ‖∑ x : Dom, inner ℂ (φμ x) (applyMat U (ψμ x))‖ ^ 2
        = ‖∑ x : Dom, inner ℂ (φμ x) (applyMat (Px x) (applyMat U (ψμ x)))‖ ^ 2 := by
            simp_rw [hinner_eq]
      _ ≤ (∑ x : Dom, ‖inner ℂ (φμ x) (applyMat (Px x) (applyMat U (ψμ x)))‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (∑ x : Dom, ‖φμ x‖ * ‖applyMat (Px x) (applyMat U (ψμ x))‖) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (Finset.sum_le_sum fun x _ => norm_inner_le_norm _ _) 2
      _ ≤ (∑ x : Dom, ‖φμ x‖ ^ 2) * (∑ x : Dom, ‖applyMat (Px x) (applyMat U (ψμ x))‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hphi_norm : ∑ x : Dom, ‖φμ x‖ ^ 2 = 1 := by
    have h1 : ∀ x : Dom, ‖φμ x‖ ^ 2 = ((ampMat φμ * (ampMat φμ)ᴴ) x x).re := fun x => by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ampMat_mul_conjTranspose_apply]; rfl
    simp_rw [h1, hB]
    have := congrArg Complex.re hWtr
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
  have hpsi_prob : ∑ x : Dom, ‖applyMat (Px x) (applyMat U (ψμ x))‖ ^ 2 =
      ∑ x : Dom, μ x * ∑ s : Ω,
        if s ∈ f x then
          (star (applyMat U (ψ x) : β → ℂ) ⬝ᵥ
            (M.proj s *ᵥ (applyMat U (ψ x) : β → ℂ))).re
        else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hscale : applyMat U (ψμ x) = ((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat U (ψ x) := by
      apply (EuclideanSpace.equiv β ℂ).injective; ext p
      change (U *ᵥ (ψμ x : β → ℂ)) p = ((Real.sqrt (μ x) : ℝ) : ℂ) * (U *ᵥ (ψ x : β → ℂ)) p
      simp only [ψμ, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hPx_scale : applyMat (Px x) (applyMat U (ψμ x)) =
        ((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (Px x) (applyMat U (ψ x)) := by
      rw [hscale]
      apply (EuclideanSpace.equiv β ℂ).injective; ext p
      change (Px x *ᵥ (((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat U (ψ x) : β → ℂ)) p =
        ((Real.sqrt (μ x) : ℝ) : ℂ) * (Px x *ᵥ (applyMat U (ψ x) : β → ℂ)) p
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hPx_scale, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (hμ.1 x)]
    congr 1
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_eq_star_dotProduct_left]
    change (star (Px x *ᵥ (applyMat U (ψ x) : β → ℂ)) ⬝ᵥ
        (Px x *ᵥ (applyMat U (ψ x) : β → ℂ))).re = _
    have hPx_sum : (Px x)ᴴ * Px x = ∑ s : Ω, if s ∈ f x then M.proj s else 0 := by
      ext p q
      simp only [hPx_herm x, Px, M, Matrix.diagonal_mul_diagonal, Matrix.sum_apply,
        Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (owner p)]
        · by_cases hmem : owner p ∈ f x <;> simp [hmem]
        · intro s _ hs; split_ifs <;> simp [Ne.symm hs]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hpq, ↓reduceIte]
        refine (Finset.sum_eq_zero fun s _ => ?_).symm
        split_ifs <;> simp [hpq]
    have hdot : star (Px x *ᵥ (applyMat U (ψ x) : β → ℂ)) ⬝ᵥ
        (Px x *ᵥ (applyMat U (ψ x) : β → ℂ)) =
        ∑ s : Ω, if s ∈ f x then
          star (applyMat U (ψ x) : β → ℂ) ⬝ᵥ (M.proj s *ᵥ (applyMat U (ψ x) : β → ℂ))
        else 0 := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hPx_sum,
        ← Matrix.dotProduct_mulVec, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  have hF_eq : rootFidelity (ampMat ψμ * (ampMat ψμ)ᴴ) (ampMat φμ * (ampMat φμ)ᴴ) =
      rootFidelity (W ⊙ distProj μ) (Ψ ⊙ distProj μ) := by
    have hμpsd : (distProj μ).PosSemidef := distProj_posSemidef μ
    rw [hA, hB, rootFidelity_transpose (hGram.1.hadamard hμpsd)
      ((witnessSet_posSemidef ⟨W', hWpsd, hWzero, hWsum, hWtr⟩).hadamard hμpsd),
      rootFidelity_symm]
  rw [hUhl, hF_eq, hphi_norm, one_mul, hpsi_prob] at hCS
  have hsq_le : 1 - ε ≤ (rootFidelity (W ⊙ distProj μ) (Ψ ⊙ distProj μ)) ^ 2 := by
    calc 1 - ε = (Real.sqrt (1 - ε)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hF 2
  exact le_trans hsq_le hCS

/-- Theorem 3.5 (`thm:fidelity-charecterization`), fixed-query equivalence: a `T`-query algorithm
computes `f` under `μ` with error `≤ ε` iff some `Ψ ∈ G_ε^μ(f)` is generable in `T` queries. -/
theorem computesWithError_iff_exists_validGram [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {ε : ℝ} (hε1 : ε < 1) (T : ℕ) :
    ComputesWithError inp f μ ε T ↔
      ∃ Ψ ∈ validGramSet f μ ε, CanConvert inp (allOnes Dom) Ψ T := by
  classical
  constructor
  · rintro ⟨d, alg, M, hsucc⟩
    let δ : ℝ := successProb alg M f μ
    have hδ_pos : 0 < δ := by linarith
    let β := Option ι × Fin (d + 1)
    let wVec : Ω → Dom → EuclideanSpace ℂ β := fun s x =>
      if s ∈ f x then (((Real.sqrt δ)⁻¹ : ℝ) : ℂ) • applyMat (M.proj s) (alg.finalState x) else 0
    let W' : Ω → Matrix Dom Dom ℂ := fun s =>
      Matrix.of fun x y => inner ℂ (wVec s x) (wVec s y)
    let W : Matrix Dom Dom ℂ := ∑ s : Ω, W' s
    have hW'psd : ∀ s : Ω, (W' s).PosSemidef := fun s => by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext x y; simp [W', conjTranspose_apply, inner_conj_symm], fun z => ?_⟩
      have hsum : star z ⬝ᵥ (W' s *ᵥ z) =
          inner ℂ (∑ x : Dom, z x • wVec s x) (∑ y : Dom, z y • wVec s y) := by
        simp only [dotProduct, Matrix.mulVec, W', Matrix.of_apply, Pi.star_apply,
          sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [starRingEnd_apply]; ring
      rw [hsum, Complex.nonneg_iff]
      refine ⟨?_, (inner_self_im (𝕜 := ℂ) _).symm⟩
      have hre := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ x : Dom, z x • wVec s x)
      change 0 ≤ RCLike.re (inner ℂ _ _); rw [hre]; positivity
    have hproj_norm : ∀ (s : Ω) (x : Dom),
        ‖applyMat (M.proj s) (alg.finalState x)‖ ^ 2 =
          (star (alg.finalState x : β → ℂ) ⬝ᵥ
            (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re := fun s x => by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_eq_star_dotProduct_left]
      change (star (M.proj s *ᵥ (alg.finalState x : β → ℂ)) ⬝ᵥ
          (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re = _
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        (M.isHermitian s).eq, M.idempotent s, ← Matrix.dotProduct_mulVec]
    have hproj_im : ∀ (s : Ω) (x : Dom),
        (star (alg.finalState x : β → ℂ) ⬝ᵥ
          (M.proj s *ᵥ (alg.finalState x : β → ℂ))).im = 0 := fun s x => by
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (M.posSemidef s)).2
        (alg.finalState x : β → ℂ)
      exact (Complex.nonneg_iff.mp h1).2.symm
    have hWmem : W ∈ witnessSet f μ := by
      refine ⟨W', hW'psd, fun x s hs => by simp [W', wVec, hs], rfl, ?_⟩
      have hdiag : ∀ x : Dom, W x x =
          (((δ⁻¹ * ∑ s : Ω, if s ∈ f x then
            (star (alg.finalState x : β → ℂ) ⬝ᵥ
              (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re else 0) : ℝ) : ℂ) := fun x => by
        simp only [W, Matrix.sum_apply, W', Matrix.of_apply]
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : s ∈ f x
        · simp only [wVec, hs, ↓reduceIte]
          have hre := inner_self_eq_norm_sq (𝕜 := ℂ)
            ((((Real.sqrt δ)⁻¹ : ℝ) : ℂ) • applyMat (M.proj s) (alg.finalState x))
          have him := inner_self_im (𝕜 := ℂ)
            ((((Real.sqrt δ)⁻¹ : ℝ) : ℂ) • applyMat (M.proj s) (alg.finalState x))
          apply Complex.ext
          · change RCLike.re (inner ℂ _ _) = _
            rw [hre, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hδ_pos), hproj_norm s x]
            simp
          · change RCLike.im (inner ℂ _ _) = _
            rw [him]; simp
        · simp [wVec, hs]
      have hsum_tr : (W ⊙ distProj μ).trace =
          ((∑ x : Dom, (δ⁻¹ * ∑ s : Ω, if s ∈ f x then
            (star (alg.finalState x : β → ℂ) ⬝ᵥ
              (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re else 0) * μ x : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hdiag x, distProj_diag_of_nonneg (hμ.1 x), ← Complex.ofReal_mul]
      rw [hsum_tr]
      have hval : (∑ x : Dom, (δ⁻¹ * ∑ s : Ω, if s ∈ f x then
            (star (alg.finalState x : β → ℂ) ⬝ᵥ
              (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re else 0) * μ x) = 1 := by
        have hrew : (∑ x : Dom, (δ⁻¹ * ∑ s : Ω, if s ∈ f x then
            (star (alg.finalState x : β → ℂ) ⬝ᵥ
              (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re else 0) * μ x) =
            δ⁻¹ * δ := by
          change _ = δ⁻¹ * ∑ x : Dom, μ x * ∑ s : Ω, if s ∈ f x then
            (star (alg.finalState x : β → ℂ) ⬝ᵥ
              (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re else 0
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hrew, inv_mul_cancel₀ (ne_of_gt hδ_pos)]
      rw [hval, Complex.ofReal_one]
    let ψμ : Dom → EuclideanSpace ℂ β := fun x =>
      ((Real.sqrt (μ x) : ℝ) : ℂ) • alg.finalState x
    let φμ : Dom → EuclideanSpace ℂ β := fun x =>
      ((Real.sqrt (μ x) : ℝ) : ℂ) • ∑ s : Ω, wVec s x
    have hA : ampMat ψμ * (ampMat ψμ)ᴴ = (alg.gramMat ⊙ distProj μ)ᵀ := by
      ext x y
      rw [ampMat_mul_conjTranspose_apply]
      simp only [ψμ, inner_smul_left, inner_smul_right, QueryAlgorithm.gramMat_def,
        QueryAlgorithm.gramMatAt_apply, QueryAlgorithm.finalState_def,
        transpose_apply, Matrix.hadamard_apply, distProj_apply, Complex.conj_ofReal]
      ring
    have hortho : ∀ (x y : Dom) (s t : Ω), s ≠ t → inner ℂ (wVec s x) (wVec t y) = 0 := by
      intro x y s t hst
      by_cases hs : s ∈ f x
      · by_cases ht : t ∈ f y
        · simp only [wVec, hs, ht, ↓reduceIte, inner_smul_left, inner_smul_right]
          have h0 : inner ℂ (applyMat (M.proj s) (alg.finalState x))
              (applyMat (M.proj t) (alg.finalState y)) = 0 := by
            rw [inner_eq_star_dotProduct_left]
            change star (M.proj s *ᵥ (alg.finalState x : β → ℂ)) ⬝ᵥ
                (M.proj t *ᵥ (alg.finalState y : β → ℂ)) = 0
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              (M.isHermitian s).eq, M.ortho s t hst, Matrix.vecMul_zero, zero_dotProduct]
          simp [h0]
        · simp [wVec, ht]
      · simp [wVec, hs]
    have hB : ampMat φμ * (ampMat φμ)ᴴ = (W ⊙ distProj μ)ᵀ := by
      ext x y
      rw [ampMat_mul_conjTranspose_apply]
      simp only [φμ, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
        transpose_apply, Matrix.hadamard_apply, distProj_apply, Matrix.of_apply,
        W, Matrix.sum_apply, W', Complex.conj_ofReal]
      have hdiag_sum : (∑ s : Ω, ∑ t : Ω, inner ℂ (wVec s y) (wVec t x)) =
          ∑ s : Ω, inner ℂ (wVec s y) (wVec s x) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single s]
        · intro t _ hts; exact hortho y x s t (Ne.symm hts)
        · intro h; exact (h (Finset.mem_univ s)).elim
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm, hdiag_sum]
      ring
    have hinner_val : ∑ x : Dom, inner ℂ (φμ x) (ψμ x) = ((Real.sqrt δ : ℝ) : ℂ) := by
      have hterm : ∀ x : Dom, inner ℂ (φμ x) (ψμ x) =
          (((μ x * (Real.sqrt δ)⁻¹ * ∑ s : Ω, if s ∈ f x then
            (star (alg.finalState x : β → ℂ) ⬝ᵥ
              (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re else 0) : ℝ) : ℂ) := fun x => by
        simp only [φμ, ψμ, inner_smul_left, inner_smul_right, sum_inner, Complex.conj_ofReal]
        have hsqrt_mul : ((Real.sqrt (μ x) : ℝ) : ℂ) * ((Real.sqrt (μ x) : ℝ) : ℂ) =
            ((μ x : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x)]
        let Sx : ℝ := ∑ s : Ω, if s ∈ f x then
          (star (alg.finalState x : β → ℂ) ⬝ᵥ
            (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re else 0
        have hsum_s : (∑ s : Ω, inner ℂ (wVec s x) (alg.finalState x)) =
            (((Real.sqrt δ)⁻¹ * Sx : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hs : s ∈ f x
          · simp only [wVec, hs, ↓reduceIte, inner_smul_left, Complex.conj_ofReal]
            congr 1
            rw [inner_eq_star_dotProduct_left]
            change star (M.proj s *ᵥ (alg.finalState x : β → ℂ)) ⬝ᵥ
                (alg.finalState x : β → ℂ) = _
            rw [Matrix.star_mulVec, (M.isHermitian s).eq, ← Matrix.dotProduct_mulVec]
            exact Complex.ext rfl (by simpa using hproj_im s x)
          · simp [wVec, hs]
        rw [hsum_s]
        calc ((Real.sqrt (μ x) : ℝ) : ℂ) *
              (((Real.sqrt (μ x) : ℝ) : ℂ) * (((Real.sqrt δ)⁻¹ * Sx : ℝ) : ℂ))
            = (((Real.sqrt (μ x) : ℝ) : ℂ) * ((Real.sqrt (μ x) : ℝ) : ℂ)) *
                (((Real.sqrt δ)⁻¹ * Sx : ℝ) : ℂ) := by ring
          _ = ((μ x : ℝ) : ℂ) * (((Real.sqrt δ)⁻¹ * Sx : ℝ) : ℂ) := by rw [hsqrt_mul]
          _ = (((μ x * (Real.sqrt δ)⁻¹ * Sx : ℝ) : ℂ)) := by
                rw [← Complex.ofReal_mul]; congr 1; ring
      simp_rw [hterm, ← Complex.ofReal_sum]
      congr 1
      have hrew : (∑ x : Dom, μ x * (Real.sqrt δ)⁻¹ * ∑ s : Ω, if s ∈ f x then
          (star (alg.finalState x : β → ℂ) ⬝ᵥ
            (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re else 0) =
          (Real.sqrt δ)⁻¹ * δ := by
        change _ = (Real.sqrt δ)⁻¹ * ∑ x : Dom, μ x * ∑ s : Ω, if s ∈ f x then
          (star (alg.finalState x : β → ℂ) ⬝ᵥ
            (M.proj s *ᵥ (alg.finalState x : β → ℂ))).re else 0
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hrew]
      have hsq : Real.sqrt δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hδ_pos)
      calc (Real.sqrt δ)⁻¹ * δ = (Real.sqrt δ)⁻¹ * (Real.sqrt δ * Real.sqrt δ) := by
            rw [Real.mul_self_sqrt (le_of_lt hδ_pos)]
        _ = Real.sqrt δ := by field_simp [hsq]
    have hUhl := uhlmann_inner_le ψμ φμ
    rw [hinner_val, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hA, hB] at hUhl
    have hμpsd : (distProj μ).PosSemidef := distProj_posSemidef μ
    rw [rootFidelity_transpose (alg.gramMat_isGramMatrix.1.hadamard hμpsd)
      ((witnessSet_posSemidef hWmem).hadamard hμpsd), rootFidelity_symm] at hUhl
    refine ⟨alg.gramMat, ⟨alg.gramMat_isGramMatrix, W, hWmem,
      le_trans (Real.sqrt_le_sqrt hsucc) hUhl⟩, ?_⟩
    exact (canConvert_allOnes_iff inp alg.gramMat T).mpr ⟨d, alg, rfl⟩
  · rintro ⟨Ψ, hΨ, hConv⟩
    obtain ⟨d, alg, hgram⟩ := (canConvert_allOnes_iff inp Ψ T).mp hConv
    let d' : ℕ := max d (Fintype.card (Ω × Dom))
    have hd : d ≤ d' := le_max_left _ _
    let alg' := alg.pad hd
    have hgram' : ∀ x y : Dom, inner ℂ (alg'.finalState x) (alg'.finalState y) = Ψ x y := by
      intro x y
      have h := congrFun (congrFun (alg.gramMat_pad hd) x) y
      rw [hgram] at h
      simpa [QueryAlgorithm.gramMat_def, QueryAlgorithm.gramMatAt_apply,
        QueryAlgorithm.finalState_def] using h
    have hcard : Fintype.card (Ω × Dom) ≤ Fintype.card (Option ι × Fin (d' + 1)) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      have h1 : Fintype.card (Ω × Dom) ≤ d' + 1 := Nat.le_succ_of_le (le_max_right _ _)
      rw [Fintype.card_prod] at h1
      have h2 : d' + 1 ≤ (Fintype.card ι + 1) * (d' + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact le_trans h1 h2
    obtain ⟨U, hU, M, hsucc⟩ := exists_unitary_projMeas_of_validGram hμ (le_of_lt hε1) hΨ
      alg'.finalState hgram' hcard
    refine ⟨d', alg'.compFinal U hU, M, ?_⟩
    have hfin : ∀ x : Dom, (alg'.compFinal U hU).finalState x = applyMat U (alg'.finalState x) :=
      fun x => by
        simp only [QueryAlgorithm.finalState_def, QueryAlgorithm.stateAt_def]
        change applyMat ((alg'.compFinal U hU).totalUnitary x) (QueryAlgorithm.initVec ι d') = _
        rw [alg'.totalUnitary_compFinal U hU x, applyMat_mul]
        rfl
    simpa [successProb_def, hfin] using hsucc

/-- Extended-natural state-generation query cost `Q_∞(Ψ) ∈ ℕ∞`. -/
@[expose] noncomputable def gramQueryCost [Fintype ι] [DecidableEq ι]
    (inp : Dom → ι → Bool) (Ψ : Matrix Dom Dom ℂ) : ENat :=
  sInf {t : ENat | ∃ T : ℕ, t = T ∧ CanConvert inp (allOnes Dom) Ψ T}

/-- Theorem 3.5 (`thm:fidelity-charecterization`): `Q_ε^μ(f) = min_{Ψ ∈ G_ε^μ(f)} Q(Ψ)`. -/
theorem fidelity_characterization [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {ε : ℝ} (hε1 : ε < 1) :
    distQueryComplexity inp f μ ε =
      sInf {T : ℕ | ∃ Ψ ∈ validGramSet f μ ε, CanConvert inp (allOnes Dom) Ψ T} := by
  rw [distQueryComplexity_def]
  congr 1; ext T
  exact computesWithError_iff_exists_validGram hμ hε1 T

/-- Theorem 3.5 (`thm:fidelity-charecterization`) in `ℕ∞`: unconditionally equals the infimum of
`gramQueryCost inp Ψ` over `Ψ ∈ G_ε^μ(f)` (and equals `(distQueryComplexity : ℕ∞)` whenever
feasible). -/
theorem fidelity_characterization_enat [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {ε : ℝ} (hε1 : ε < 1)
    (hfeas : ∃ T : ℕ, ComputesWithError inp f μ ε T) :
    (distQueryComplexity inp f μ ε : ENat) =
      ⨅ Ψ ∈ validGramSet f μ ε, gramQueryCost inp Ψ := by
  apply le_antisymm
  · refine le_iInf fun Ψ => le_iInf fun hΨ => ?_
    refine le_sInf ?_
    rintro _ ⟨T, rfl, hConv⟩
    exact Nat.cast_le.mpr (Nat.sInf_le
      ((computesWithError_iff_exists_validGram hμ hε1 T).mpr ⟨Ψ, hΨ, hConv⟩))
  · have hmem : ComputesWithError inp f μ ε (distQueryComplexity inp f μ ε) :=
      Nat.sInf_mem (s := {T : ℕ | ComputesWithError inp f μ ε T}) hfeas
    obtain ⟨Ψ, hΨ, hConv⟩ := (computesWithError_iff_exists_validGram hμ hε1 _).mp hmem
    refine iInf_le_of_le Ψ (iInf_le_of_le hΨ ?_)
    exact sInf_le ⟨distQueryComplexity inp f μ ε, rfl, hConv⟩

end FidelityCharacterization

/-! ### Trace-norm upper bounds (`lem:trace-norm-upper-bound-for-boolean-functions`) -/

section TraceNormBounds

variable {Dom Ω : Type*}

/-- Lemma 3.7 (`lem:trace-norm-upper-bound-for-boolean-functions`), part 1 (functional problems):
for `f : Dom → Ω` and `Ψ ∈ G_ε^μ(f)`, `‖Ψ ⊙ Δ_f ⊙ |μ⟩⟨μ|‖_tr ≤ 4 √ε`. -/
theorem traceNorm_funcDisagree_le [Fintype Dom] [DecidableEq Dom] [Fintype Ω] [DecidableEq Ω]
    {f : Dom → Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε1 : ε ≤ 1)
    {Ψ : Matrix Dom Dom ℂ} (hΨ : Ψ ∈ validGramSet (fun x => {f x}) μ ε) :
    (Ψ ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm ≤ 4 * Real.sqrt ε := by
  rcases hΨ with ⟨hGram, W, hW, hF⟩
  have hμpsd : (distProj μ).PosSemidef := distProj_posSemidef μ
  have hWpsd : W.PosSemidef := witnessSet_posSemidef hW
  have hWdis : W ⊙ funcDisagreeMat f = 0 := ((mem_witnessSet_func_iff f μ W).mp hW).2.1
  have hWtr : (W ⊙ distProj μ).trace = 1 := witnessSet_trace_distProj hW
  have hΨtr : (Ψ ⊙ distProj μ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, hGram.2, one_mul]
    have hsum : (∑ x : Dom, distProj μ x x) = ((∑ x : Dom, μ x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => distProj_diag_of_nonneg (hμ.1 x)
    rw [hsum, hμ.2, Complex.ofReal_one]
  let ρ := W ⊙ distProj μ
  let σ := Ψ ⊙ distProj μ
  have hFvdG := (fuchs_van_de_graaf_priors ⟨hWpsd.hadamard hμpsd, hWtr⟩
    ⟨hGram.1.hadamard hμpsd, hΨtr⟩ (p₀ := 1 / 2) (p₁ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)).2
  have hhalf : (((1 / 2 : ℝ) : ℂ) • ρ - ((1 / 2 : ℝ) : ℂ) • σ).traceNorm =
      (1 / 2) * (ρ - σ).traceNorm := by
    rw [← smul_sub, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hF2 : 1 - ε ≤ (rootFidelity ρ σ) ^ 2 := by
    calc 1 - ε = (Real.sqrt (1 - ε)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hF 2
  have htr_diff : (σ - ρ).traceNorm ≤ 2 * Real.sqrt ε := by
    rw [hhalf] at hFvdG
    have hcoef : 1 - 4 * (1 / 2 : ℝ) * (1 / 2) * rootFidelity ρ σ ^ 2 =
        1 - rootFidelity ρ σ ^ 2 := by ring
    rw [hcoef] at hFvdG
    have h4 : (1 / 2) * (ρ - σ).traceNorm ≤ Real.sqrt ε :=
      hFvdG.trans (Real.sqrt_le_sqrt (by linarith))
    have hneg : σ - ρ = -(ρ - σ) := by abel
    rw [hneg, Matrix.traceNorm_neg]
    linarith
  let X : Matrix Dom Dom ℂ := σ - ρ
  have hXH : X.IsHermitian :=
    (hGram.1.hadamard hμpsd).isHermitian.sub (hWpsd.hadamard hμpsd).isHermitian
  have hXdis : Ψ ⊙ funcDisagreeMat f ⊙ distProj μ = X ⊙ funcDisagreeMat f := by
    ext x y
    have h0 := congrFun (congrFun hWdis x) y
    simp only [Matrix.hadamard_apply, Matrix.zero_apply] at h0
    simp only [X, σ, ρ, Matrix.sub_apply, Matrix.hadamard_apply]
    calc Ψ x y * funcDisagreeMat f x y * distProj μ x y
        = (Ψ x y * distProj μ x y - W x y * distProj μ x y) * funcDisagreeMat f x y +
          (W x y * funcDisagreeMat f x y) * distProj μ x y := by ring
      _ = (Ψ x y * distProj μ x y - W x y * distProj μ x y) * funcDisagreeMat f x y := by
          rw [h0, zero_mul, add_zero]
  have hdecomp : X ⊙ funcDisagreeMat f = X - X ⊙ funcAgreeMat f := by
    ext x y
    simp only [Matrix.hadamard_apply, Matrix.sub_apply, funcDisagreeMat_apply, funcAgreeMat_apply
      ]
    by_cases h : f x = f y <;> simp [h]
  rw [hXdis, hdecomp]
  have htri : (X - X ⊙ funcAgreeMat f).traceNorm ≤
      X.traceNorm + (X ⊙ funcAgreeMat f).traceNorm := by
    simpa [sub_eq_add_neg, traceNorm_neg] using traceNorm_add_le X (-(X ⊙ funcAgreeMat f))
  have hagree : (X ⊙ funcAgreeMat f).traceNorm ≤ X.traceNorm :=
    traceNorm_hadamard_le_of_isGramMatrix hXH (funcAgreeMat_isGramMatrix f)
  linarith

/-- Lemma 3.7 (`lem:trace-norm-upper-bound-for-boolean-functions`), part 2 (decision problems):
for `g : Dom → Bool` and `Ψ ∈ G_ε^μ(g)` with `0 ≤ ε ≤ 1/2`,
`‖Ψ ⊙ Δ_g ⊙ |μ⟩⟨μ|‖_tr ≤ 2 √(ε (1 - ε))`. -/
theorem traceNorm_decision_disagree_le [Fintype Dom] [DecidableEq Dom]
    {g : Dom → Bool} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    {Ψ : Matrix Dom Dom ℂ} (hΨ : Ψ ∈ validGramSet (fun x => {g x}) μ ε) :
    (Ψ ⊙ funcDisagreeMat g ⊙ distProj μ).traceNorm ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  let p0 : ℝ := ∑ x : Dom, if g x = false then μ x else 0
  let p1 : ℝ := ∑ x : Dom, if g x = true then μ x else 0
  have hp0_nn : 0 ≤ p0 := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact hμ.1 x
    · exact le_rfl
  have hp1_nn : 0 ≤ p1 := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact hμ.1 x
    · exact le_rfl
  have hp_sum : p0 + p1 = 1 := by
    simp only [p0, p1, ← Finset.sum_add_distrib]
    rw [← hμ.2]
    refine Finset.sum_congr rfl fun x _ => by cases g x <;> simp
  by_cases hp : p0 = 0 ∨ p1 = 0
  · have hzero : Ψ ⊙ funcDisagreeMat g ⊙ distProj μ = 0 := by
      ext x y
      simp only [Matrix.hadamard_apply, funcDisagreeMat_apply, distProj_apply,
        Matrix.zero_apply]
      by_cases hxy : g x = g y
      · simp [hxy]
      · have h0_or : μ x = 0 ∨ μ y = 0 := by
          rcases hp with hp0 | hp1
          · have hall : ∀ z : Dom, g z = false → μ z = 0 := fun z hz => by
              have hle : (if g z = false then μ z else 0) ≤ p0 :=
                Finset.single_le_sum (f := fun w => if g w = false then μ w else 0)
                  (fun w _ => by
                    split_ifs
                    · exact hμ.1 w
                    · exact le_rfl)
                  (Finset.mem_univ z)
              simp only [hz, ↓reduceIte, hp0] at hle
              exact le_antisymm hle (hμ.1 z)
            cases hgx : g x <;> cases hgy : g y
            · exact (hxy (hgx.trans hgy.symm)).elim
            · exact Or.inl (hall x hgx)
            · exact Or.inr (hall y hgy)
            · exact (hxy (hgx.trans hgy.symm)).elim
          · have hall : ∀ z : Dom, g z = true → μ z = 0 := fun z hz => by
              have hle : (if g z = true then μ z else 0) ≤ p1 :=
                Finset.single_le_sum (f := fun w => if g w = true then μ w else 0)
                  (fun w _ => by
                    split_ifs
                    · exact hμ.1 w
                    · exact le_rfl)
                  (Finset.mem_univ z)
              simp only [hz, ↓reduceIte, hp1] at hle
              exact le_antisymm hle (hμ.1 z)
            cases hgx : g x <;> cases hgy : g y
            · exact (hxy (hgx.trans hgy.symm)).elim
            · exact Or.inr (hall y hgy)
            · exact Or.inl (hall x hgx)
            · exact (hxy (hgx.trans hgy.symm)).elim
        rcases h0_or with hx0 | hy0
        · simp [hx0]
        · simp [hy0]
    rw [hzero, traceNorm_zero]
    positivity
  · push Not at hp
    have hp0_pos : 0 < p0 := lt_of_le_of_ne hp0_nn (Ne.symm hp.1)
    have hp1_pos : 0 < p1 := lt_of_le_of_ne hp1_nn (Ne.symm hp.2)
    obtain ⟨ψ0, hψ0⟩ := exists_gram_vectors hΨ.1.1
    let β := Bool × Dom
    let ψ : Dom → EuclideanSpace ℂ β := fun x =>
      (EuclideanSpace.equiv β ℂ).symm fun p => if p.1 = false then (ψ0 x : Dom → ℂ) p.2 else 0
    have hψ : ∀ x y : Dom, inner ℂ (ψ x) (ψ y) = Ψ x y := fun x y => by
      rw [← hψ0 x y, inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
      simp only [dotProduct, Pi.star_apply, ψ]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp
    have hcard : Fintype.card (Bool × Dom) ≤ Fintype.card β := le_rfl
    obtain ⟨U, hU, M, hsucc⟩ := exists_unitary_projMeas_of_validGram hμ (by linarith) hΨ
      ψ hψ hcard
    let φ : Dom → EuclideanSpace ℂ β := fun x => applyMat U (ψ x)
    have hφ : ∀ x y : Dom, inner ℂ (φ x) (φ y) = Ψ x y := fun x y => by
      rw [inner_applyMat_unitary hU, hψ]
    let B0 : Matrix β {x : Dom // g x = false} ℂ :=
      Matrix.of fun k x => ((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) k
    let B1 : Matrix β {x : Dom // g x = true} ℂ :=
      Matrix.of fun k x => ((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) k
    let σ0 : Matrix β β ℂ := ((p0⁻¹ : ℝ) : ℂ) • (B0 * B0ᴴ)
    let σ1 : Matrix β β ℂ := ((p1⁻¹ : ℝ) : ℂ) • (B1 * B1ᴴ)
    have hσ0_psd : σ0.PosSemidef := by
      have hc : (0 : ℂ) ≤ ((p0⁻¹ : ℝ) : ℂ) :=
        Complex.nonneg_iff.mpr ⟨by simpa using inv_nonneg.mpr hp0_nn, by simp⟩
      exact (posSemidef_mul_conjTranspose_self B0).smul hc
    have hσ1_psd : σ1.PosSemidef := by
      have hc : (0 : ℂ) ≤ ((p1⁻¹ : ℝ) : ℂ) :=
        Complex.nonneg_iff.mpr ⟨by simpa using inv_nonneg.mpr hp1_nn, by simp⟩
      exact (posSemidef_mul_conjTranspose_self B1).smul hc
    have hnorm_φ : ∀ x : Dom, (∑ k : β, (φ x : β → ℂ) k * star ((φ x : β → ℂ) k)) = 1 := fun x => by
      have h1 : inner ℂ (φ x) (φ x) = 1 := by rw [hφ x x]; exact hΨ.1.2 x
      rw [inner_eq_star_dotProduct_left] at h1
      simpa [dotProduct, Pi.star_apply, mul_comm] using h1
    have hB0_tr : (B0 * B0ᴴ).trace = (p0 : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, B0,
        Matrix.of_apply, star_mul', star_ofReal_c]
      rw [Finset.sum_comm]
      have hsub : ∀ x : {x : Dom // g x = false},
          (∑ k : β, (((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) k) *
            (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k))) = ((μ x.1 : ℝ) : ℂ) :=
        fun x => by
          have h1 : (∑ k : β, (((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) k) *
              (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k))) =
              (((Real.sqrt (μ x.1) : ℝ) : ℂ) * ((Real.sqrt (μ x.1) : ℝ) : ℂ)) *
                (∑ k : β, (φ x.1 : β → ℂ) k * star ((φ x.1 : β → ℂ) k)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1, hnorm_φ x.1, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x.1)]
      simp_rw [hsub]
      rw [← Complex.ofReal_sum]
      congr 1
      simp only [p0]
      rw [← Finset.sum_subtype (Finset.univ.filter fun x => g x = false) (fun x => by simp)
        (f := μ), Finset.sum_filter]
    have hB1_tr : (B1 * B1ᴴ).trace = (p1 : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, B1,
        Matrix.of_apply, star_mul', star_ofReal_c]
      rw [Finset.sum_comm]
      have hsub : ∀ x : {x : Dom // g x = true},
          (∑ k : β, (((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) k) *
            (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k))) = ((μ x.1 : ℝ) : ℂ) :=
        fun x => by
          have h1 : (∑ k : β, (((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) k) *
              (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k))) =
              (((Real.sqrt (μ x.1) : ℝ) : ℂ) * ((Real.sqrt (μ x.1) : ℝ) : ℂ)) *
                (∑ k : β, (φ x.1 : β → ℂ) k * star ((φ x.1 : β → ℂ) k)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1, hnorm_φ x.1, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x.1)]
      simp_rw [hsub]
      rw [← Complex.ofReal_sum]
      congr 1
      simp only [p1]
      rw [← Finset.sum_subtype (Finset.univ.filter fun x => g x = true) (fun x => by simp)
        (f := μ), Finset.sum_filter]
    have hσ0_tr : σ0.trace = 1 := by
      simp only [σ0, Matrix.trace_smul, hB0_tr, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt hp0_pos), Complex.ofReal_one]
    have hσ1_tr : σ1.trace = 1 := by
      simp only [σ1, Matrix.trace_smul, hB1_tr, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt hp1_pos), Complex.ofReal_one]
    have hp0σ0 : (p0 : ℂ) • σ0 = B0 * B0ᴴ := by
      simp [σ0, smul_smul, mul_inv_cancel₀ (ne_of_gt hp0_pos)]
    have hp1σ1 : (p1 : ℂ) • σ1 = B1 * B1ᴴ := by
      simp [σ1, smul_smul, mul_inv_cancel₀ (ne_of_gt hp1_pos)]
    have hhelstrom_in : 1 - ε ≤ p0 * (M.proj false * σ0).trace.re +
        p1 * ((1 - M.proj false) * σ1).trace.re := by
      have hM1 : M.proj true = 1 - M.proj false := by
        have h := M.sum_eq_one
        simp only [Fintype.sum_bool] at h
        exact eq_sub_of_add_eq h
      have htr0 : p0 * (M.proj false * σ0).trace.re =
          ∑ x : Dom, if g x = false then
            μ x * (star (φ x : β → ℂ) ⬝ᵥ (M.proj false *ᵥ (φ x : β → ℂ))).re else 0 := by
        have h1 : ((p0 : ℂ) * (M.proj false * σ0).trace) = (M.proj false * (B0 * B0ᴴ)).trace := by
          rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hp0σ0]
        have h2 : (M.proj false * (B0 * B0ᴴ)).trace =
            ∑ x : {x : Dom // g x = false},
              ((μ x.1 : ℝ) : ℂ) * (star (φ x.1 : β → ℂ) ⬝ᵥ (M.proj false *ᵥ (φ x.1 : β → ℂ))) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, B0,
            Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
            star_mul', star_ofReal_c]
          calc ∑ k : β, ∑ l : β, ∑ x : {x : Dom // g x = false},
                  M.proj false k l * ((((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) l) *
                    (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k)))
              = ∑ k : β, ∑ x : {x : Dom // g x = false}, ∑ l : β,
                  M.proj false k l * ((((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) l) *
                    (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k))) := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ x : {x : Dom // g x = false}, ∑ k : β, ∑ l : β,
                  M.proj false k l * ((((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) l) *
                    (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k))) := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ =>
                  Finset.sum_congr rfl fun l _ => ?_
                have hmx : ((Real.sqrt (μ x.1) : ℝ) : ℂ) * ((Real.sqrt (μ x.1) : ℝ) : ℂ) =
                    ((μ x.1 : ℝ) : ℂ) := by
                  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x.1)]
                calc M.proj false k l * ((((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) l) *
                      (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k)))
                    = (((Real.sqrt (μ x.1) : ℝ) : ℂ) * ((Real.sqrt (μ x.1) : ℝ) : ℂ)) *
                        (star ((φ x.1 : β → ℂ) k) * (M.proj false k l * (φ x.1 : β → ℂ) l)) := by
                        ring
                  _ = _ := by rw [hmx]
        have hre := congrArg Complex.re (h1.trans h2)
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum] at hre
        rw [hre]
        rw [← Finset.sum_subtype (Finset.univ.filter fun x => g x = false) (fun x => by simp)
          (f := fun x => μ x * (star (φ x : β → ℂ) ⬝ᵥ (M.proj false *ᵥ (φ x : β → ℂ))).re),
          Finset.sum_filter]
      have htr1 : p1 * ((1 - M.proj false) * σ1).trace.re =
          ∑ x : Dom, if g x = true then
            μ x * (star (φ x : β → ℂ) ⬝ᵥ (M.proj true *ᵥ (φ x : β → ℂ))).re else 0 := by
        rw [← hM1]
        have h1 : ((p1 : ℂ) * (M.proj true * σ1).trace) = (M.proj true * (B1 * B1ᴴ)).trace := by
          rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hp1σ1]
        have h2 : (M.proj true * (B1 * B1ᴴ)).trace =
            ∑ x : {x : Dom // g x = true},
              ((μ x.1 : ℝ) : ℂ) * (star (φ x.1 : β → ℂ) ⬝ᵥ (M.proj true *ᵥ (φ x.1 : β → ℂ))) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, B1,
            Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
            star_mul', star_ofReal_c]
          calc ∑ k : β, ∑ l : β, ∑ x : {x : Dom // g x = true},
                  M.proj true k l * ((((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) l) *
                    (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k)))
              = ∑ k : β, ∑ x : {x : Dom // g x = true}, ∑ l : β,
                  M.proj true k l * ((((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) l) *
                    (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k))) := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ x : {x : Dom // g x = true}, ∑ k : β, ∑ l : β,
                  M.proj true k l * ((((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) l) *
                    (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k))) := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ =>
                  Finset.sum_congr rfl fun l _ => ?_
                have hmx : ((Real.sqrt (μ x.1) : ℝ) : ℂ) * ((Real.sqrt (μ x.1) : ℝ) : ℂ) =
                    ((μ x.1 : ℝ) : ℂ) := by
                  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x.1)]
                calc M.proj true k l * ((((Real.sqrt (μ x.1) : ℝ) : ℂ) * (φ x.1 : β → ℂ) l) *
                      (((Real.sqrt (μ x.1) : ℝ) : ℂ) * star ((φ x.1 : β → ℂ) k)))
                    = (((Real.sqrt (μ x.1) : ℝ) : ℂ) * ((Real.sqrt (μ x.1) : ℝ) : ℂ)) *
                        (star ((φ x.1 : β → ℂ) k) * (M.proj true k l * (φ x.1 : β → ℂ) l)) := by
                        ring
                  _ = _ := by rw [hmx]
        have hre := congrArg Complex.re (h1.trans h2)
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum] at hre
        rw [hre]
        rw [← Finset.sum_subtype (Finset.univ.filter fun x => g x = true) (fun x => by simp)
          (f := fun x => μ x * (star (φ x : β → ℂ) ⬝ᵥ (M.proj true *ᵥ (φ x : β → ℂ))).re),
          Finset.sum_filter]
      rw [htr0, htr1, ← Finset.sum_add_distrib]
      refine le_trans hsucc (le_of_eq ?_)
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (g x)]
      · cases hgx : g x <;> simp [φ]
      · intro s _ hs; simp [Set.mem_singleton_iff, hs]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hM_le_one : (1 - M.proj false).PosSemidef := by
      have hM1 : 1 - M.proj false = M.proj true := by
        have h := M.sum_eq_one; simp only [Fintype.sum_bool] at h
        exact (eq_sub_of_add_eq h).symm
      rw [hM1]; exact M.posSemidef true
    have hHel := (helstrom_with_priors ⟨hσ0_psd, hσ0_tr⟩ ⟨hσ1_psd, hσ1_tr⟩
      hp0_nn hp1_nn hp_sum).1 (M.proj false) (1 - M.proj false) (M.posSemidef false) hM_le_one
      (by abel)
    have herr_sum : p0 * ((1 - M.proj false) * σ0).trace.re + p1 * (M.proj false * σ1).trace.re =
        1 - (p0 * (M.proj false * σ0).trace.re + p1 * ((1 - M.proj false) * σ1).trace.re) := by
      have h0 : ((1 - M.proj false) * σ0).trace.re = 1 - (M.proj false * σ0).trace.re := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ0_tr, Complex.sub_re,
          Complex.one_re]
      have h1 : ((1 - M.proj false) * σ1).trace.re = 1 - (M.proj false * σ1).trace.re := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ1_tr, Complex.sub_re,
          Complex.one_re]
      rw [h0, h1]
      nlinarith [hp_sum]
    have hdiff_ge : 1 - 2 * ε ≤ ((p0 : ℂ) • σ0 - (p1 : ℂ) • σ1).traceNorm := by linarith
    -- Identify ‖Ψ ⊙ Δ_g ⊙ |μ⟩⟨μ|‖_tr = 2 √(p0 p1) F(σ0, σ1)
    let e : {x : Dom // g x = false} ⊕ {x : Dom // g x = true} ≃ Dom :=
      { toFun := fun z => match z with | Sum.inl x => x.1 | Sum.inr x => x.1
        invFun := fun x => if h : g x = false then Sum.inl ⟨x, h⟩
                           else Sum.inr ⟨x, Bool.eq_true_of_not_eq_false h⟩
        left_inv := fun z => by
          cases z with
          | inl x => simp [x.2]
          | inr x => simp [x.2]
        right_inv := fun x => by
          by_cases h : g x = false <;> simp [h] }
    have hsub_block : (Ψ ⊙ funcDisagreeMat g ⊙ distProj μ).submatrix e e =
        Matrix.fromBlocks 0 (B0ᴴ * B1) (B1ᴴ * B0) 0 := by
      ext a b
      cases a with
      | inl x =>
        cases b with
        | inl y => simp [e, Matrix.fromBlocks, funcDisagreeMat_apply, x.2, y.2]
        | inr y =>
          simp only [Matrix.submatrix_apply, Matrix.hadamard_apply, funcDisagreeMat_apply,
            distProj_apply,
            Matrix.of_apply, e, Equiv.coe_fn_mk, x.2, y.2, ne_eq, Bool.false_eq_true,
            not_false_eq_true, ↓reduceIte, mul_one, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply,
            conjTranspose_apply, B0, B1, star_mul', star_ofReal_c]
          rw [← hφ x.1 y.1, inner_eq_star_dotProduct_left]
          simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      | inr x =>
        cases b with
        | inl y =>
          simp only [Matrix.submatrix_apply, Matrix.hadamard_apply, funcDisagreeMat_apply,
            distProj_apply,
            Matrix.of_apply, e, Equiv.coe_fn_mk, x.2, y.2, ne_eq, Bool.true_eq_false,
            not_false_eq_true, ↓reduceIte, mul_one, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply,
            conjTranspose_apply, B0, B1, star_mul', star_ofReal_c]
          rw [← hφ x.1 y.1, inner_eq_star_dotProduct_left]
          simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        | inr y => simp [e, Matrix.fromBlocks, funcDisagreeMat_apply, x.2, y.2]
    have hX : (B0ᴴ * B1)ᴴ = B1ᴴ * B0 := by simp [Matrix.conjTranspose_mul]
    have htn_eq : (Ψ ⊙ funcDisagreeMat g ⊙ distProj μ).traceNorm =
        2 * Real.sqrt (p0 * p1) * rootFidelity σ0 σ1 := by
      rw [← traceNorm_submatrix_equiv e, hsub_block, ← hX, traceNorm_fromBlocks_offDiag,
        trace_sqrt_mul_conjTranspose_eq (B0ᴴ * B1), ← two_mul]
      have hfid_pad : (CFC.sqrt ((B0ᴴ * B1)ᴴ * (B0ᴴ * B1))).trace.re =
          Real.sqrt (p0 * p1) * rootFidelity σ0 σ1 := by
        let C0 : Matrix β Dom ℂ := Matrix.of fun k x =>
          if g x = false then ((Real.sqrt (μ x) : ℝ) : ℂ) * (φ x : β → ℂ) k else 0
        let C1 : Matrix β Dom ℂ := Matrix.of fun k x =>
          if g x = true then ((Real.sqrt (μ x) : ℝ) : ℂ) * (φ x : β → ℂ) k else 0
        have hC0 : C0 * C0ᴴ = B0 * B0ᴴ := by
          ext k l
          simp only [Matrix.mul_apply, conjTranspose_apply, C0, B0, Matrix.of_apply]
          rw [← Finset.sum_subtype (Finset.univ.filter fun x => g x = false) (fun x => by simp)
            (f := fun x => (((Real.sqrt (μ x) : ℝ) : ℂ) * (φ x : β → ℂ) k) *
              star (((Real.sqrt (μ x) : ℝ) : ℂ) * (φ x : β → ℂ) l)),
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        have hC1 : C1 * C1ᴴ = B1 * B1ᴴ := by
          ext k l
          simp only [Matrix.mul_apply, conjTranspose_apply, C1, B1, Matrix.of_apply]
          rw [← Finset.sum_subtype (Finset.univ.filter fun x => g x = true) (fun x => by simp)
            (f := fun x => (((Real.sqrt (μ x) : ℝ) : ℂ) * (φ x : β → ℂ) k) *
              star (((Real.sqrt (μ x) : ℝ) : ℂ) * (φ x : β → ℂ) l)),
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        have hC01_sub : (C0ᴴ * C1).submatrix e e = Matrix.fromBlocks 0 (B0ᴴ * B1) 0 0 := by
          ext a b
          cases a with
          | inl x =>
            cases b with
            | inl y =>
              simp [Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply, C0, C1, e,
                x.2, y.2]
            | inr y =>
              simp [Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply, C0, C1, B0, B1,
                e, x.2, y.2]
          | inr x =>
            cases b with
            | inl y =>
              simp [Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply, C0, C1, e,
                x.2, y.2]
            | inr y =>
              simp [Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply, C0, C1, e,
                x.2, y.2]
        have hC01_tn : (C0ᴴ * C1).traceNorm = (CFC.sqrt ((B0ᴴ * B1)ᴴ * (B0ᴴ * B1))).trace.re := by
          rw [← traceNorm_submatrix_equiv e, hC01_sub]
          have hsq : (Matrix.fromBlocks (0 : Matrix {x // g x = false} {x // g x = false} ℂ)
              (B0ᴴ * B1) 0 0)ᴴ * Matrix.fromBlocks 0 (B0ᴴ * B1) 0 0 =
              Matrix.fromBlocks 0 0 0 ((B0ᴴ * B1)ᴴ * (B0ᴴ * B1)) := by
            simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
          simp only [Matrix.traceNorm, hsq,
            cfc_sqrt_fromBlocks_diag Matrix.PosSemidef.zero
              (Matrix.posSemidef_conjTranspose_mul_self (B0ᴴ * B1)),
            trace_fromBlocks_diag, CFC.sqrt_zero, Matrix.trace_zero, zero_add]
        rw [← hC01_tn, traceNorm_conjTranspose_mul_eq_rootFidelity C1 C0, hC0, hC1,
          ← hp0σ0, ← hp1σ1, rootFidelity_smul hσ1_psd hσ0_psd hp1_nn hp0_nn,
          mul_comm p1 p0, rootFidelity_symm]
      rw [hfid_pad]; ring
    rw [htn_eq]
    have hFvdG := (fuchs_van_de_graaf_priors ⟨hσ0_psd, hσ0_tr⟩ ⟨hσ1_psd, hσ1_tr⟩
      hp0_nn hp1_nn hp_sum).2
    have hsq_le : ((p0 : ℂ) • σ0 - (p1 : ℂ) • σ1).traceNorm ^ 2 ≤
        1 - 4 * p0 * p1 * rootFidelity σ0 σ1 ^ 2 := by
      have h1_ge : 0 ≤ 1 - 4 * p0 * p1 * rootFidelity σ0 σ1 ^ 2 := by
        by_contra hlt
        push Not at hlt
        have hzero := hFvdG
        rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hlt)] at hzero
        have htn0 : ((p0 : ℂ) • σ0 - (p1 : ℂ) • σ1).traceNorm = 0 :=
          le_antisymm hzero (Matrix.traceNorm_nonneg _)
        have hF1 : rootFidelity σ0 σ1 ≤ 1 := by
          exact rootFidelity_le_one ⟨hσ0_psd, hσ0_tr⟩ ⟨hσ1_psd, hσ1_tr⟩
        have hFsq : rootFidelity σ0 σ1 ^ 2 ≤ 1 := by
          have := rootFidelity_nonneg σ0 σ1; nlinarith
        have hp4 : 4 * p0 * p1 ≤ 1 := by nlinarith [sq_nonneg (p0 - p1), hp_sum]
        have : 4 * p0 * p1 * rootFidelity σ0 σ1 ^ 2 ≤ 1 :=
          (mul_le_mul_of_nonneg_left hFsq (by positivity)).trans (by linarith)
        linarith
      calc ((p0 : ℂ) • σ0 - (p1 : ℂ) • σ1).traceNorm ^ 2
          ≤ Real.sqrt (1 - 4 * p0 * p1 * rootFidelity σ0 σ1 ^ 2) ^ 2 :=
            pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) hFvdG 2
        _ = 1 - 4 * p0 * p1 * rootFidelity σ0 σ1 ^ 2 := Real.sq_sqrt h1_ge
    have h1 : 4 * p0 * p1 * rootFidelity σ0 σ1 ^ 2 ≤ 4 * (ε * (1 - ε)) := by
      have hsq : (1 - 2 * ε) ^ 2 ≤ ((p0 : ℂ) • σ0 - (p1 : ℂ) • σ1).traceNorm ^ 2 :=
        pow_le_pow_left₀ (by linarith) hdiff_ge 2
      nlinarith
    have h2 : (2 * Real.sqrt (p0 * p1) * rootFidelity σ0 σ1) ^ 2 ≤
        (2 * Real.sqrt (ε * (1 - ε))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hp0_nn hp1_nn),
        Real.sq_sqrt (mul_nonneg hε0 (by linarith))]
      linarith
    have hnnL : 0 ≤ 2 * Real.sqrt (p0 * p1) * rootFidelity σ0 σ1 := by
      have := rootFidelity_nonneg σ0 σ1; positivity
    have hnnR : 0 ≤ 2 * Real.sqrt (ε * (1 - ε)) := by positivity
    nlinarith [sq_nonneg
      (2 * Real.sqrt (p0 * p1) * rootFidelity σ0 σ1 - 2 * Real.sqrt (ε * (1 - ε)))]

end TraceNormBounds

end Papers.arxiv_2610_06835
