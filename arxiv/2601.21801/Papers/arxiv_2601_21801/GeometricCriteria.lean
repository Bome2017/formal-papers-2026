module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, Satoya Imai, Luca Pezzè, "A
   geometric criterion for optimal measurements in multiparameter quantum metrology",
   arXiv:2601.21801, https://arxiv.org/abs/2601.21801. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21801.Hollowization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Saturability Criteria and Spectral Lemmas

Formalization of Observations 2, S2, S3, Theorems 2, S4, and Lemma S4 of
*A geometric criterion for optimal measurements in multiparameter quantum metrology*
(`arXiv:2601.21801`):

* **Observation 2** (`not_saturable_of_finrank_hollowOrtho_lt`, `obs:dim-bound`):
  if `dim_ℝ 𝒱_⊥ < d` (equivalently `n < d - 1` when PCC holds), the QCRB cannot be saturated.
* **Traceless orthogonal basis** (`TracelessOrthoBasis`, Eq. (11), `eq:su-alg-norm`):
  construction of `{T_1, ..., T_n}` in `𝒱_⊥` with `Tr(T_k) = 0` and `Tr(T_k T_l) = d δ_{kl}`.
* **Theorem 2** (`outcome_wise_saturability_criterion`, `thm:outcome-wise sat`, Eq. (12)):
  under PCC (`d ≥ 2`), a rank-one projector `Π = |π⟩⟨π|` saturates the outcome-wise QCRB iff
  `Π = (1/d)(I - v · T)` where `v · T` has eigenvalue `1` with multiplicity `d - 1`.
* **Theorem S4** (`global_saturability_criterion`, `thm:global-sat`, Eq. (S26)) and its
  projective specialization (`projective_saturability_criterion`): global QCRB saturability iff
  `∃ {v^(ω), α^(ω) ∈ [0, 1]}` with `∑ α^(ω) = d` and `∑ α^(ω) v^(ω) = 0`.
* **Lemma S4** (`rank_one_generalized_structure`, `lem:rank-one-generalied-structure`):
  spectral characterization of the `(μ + 1)`-th orthogonal rank-one projector.
* **Observation S2** (`kernel_eq_span_iff_degenerate_in_span`, `obs:constraint-counting1`):
  under `⟨π_q | T | π_q⟩ = 0`, `ker T = span{π_q}` iff `span{π_q}` is a `λ`-eigenspace of `T`.
* **Observation S3** (`mem_span_iff_orthogonal_complement_constraints`, `obs:constraint-counting2`):
  membership in `span_ℂ{π_1, ..., π_μ}` is equivalent to `2(d - μ)` real linear constraints.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_21801

open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate InnerProductSpace

/-! ### Eigenvalue multiplicity and master spectral projector lemma -/

/-- Geometric multiplicity `dim_ℂ ker(H - μ I)` of a real eigenvalue `μ` of a `d × d` complex
matrix `H`. For Hermitian `H`, this coincides with the number of eigenvalues equal to `μ`. -/
def eigenspaceDim {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (μ : ℝ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (H - (μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin)

/-- Matrix equality via action on an orthonormal basis. -/
private theorem matrix_eq_of_mulVec_on_basis {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (h : ∀ i : Fin d, A *ᵥ (b i).ofLp = B *ᵥ (b i).ofLp) : A = B := by
  apply sub_eq_zero.mp
  apply matrix_eq_zero_of_braKet_eq_zero
  intro u v
  rw [braKet_eq_inner_mulVec, Matrix.sub_mulVec]
  have hv : v = ∑ i : Fin d, ⟪b i, v⟫_ℂ • b i := (b.sum_repr' v).symm
  have hzero : A *ᵥ v.ofLp - B *ᵥ v.ofLp = 0 := by
    conv_lhs => rw [hv]
    have hof : (∑ i : Fin d, ⟪b i, v⟫_ℂ • b i).ofLp =
        ∑ i : Fin d, ⟪b i, v⟫_ℂ • (b i).ofLp := by
      ext k; simp
    rw [hof, Matrix.mulVec_sum, Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h i, sub_self]
  rw [hzero]
  change ⟪u, (0 : EuclideanSpace ℂ (Fin d))⟫_ℂ = 0
  simp

/-- Spectral decomposition `H = ∑ i, (λ_i : ℂ) • |b_i⟩⟨b_i|` for any Hermitian matrix `H`. -/
theorem hermitian_eq_sum_eigenvalues_pureState {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    H = ∑ i : Fin d, (hH.eigenvalues i : ℂ) • Cslib.Quantum.pureState (hH.eigenvectorBasis i) := by
  apply matrix_eq_of_mulVec_on_basis hH.eigenvectorBasis
  intro j
  rw [Matrix.sum_mulVec]
  have hterm : ∀ i : Fin d,
      ((hH.eigenvalues i : ℂ) • Cslib.Quantum.pureState (hH.eigenvectorBasis i)) *ᵥ
        (hH.eigenvectorBasis j).ofLp =
        if i = j then (hH.eigenvalues j : ℂ) • (hH.eigenvectorBasis j).ofLp else 0 := by
    intro i
    rw [Matrix.smul_mulVec, ← ketBra_self, ketBra_mulVec]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 i]
      simp
    · rw [ite_eq_right hij, hH.eigenvectorBasis.orthonormal.2 hij, zero_smul, smul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heig := hH.mulVec_eigenvectorBasis j
  simpa [Complex.real_smul] using heig

/-- For Hermitian `H`, `eigenspaceDim H μ` equals the number of spectral eigenvalues equal to
`μ`. -/
theorem eigenspaceDim_eq_card_eigenvalues {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (μ : ℝ) :
    eigenspaceDim H μ = (Finset.univ.filter fun i : Fin d ↦ hH.eigenvalues i = μ).card := by
  let b := hH.eigenvectorBasis
  let K := LinearMap.ker (H - (μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ hH.eigenvalues i = μ
  -- Linear equivalence between K and (S → ℂ) via b.repr
  have hmem_iff : ∀ x : Fin d → ℂ,
      x ∈ K ↔ ∀ i : Fin d, hH.eigenvalues i ≠ μ → ⟪b i, WithLp.toLp 2 x⟫_ℂ = 0 := by
    intro x
    simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, one_mulVec, sub_eq_zero]
    have hcoeff : ∀ i : Fin d,
        ⟪b i, WithLp.toLp 2 (H *ᵥ x)⟫_ℂ = (hH.eigenvalues i : ℂ) * ⟪b i, WithLp.toLp 2 x⟫_ℂ := by
      intro i
      rw [← braKet_eq_inner_mulVec, ← star_braKet_of_isHermitian hH, braKet_eq_inner_mulVec]
      have heig : H *ᵥ (b i).ofLp = (hH.eigenvalues i : ℂ) • (b i).ofLp := by
        simpa [b, Complex.real_smul] using hH.mulVec_eigenvectorBasis i
      rw [heig]
      have hto : WithLp.toLp 2 ((hH.eigenvalues i : ℂ) • (b i).ofLp) =
          (hH.eigenvalues i : ℂ) • b i := rfl
      rw [hto, inner_smul_right, star_mul', Complex.star_def, Complex.conj_ofReal,
        inner_conj_symm (𝕜 := ℂ) (b i) (WithLp.toLp 2 x), mul_comm]
    constructor
    · intro hx i hne
      have h1 : ⟪b i, WithLp.toLp 2 (H *ᵥ x)⟫_ℂ =
          ⟪b i, (μ : ℂ) • WithLp.toLp 2 x⟫_ℂ := by
        congr 1; exact WithLp.ofLp_injective 2 hx
      rw [hcoeff i, inner_smul_right] at h1
      have hsub : ((hH.eigenvalues i - μ : ℝ) : ℂ) * ⟪b i, WithLp.toLp 2 x⟫_ℂ = 0 := by
        push_cast; linear_combination h1
      exact (mul_eq_zero.mp hsub).resolve_left
        (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro hzero
      have hvec : WithLp.toLp 2 (H *ᵥ x) = (μ : ℂ) • WithLp.toLp 2 x := by
        rw [← b.sum_repr' (WithLp.toLp 2 (H *ᵥ x)), ← b.sum_repr' ((μ : ℂ) • WithLp.toLp 2 x)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, hcoeff i]
        by_cases heq : hH.eigenvalues i = μ
        · rw [heq]
        · rw [hzero i heq, mul_zero, mul_zero]
      exact congrArg WithLp.ofLp hvec
  let e : K ≃ₗ[ℂ] ({i : Fin d // i ∈ S} → ℂ) :=
    { toFun := fun v i ↦ ⟪b i.1, WithLp.toLp 2 v.1⟫_ℂ
      map_add' := fun u v ↦ by
        ext i; exact inner_add_right _ (WithLp.toLp 2 u.1) (WithLp.toLp 2 v.1)
      map_smul' := fun c u ↦ by
        ext i; exact inner_smul_right _ (WithLp.toLp 2 u.1) c
      invFun := fun f ↦
        ⟨(∑ i : {i : Fin d // i ∈ S}, f i • b i.1).ofLp, (hmem_iff _).mpr fun j hj ↦ by
          have hjnot : j ∉ S := by simp [S, hj]
          rw [WithLp.toLp_ofLp, inner_sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : j ≠ i.1 := fun heq ↦ hjnot (heq ▸ i.2)
          rw [inner_smul_right, b.orthonormal.2 hne, mul_zero]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        have hv : WithLp.toLp 2 v.1 = ∑ i : {i : Fin d // i ∈ S},
            ⟪b i.1, WithLp.toLp 2 v.1⟫_ℂ • b i.1 := by
          conv_lhs => rw [← b.sum_repr' (WithLp.toLp 2 v.1)]
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · exact (Finset.sum_coe_sort S fun i ↦ ⟪b i, WithLp.toLp 2 v.1⟫_ℂ • b i).symm
          · intro j _ hjnot
            have hne : hH.eigenvalues j ≠ μ := by simpa [S] using hjnot
            rw [(hmem_iff v.1).mp v.2 j hne, zero_smul]
        exact congrArg WithLp.ofLp hv.symm
      right_inv := fun f ↦ by
        ext i
        dsimp only
        rw [WithLp.toLp_ofLp, inner_sum]
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i.1]
          simp
        · intro j _ hji
          rw [inner_smul_right, b.orthonormal.2 (fun heq ↦ hji (Subtype.ext heq.symm)), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi }
  rw [eigenspaceDim, e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Sum of rank-one projectors of an orthonormal basis of a submodule equals any other orthonormal
basis's projector sum onto the same submodule. -/
private theorem sum_pureState_eq_of_span_eq {d m₁ m₂ : ℕ}
    (u : Fin m₁ → EuclideanSpace ℂ (Fin d)) (hu : Orthonormal ℂ u)
    (v : Fin m₂ → EuclideanSpace ℂ (Fin d)) (hv : Orthonormal ℂ v)
    (hspan : Submodule.span ℂ (Set.range fun i ↦ (u i).ofLp) =
             Submodule.span ℂ (Set.range fun j ↦ (v j).ofLp)) :
    ∑ i : Fin m₁, Cslib.Quantum.pureState (u i) = ∑ j : Fin m₂, Cslib.Quantum.pureState (v j) := by
  have hproj_on : ∀ {m : ℕ} (w : Fin m → EuclideanSpace ℂ (Fin d)), Orthonormal ℂ w →
      (∀ x ∈ Submodule.span ℂ (Set.range fun i ↦ (w i).ofLp),
        (∑ i : Fin m, Cslib.Quantum.pureState (w i)) *ᵥ x = x) ∧
      (∑ i : Fin m, Cslib.Quantum.pureState (w i)).IsHermitian := by
    intro m w hw
    refine ⟨fun x hx ↦ Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [Matrix.mulVec_add, ha, hb])
      (fun c a _ ha ↦ by rw [Matrix.mulVec_smul, ha]) hx, ?_⟩
    · change (∑ i : Fin m, Cslib.Quantum.pureState (w i))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Cslib.Quantum.posSemidef_pureState _).isHermitian.eq
    · rintro _ ⟨j, rfl⟩
      rw [Matrix.sum_mulVec]
      have ht : ∀ k : Fin m,
          Cslib.Quantum.pureState (w k) *ᵥ (w j).ofLp = if k = j then (w j).ofLp else 0 :=
            fun k ↦ by
        rw [← ketBra_self, ketBra_mulVec]
        by_cases h : k = j
        · subst h; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, hw.1 k]; simp
        · rw [ite_eq_right h, hw.2 h, zero_smul]
      simp_rw [ht]; simp
  obtain ⟨hP1_on, hP1_herm⟩ := hproj_on u hu
  obtain ⟨hP2_on, hP2_herm⟩ := hproj_on v hv
  let P₁ : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin m₁, Cslib.Quantum.pureState (u i)
  let P₂ : Matrix (Fin d) (Fin d) ℂ := ∑ j : Fin m₂, Cslib.Quantum.pureState (v j)
  have hP1P2 : P₁ * P₂ = P₂ := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← ketBra_self, mul_ketBra, hP1_on _ (hspan ▸ Submodule.subset_span ⟨j, rfl⟩)]
  have hP2P1 : P₂ * P₁ = P₁ := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← ketBra_self, mul_ketBra, hP2_on _ (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)]
  calc P₁ = (P₂ * P₁)ᴴ := by rw [hP2P1, hP1_herm.eq]
    _ = P₁ᴴ * P₂ᴴ := Matrix.conjTranspose_mul P₂ P₁
    _ = P₁ * P₂ := by rw [hP1_herm.eq, hP2_herm.eq]
    _ = P₂ := hP1P2

/-- **Master spectral projector characterization** (unifying Theorem 2 at `μ = 0` and Lemma S4 for
`μ ≤ d - 2`): for a traceless Hermitian matrix `H` and orthonormal `{π_q}` (`q : Fin μ`,
`μ + 2 ≤ d`), let `I_rem = 1 - ∑ q, |π_q⟩⟨π_q|`. Then:
`(∃ u, ‖u‖ = 1 ∧ (∀ q, ⟨π_q | u⟩ = 0) ∧ H = I_rem - (d - μ) |u⟩⟨u|)`
iff `ker H = span_ℂ {π_q}` and `eigenspaceDim H 1 = d - μ - 1`. -/
theorem hermitian_traceless_spectral_projector_iff {d μ : ℕ} (hμ : μ + 2 ≤ d)
    (π : Fin μ → EuclideanSpace ℂ (Fin d)) (hπ : Orthonormal ℂ π)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0) :
    let I_rem : Matrix (Fin d) (Fin d) ℂ := 1 - ∑ q : Fin μ, Cslib.Quantum.pureState (π q)
    (∃ u : EuclideanSpace ℂ (Fin d),
      ‖u‖ = 1 ∧ (∀ q : Fin μ, ⟪π q, u⟫_ℂ = 0) ∧
      H = I_rem - ((d - μ : ℕ) : ℂ) • Cslib.Quantum.pureState u) ↔
    (LinearMap.ker H.mulVecLin = Submodule.span ℂ (Set.range fun q : Fin μ ↦ (π q).ofLp) ∧
      eigenspaceDim H 1 = d - μ - 1) := by
  intro I_rem
  let S_π : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ (Set.range fun q : Fin μ ↦ (π q).ofLp)
  have hli_π : LinearIndependent ℂ (fun q : Fin μ ↦ (π q).ofLp) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have hvec : ∑ p : Fin μ, c p • π p = 0 := WithLp.ofLp_injective 2 (by simpa using hc)
    exact Fintype.linearIndependent_iff.mp hπ.linearIndependent c hvec q
  have hfinrank_Sπ : Module.finrank ℂ S_π = μ := by
    rw [finrank_span_eq_card hli_π, Fintype.card_fin]
  constructor
  · rintro ⟨u, hu_norm, hu_orth, hH_eq⟩
    have hPπ_mul : ∀ x : EuclideanSpace ℂ (Fin d),
        (∑ q : Fin μ, Cslib.Quantum.pureState (π q)) *ᵥ x.ofLp =
          ∑ q : Fin μ, ⟪π q, x⟫_ℂ • (π q).ofLp := fun x ↦ by
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun q _ ↦ by rw [← ketBra_self, ketBra_mulVec]
    have hH_mul : ∀ x : EuclideanSpace ℂ (Fin d),
        H *ᵥ x.ofLp =
          x.ofLp - (∑ q : Fin μ, ⟪π q, x⟫_ℂ • (π q).ofLp) -
            ((d - μ : ℕ) : ℂ) • (⟪u, x⟫_ℂ • u.ofLp) := fun x ↦ by
      rw [hH_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, one_mulVec, hPπ_mul x,
        Matrix.smul_mulVec, ← ketBra_self, ketBra_mulVec]
    have hu_orth' : ∀ q : Fin μ, ⟪u, π q⟫_ℂ = 0 := fun q ↦ by
      rw [← inner_conj_symm (𝕜 := ℂ) u (π q), hu_orth q, map_zero]
    have hker : LinearMap.ker H.mulVecLin = S_π := by
      ext x
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · intro hx
        let vx : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
        have hx' : H *ᵥ vx.ofLp = 0 := hx
        rw [hH_mul vx] at hx'
        have hu_inner : ⟪u, vx⟫_ℂ = 0 := by
          have h0 : ⟪u, WithLp.toLp 2 (vx.ofLp - (∑ q : Fin μ, ⟪π q, vx⟫_ℂ • (π q).ofLp) -
              ((d - μ : ℕ) : ℂ) • (⟪u, vx⟫_ℂ • u.ofLp))⟫_ℂ = 0 := by
            rw [hx']; change ⟪u, (0 : EuclideanSpace ℂ (Fin d))⟫_ℂ = 0; simp
          have hvec : WithLp.toLp 2 (vx.ofLp - (∑ q : Fin μ, ⟪π q, vx⟫_ℂ • (π q).ofLp) -
              ((d - μ : ℕ) : ℂ) • (⟪u, vx⟫_ℂ • u.ofLp)) =
              vx - (∑ q : Fin μ, ⟪π q, vx⟫_ℂ • π q) -
                (((d - μ : ℕ) : ℂ) * ⟪u, vx⟫_ℂ) • u := by
            ext k; simp [mul_assoc]
          rw [hvec, inner_sub_right, inner_sub_right, inner_sum, inner_smul_right,
            inner_self_eq_norm_sq_to_K, hu_norm] at h0
          have hsum0 : ∑ q : Fin μ, ⟪u, ⟪π q, vx⟫_ℂ • π q⟫_ℂ = 0 :=
            Finset.sum_eq_zero fun q _ ↦ by rw [inner_smul_right, hu_orth' q, mul_zero]
          rw [hsum0, sub_zero] at h0
          have hfac : ((1 - (d - μ : ℕ) : ℤ) : ℂ) * ⟪u, vx⟫_ℂ = 0 := by
            push_cast; simp at h0; linear_combination h0
          have hne : ((1 - (d - μ : ℕ) : ℤ) : ℂ) ≠ 0 := by
            exact_mod_cast (by omega : (1 : ℤ) - (d - μ : ℕ) ≠ 0)
          exact (mul_eq_zero.mp hfac).resolve_left hne
        rw [hu_inner, zero_smul, smul_zero, sub_zero, sub_eq_zero] at hx'
        change x ∈ S_π
        rw [show x = ∑ q : Fin μ, ⟪π q, vx⟫_ℂ • (π q).ofLp from hx']
        exact Submodule.sum_mem _ fun q _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
      · intro hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨q, rfl⟩
          rw [hH_mul (π q), hu_orth' q, zero_smul, smul_zero, sub_zero]
          have hsum : ∑ p : Fin μ, ⟪π p, π q⟫_ℂ • (π p).ofLp = (π q).ofLp := by
            rw [Finset.sum_eq_single q]
            · rw [inner_self_eq_norm_sq_to_K, hπ.1 q]; simp
            · intro p _ hpq; rw [hπ.2 hpq, zero_smul]
            · intro hq; exact absurd (Finset.mem_univ q) hq
          rw [hsum, sub_self]
        · simp
        · intro a b _ _ ha hb; rw [Matrix.mulVec_add, ha, hb, add_zero]
        · intro c a _ ha; rw [Matrix.mulVec_smul, ha, smul_zero]
    -- Show eigenspaceDim H 1 = d - μ - 1 by characterizing ker(H - 1) = (S_π ⊔ ℂ ∙ u)^⊥
    have heig1 : eigenspaceDim H 1 = d - μ - 1 := by
      let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
        Submodule.span ℂ (Set.range π ∪ {u})
      have hker1 : ∀ x : Fin d → ℂ,
          (H - ((1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ x = 0 ↔
            WithLp.toLp 2 x ∈ Wᗮ := by
        intro x
        let vx : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
        have hsub : (H - ((1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ x =
            -(∑ q : Fin μ, ⟪π q, vx⟫_ℂ • (π q).ofLp) -
              ((d - μ : ℕ) : ℂ) • (⟪u, vx⟫_ℂ • u.ofLp) := by
          rw [Matrix.sub_mulVec, Complex.ofReal_one, one_smul, one_mulVec]
          change H *ᵥ vx.ofLp - vx.ofLp = _
          rw [hH_mul vx]
          abel
        rw [hsub]
        have hW_iff : vx ∈ Wᗮ ↔ (∀ q : Fin μ, ⟪π q, vx⟫_ℂ = 0) ∧ ⟪u, vx⟫_ℂ = 0 := by
          rw [Submodule.mem_orthogonal]
          constructor
          · intro h
            exact ⟨fun q ↦ h (π q) (Submodule.subset_span (Or.inl ⟨q, rfl⟩)),
              h u (Submodule.subset_span (Or.inr rfl))⟩
          · rintro ⟨h1, h2⟩ y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ (⟨q, rfl⟩ | rfl)
              · exact h1 q
              · exact h2
            · simp
            · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
            · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
        rw [hW_iff]
        constructor
        · intro h0
          have hvec0 : -(∑ q : Fin μ, ⟪π q, vx⟫_ℂ • π q) -
              (((d - μ : ℕ) : ℂ) * ⟪u, vx⟫_ℂ) • u = 0 := by
            apply WithLp.ofLp_injective 2
            simpa [smul_smul] using h0
          constructor
          · intro q
            have hq := congrArg (fun y ↦ ⟪π q, y⟫_ℂ) hvec0
            rw [inner_zero_right, inner_sub_right, inner_neg_right, inner_sum, inner_smul_right,
              hu_orth q, mul_zero, sub_zero, neg_eq_zero] at hq
            rw [Finset.sum_eq_single q] at hq
            · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hπ.1 q] at hq
              simpa using hq
            · intro p _ hpq; rw [inner_smul_right, hπ.2 (Ne.symm hpq), mul_zero]
            · intro hqm; exact absurd (Finset.mem_univ q) hqm
          · have hu1 : ⟪u, u⟫_ℂ = 1 := by
              rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
            have hu0 := congrArg (fun y ↦ ⟪u, y⟫_ℂ) hvec0
            rw [inner_zero_right, inner_sub_right, inner_neg_right, inner_sum, inner_smul_right,
              hu1, mul_one] at hu0
            have hsum0 : ∑ q : Fin μ, ⟪u, ⟪π q, vx⟫_ℂ • π q⟫_ℂ = 0 :=
              Finset.sum_eq_zero fun q _ ↦ by rw [inner_smul_right, hu_orth' q, mul_zero]
            rw [hsum0, neg_zero, zero_sub, neg_eq_zero] at hu0
            exact (mul_eq_zero.mp hu0).resolve_left (by exact_mod_cast (by omega : d - μ ≠ 0))
        · rintro ⟨h1, h2⟩
          simp [h1, h2]
      let eW : LinearMap.ker (H - ((1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin ≃ₗ[ℂ]
          Wᗮ :=
        { toFun := fun x ↦ ⟨WithLp.toLp 2 x.1,
            (hker1 x.1).mp (by simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using x.2)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun y ↦ ⟨y.1.ofLp, by
            simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            exact (hker1 y.1.ofLp).mpr y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hfinW : Module.finrank ℂ W = μ + 1 := by
        let g : Option (Fin μ) → EuclideanSpace ℂ (Fin d) := fun o ↦ match o with
          | none => u
          | some q => π q
        have hW_eq : W = Submodule.span ℂ (Set.range g) := by
          dsimp only [W]
          congr 1; ext y
          simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
          constructor
          · rintro (⟨q, rfl⟩ | rfl)
            · exact ⟨some q, rfl⟩
            · exact ⟨none, rfl⟩
          · rintro ⟨o, rfl⟩
            cases o with
            | none => exact Or.inr rfl
            | some q => exact Or.inl ⟨q, rfl⟩
        have hg_orth : Orthonormal ℂ g := by
          refine ⟨fun o ↦ ?_, fun o₁ o₂ hne ↦ ?_⟩
          · cases o with
            | none => exact hu_norm
            | some q => exact hπ.1 q
          · cases o₁ with
            | none =>
              cases o₂ with
              | none => exact absurd rfl hne
              | some q => exact hu_orth' q
            | some q₁ =>
              cases o₂ with
              | none => exact hu_orth q₁
              | some q₂ => exact hπ.2 (fun h ↦ hne (congrArg some h))
        rw [hW_eq, finrank_span_eq_card hg_orth.linearIndependent, Fintype.card_option,
          Fintype.card_fin]
      have hadd := Submodule.finrank_add_finrank_orthogonal W
      rw [finrank_euclideanSpace_fin, hfinW] at hadd
      rw [eigenspaceDim, eW.finrank_eq]
      omega
    exact ⟨hker, heig1⟩
  · -- Backward direction via spectral decomposition
    rintro ⟨hker, heig1⟩
    let b := hH.eigenvectorBasis
    let ev := hH.eigenvalues
    let S₀ : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ ev i = 0
    let S₁ : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ ev i = 1
    have hS0_card : S₀.card = μ := by
      have h0 := eigenspaceDim_eq_card_eigenvalues hH 0
      rw [eigenspaceDim] at h0
      have hker0 : LinearMap.ker (H - ((0 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin =
          LinearMap.ker H.mulVecLin := by simp
      rw [hker0, hker, hfinrank_Sπ] at h0
      exact h0.symm
    have hS1_card : S₁.card = d - μ - 1 := by
      rw [← eigenspaceDim_eq_card_eigenvalues hH 1, heig1]
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_filter]
      intro i _ h0 h1; linarith
    have hunion_card : (S₀ ∪ S₁).card = d - 1 := by
      rw [Finset.card_union_of_disjoint hdisj, hS0_card, hS1_card]; omega
    have hcomp_card : (Finset.univ \ (S₀ ∪ S₁)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        hunion_card]
      omega
    rcases Finset.card_eq_one.mp hcomp_card with ⟨i₀, hi₀⟩
    have hi₀_mem : i₀ ∈ Finset.univ \ (S₀ ∪ S₁) := by rw [hi₀]; exact Finset.mem_singleton_self i₀
    have hi₀_not0 : ev i₀ ≠ 0 := by
      intro h0
      have : i₀ ∈ S₀ ∪ S₁ := Finset.mem_union_left S₁ (by simp [S₀, h0])
      exact (Finset.mem_sdiff.mp hi₀_mem).2 this
    have hi₀_not1 : ev i₀ ≠ 1 := by
      intro h1
      have : i₀ ∈ S₀ ∪ S₁ := Finset.mem_union_right S₀ (by simp [S₁, h1])
      exact (Finset.mem_sdiff.mp hi₀_mem).2 this
    -- Determine ev i₀ from Tr(H) = 0
    have htr_sum : ∑ i : Fin d, ev i = 0 := by
      have h1 := hH.trace_eq_sum_eigenvalues
      rw [hTr] at h1
      have h2 : ((∑ i : Fin d, ev i : ℝ) : ℂ) = 0 := by push_cast; exact h1.symm
      exact Complex.ofReal_eq_zero.mp h2
    have hev_i₀ : ev i₀ = 1 - ((d - μ : ℕ) : ℝ) := by
      have hsplit : ∑ i : Fin d, ev i =
          (∑ i ∈ S₀, ev i) + (∑ i ∈ S₁, ev i) + ev i₀ := by
        have hdisj_i₀ : Disjoint (S₀ ∪ S₁) {i₀} := by
          rw [Finset.disjoint_singleton_right]
          exact (Finset.mem_sdiff.mp hi₀_mem).2
        have huniv : Finset.univ = (S₀ ∪ S₁) ∪ {i₀} := by
          rw [← hi₀, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        conv_lhs => rw [huniv]
        rw [Finset.sum_union hdisj_i₀, Finset.sum_union hdisj, Finset.sum_singleton]
      have hs0 : ∑ i ∈ S₀, ev i = 0 := Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hs1 : ∑ i ∈ S₁, ev i = ((d - μ - 1 : ℕ) : ℝ) := by
        have : ∑ i ∈ S₁, ev i = ∑ _i ∈ S₁, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, hS1_card]
      rw [hsplit, hs0, hs1, zero_add] at htr_sum
      have hcast : ((d - μ : ℕ) : ℝ) = ((d - μ - 1 : ℕ) : ℝ) + 1 := by
        have : d - μ = (d - μ - 1) + 1 := by omega
        exact_mod_cast this
      linarith
    -- Match the kernel projector ∑_{i ∈ S₀} |b_i⟩⟨b_i| = ∑_q |π_q⟩⟨π_q|
    let eS₀ : Fin μ ≃ {i : Fin d // i ∈ S₀} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS0_card])).symm
    let b₀ : Fin μ → EuclideanSpace ℂ (Fin d) := fun k ↦ b (eS₀ k).1
    have hb₀_orth : Orthonormal ℂ b₀ := by
      refine ⟨fun k ↦ b.orthonormal.1 _, fun k₁ k₂ hne ↦ b.orthonormal.2 ?_⟩
      intro heq
      exact hne (eS₀.injective (Subtype.ext heq))
    have hb₀_span : Submodule.span ℂ (Set.range fun k : Fin μ ↦ (b₀ k).ofLp) = S_π := by
      have hle : Submodule.span ℂ (Set.range fun k : Fin μ ↦ (b₀ k).ofLp) ≤ S_π := by
        dsimp only [S_π]
        rw [Submodule.span_le, ← hker]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have heig : H *ᵥ (b (eS₀ k).1).ofLp = (ev (eS₀ k).1 : ℂ) • (b (eS₀ k).1).ofLp := by
          simpa [b, ev, Complex.real_smul] using hH.mulVec_eigenvectorBasis (eS₀ k).1
        have h0 : ev (eS₀ k).1 = 0 := (Finset.mem_filter.mp (eS₀ k).2).2
        rw [heig, h0, Complex.ofReal_zero, zero_smul]
      apply Submodule.eq_of_le_of_finrank_eq hle
      have hli0 : LinearIndependent ℂ (fun k : Fin μ ↦ (b₀ k).ofLp) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc k
        have hv : ∑ p : Fin μ, c p • b₀ p = 0 := WithLp.ofLp_injective 2 (by simpa using hc)
        exact Fintype.linearIndependent_iff.mp hb₀_orth.linearIndependent c hv k
      rw [finrank_span_eq_card hli0, Fintype.card_fin, hfinrank_Sπ]
    have hproj_eq : ∑ i ∈ S₀, Cslib.Quantum.pureState (b i) =
        ∑ q : Fin μ, Cslib.Quantum.pureState (π q) := by
      have h1 : ∑ i ∈ S₀, Cslib.Quantum.pureState (b i) =
          ∑ k : Fin μ, Cslib.Quantum.pureState (b₀ k) := by
        rw [← Finset.sum_coe_sort S₀ fun i ↦ Cslib.Quantum.pureState (b i)]
        exact (Equiv.sum_comp eS₀ (fun i : {i : Fin d // i ∈ S₀} ↦
          Cslib.Quantum.pureState (b i.1))).symm
      rw [h1]
      exact sum_pureState_eq_of_span_eq b₀ hb₀_orth π hπ hb₀_span
    -- Now take u = b i₀
    refine ⟨b i₀, b.orthonormal.1 i₀, ?_, ?_⟩
    · intro q
      have hmem : (π q).ofLp ∈ Submodule.span ℂ (Set.range fun k : Fin μ ↦ (b₀ k).ofLp) := by
        rw [hb₀_span]; exact Submodule.subset_span ⟨q, rfl⟩
      have hmem' : π q ∈ Submodule.span ℂ (Set.range b₀) := by
        refine Submodule.span_induction (p := fun x _ ↦ WithLp.toLp 2 x ∈
            Submodule.span ℂ (Set.range b₀)) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; exact Submodule.smul_mem _ c hx
      refine Submodule.span_induction (p := fun x _ ↦ ⟪x, b i₀⟫_ℂ = 0) ?_ ?_ ?_ ?_ hmem'
      · rintro _ ⟨k, rfl⟩
        exact b.orthonormal.2 (fun heq ↦ hi₀_not0 (heq ▸ (Finset.mem_filter.mp (eS₀ k).2).2))
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    · -- Compute H from spectral decomposition
      have hsum_all : ∑ i : Fin d, Cslib.Quantum.pureState (b i) = 1 := by
        simpa using (MetrologyModel.RankOnePOVM.ofOrthonormalBasis b).sum_pureState
      have hdisj_i₀ : Disjoint (S₀ ∪ S₁) {i₀} := by
        rw [Finset.disjoint_singleton_right]
        exact (Finset.mem_sdiff.mp hi₀_mem).2
      have huniv : (Finset.univ : Finset (Fin d)) = (S₀ ∪ S₁) ∪ {i₀} := by
        rw [← hi₀, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hsum1 : ∑ i ∈ S₁, Cslib.Quantum.pureState (b i) =
          1 - ∑ i ∈ S₀, Cslib.Quantum.pureState (b i) - Cslib.Quantum.pureState (b i₀) := by
        have hsp : (∑ i ∈ S₀, Cslib.Quantum.pureState (b i)) +
            (∑ i ∈ S₁, Cslib.Quantum.pureState (b i)) + Cslib.Quantum.pureState (b i₀) = 1 := by
          rw [← hsum_all]
          conv_rhs => rw [huniv]
          rw [Finset.sum_union hdisj_i₀, Finset.sum_union hdisj, Finset.sum_singleton]
        calc ∑ i ∈ S₁, Cslib.Quantum.pureState (b i)
            = ((∑ i ∈ S₀, Cslib.Quantum.pureState (b i)) +
                (∑ i ∈ S₁, Cslib.Quantum.pureState (b i)) + Cslib.Quantum.pureState (b i₀)) -
                ∑ i ∈ S₀, Cslib.Quantum.pureState (b i) - Cslib.Quantum.pureState (b i₀) := by abel
          _ = 1 - ∑ i ∈ S₀, Cslib.Quantum.pureState (b i) - Cslib.Quantum.pureState (b i₀) := by
                rw [hsp]
      calc H = ∑ i : Fin d, (ev i : ℂ) • Cslib.Quantum.pureState (b i) :=
              hermitian_eq_sum_eigenvalues_pureState hH
        _ = (∑ i ∈ S₀, (ev i : ℂ) • Cslib.Quantum.pureState (b i)) +
            (∑ i ∈ S₁, (ev i : ℂ) • Cslib.Quantum.pureState (b i)) +
            (ev i₀ : ℂ) • Cslib.Quantum.pureState (b i₀) := by
              conv_lhs => rw [huniv]
              rw [Finset.sum_union hdisj_i₀, Finset.sum_union hdisj, Finset.sum_singleton]
        _ = 0 + (∑ i ∈ S₁, Cslib.Quantum.pureState (b i)) +
            ((1 - ((d - μ : ℕ) : ℝ) : ℝ) : ℂ) • Cslib.Quantum.pureState (b i₀) := by
              congr 1
              · congr 1
                · exact Finset.sum_eq_zero fun i hi ↦ by
                    rw [(Finset.mem_filter.mp hi).2, Complex.ofReal_zero, zero_smul]
                · exact Finset.sum_congr rfl fun i hi ↦ by
                    rw [(Finset.mem_filter.mp hi).2, Complex.ofReal_one, one_smul]
              · rw [hev_i₀]
        _ = I_rem - ((d - μ : ℕ) : ℂ) • Cslib.Quantum.pureState (b i₀) := by
              rw [zero_add, hsum1, hproj_eq]
              push_cast
              rw [sub_smul, one_smul]
              dsimp only [I_rem]
              abel

namespace MetrologyModel

variable {d r s : ℕ}

/-! ### Observation 2: Dimension Lower Bound -/

/-- Subadditivity of matrix rank over finite sums. -/
private theorem rank_sum_le {n : ℕ} {ι : Type*} (t : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℂ) :
    (∑ i ∈ t, f i).rank ≤ ∑ i ∈ t, (f i).rank := by
  classical
  have hadd : ∀ A B : Matrix (Fin n) (Fin n) ℂ, (A + B).rank ≤ A.rank + B.rank := by
    intro A B
    have hle : LinearMap.range (A + B).mulVecLin ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self A.mulVecLin x)
        (LinearMap.mem_range_self B.mulVecLin x)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
    have hmono := Submodule.finrank_mono hle
    change Module.finrank ℂ (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank ℂ (LinearMap.range A.mulVecLin) +
      Module.finrank ℂ (LinearMap.range B.mulVecLin)
    omega
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hadd (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- **Observation 2 (Dimension lower bound)** (`arXiv:2601.21801`, Observation 2,
`obs:dim-bound`, and End Matter Section "Proof of Observation 2"):
If `dim_ℝ 𝒱_⊥ < d`, the QCRB cannot be saturated by any rank-one POVM. -/
theorem not_saturable_of_finrank_hollowOrtho_lt (M : MetrologyModel d r s)
    (hdim : Module.finrank ℝ M.hollowOrtho < d) : ¬ M.IsQCRBSaturable := by
  rw [M.isQCRBSaturable_iff]
  rintro ⟨k, P, hP⟩
  let S : Submodule ℝ (HermMat d) :=
    Submodule.span ℝ (Set.range fun ω : Fin k ↦ pureStateHerm (P.vec ω))
  have hS_le : S ≤ M.hollowOrtho := by
    rw [Submodule.span_le]
    rintro _ ⟨ω, rfl⟩
    exact (M.isOutcomeOptimal_iff_mem_hollowOrtho (P.vec ω)).mp
      ((M.isOptimalRankOnePOVM_iff P).mp hP ω)
  have hS_dim : Module.finrank ℝ S < d := (Submodule.finrank_mono hS_le).trans_lt hdim
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent ℝ (Set.range fun ω : Fin k ↦ pureStateHerm (P.vec ω))
  have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
  have : Fintype t := ht_fin.fintype
  let m : ℕ := Fintype.card t
  let e : Fin m ≃ t := (Fintype.equivFin t).symm
  have hm_le : m ≤ Module.finrank ℝ S := by
    have hli_S : LinearIndependent ℝ
        (fun i : Fin m ↦ (⟨(e i).1, Submodule.subset_span (ht_sub (e i).2)⟩ : S)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : ∑ j : Fin m, c j • (e j).1 = 0 := by simpa using congrArg Subtype.val hc
      exact Fintype.linearIndependent_iff.mp (ht_li.comp e e.injective) c hc' i
    simpa [m] using hli_S.fintype_card_le_finrank
  have hω_ex : ∀ i : Fin m, ∃ ω : Fin k, pureStateHerm (P.vec ω) = (e i).1 :=
    fun i ↦ ht_sub (e i).2
  choose ω hω using hω_ex
  have hrange : Set.range (fun i : Fin m ↦ pureStateHerm (P.vec (ω i))) = t := by
    ext x
    simp only [Set.mem_range, hω]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have h1_mem : oneHerm d ∈ Submodule.span ℝ (Set.range fun i : Fin m ↦ pureStateHerm (P.vec (ω i)))
    := by
    rw [hrange, ht_span]
    have hsum : oneHerm d = ∑ j : Fin k, pureStateHerm (P.vec j) := by
      apply Subtype.ext; simp [P.sum_pureState]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩
  rw [← Fintype.range_linearCombination] at h1_mem
  rcases h1_mem with ⟨c, h1_eq⟩
  rw [Fintype.linearCombination_apply] at h1_eq
  have hmat : (1 : Matrix (Fin d) (Fin d) ℂ) =
      ∑ i : Fin m, (c i : ℂ) • Cslib.Quantum.pureState (P.vec (ω i)) := by
    have h := congrArg Subtype.val h1_eq
    ext p q
    have hpq := congrFun (congrFun h p) q
    simpa [Complex.real_smul, Matrix.sum_apply] using hpq.symm
  have hrank_le : (1 : Matrix (Fin d) (Fin d) ℂ).rank ≤ m := by
    rw [hmat]
    calc (∑ i : Fin m, (c i : ℂ) • Cslib.Quantum.pureState (P.vec (ω i))).rank
        ≤ ∑ i : Fin m, ((c i : ℂ) • Cslib.Quantum.pureState (P.vec (ω i))).rank :=
            rank_sum_le Finset.univ _
      _ ≤ ∑ _i : Fin m, 1 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have heq : (c i : ℂ) • Cslib.Quantum.pureState (P.vec (ω i)) =
                vecMulVec ((c i : ℂ) • (P.vec (ω i)).ofLp) (star (P.vec (ω i)).ofLp) := by
              ext p q; simp [Cslib.Quantum.pureState_apply, vecMulVec_apply, mul_assoc]
            rw [heq]
            exact Matrix.rank_vecMulVec_le _ _
      _ = m := by simp
  have hrank1 : (1 : Matrix (Fin d) (Fin d) ℂ).rank = d := by
    rw [Matrix.rank_one, Fintype.card_fin]
  omega

/-- **Observation 2 (`n < d - 1` form)** (`arXiv:2601.21801`, Observation 2, `obs:dim-bound`):
If `n = dim_ℝ 𝒱_⊥ - 1 < d - 1` (with `1 ≤ d`), the QCRB cannot be saturated. -/
theorem not_saturable_of_hollowDimN_lt (M : MetrologyModel d r s) (hd : 1 ≤ d)
    (hn : M.hollowDimN < d - 1) : ¬ M.IsQCRBSaturable := by
  apply M.not_saturable_of_finrank_hollowOrtho_lt
  rw [M.hollowDimN_eq] at hn
  omega

/-! ### Traceless orthogonal basis of `𝒱_⊥` (Eq. (11), `eq:su-alg-norm`) -/

/-- An orthogonal traceless basis `{T_1, ..., T_n}` of `𝒱_⊥ ∩ {I}^⊥` normalized by
`Tr(T_k T_l) = d δ_{kl}` (`arXiv:2601.21801`, Eq. (11), `eq:su-alg-norm`). -/
structure TracelessOrthoBasis (M : MetrologyModel d r s) where
  /-- Number `n = dim_ℝ 𝒱_⊥ - 1` of traceless basis operators. -/
  n : ℕ
  /-- The traceless Hermitian basis operators `T_k ∈ 𝒱_⊥`. -/
  T : Fin n → HermMat d
  /-- Every `T_k` lies in `𝒱_⊥`. -/
  mem_hollowOrtho : ∀ k : Fin n, T k ∈ M.hollowOrtho
  /-- Every `T_k` is traceless (`Tr(T_k) = 0`). -/
  trace_eq_zero : ∀ k : Fin n, (T k : Matrix (Fin d) (Fin d) ℂ).trace = 0
  /-- Normalization `⟨T_k, T_l⟩_ℝ = Tr(T_k T_l) = d δ_{kl}`. -/
  inner_eq : ∀ k l : Fin n, ⟪T k, T l⟫_ℝ = if k = l then (d : ℝ) else 0
  /-- `{I, T_1, ..., T_n}` spans `𝒱_⊥`. -/
  span_eq : Submodule.span ℝ ({oneHerm d} ∪ Set.range T) = M.hollowOrtho

/-- Linear combination `v · T = ∑ k, v_k T_k` as a `d × d` complex matrix. -/
def TracelessOrthoBasis.linComb {M : MetrologyModel d r s} (B : TracelessOrthoBasis M)
    (v : Fin B.n → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ k : Fin B.n, (v k : ℂ) • (B.T k : Matrix (Fin d) (Fin d) ℂ)

/-- Linear combination `v · T = ∑ k, v_k T_k` as an element of `HermMat d`. -/
def TracelessOrthoBasis.linCombHerm {M : MetrologyModel d r s} (B : TracelessOrthoBasis M)
    (v : Fin B.n → ℝ) : HermMat d :=
  ∑ k : Fin B.n, v k • B.T k

/-- Coercion of `B.linCombHerm v` to a complex matrix is `B.linComb v`. -/
@[simp] theorem TracelessOrthoBasis.coe_linCombHerm {M : MetrologyModel d r s}
    (B : TracelessOrthoBasis M) (v : Fin B.n → ℝ) :
    (B.linCombHerm v : Matrix (Fin d) (Fin d) ℂ) = B.linComb v := by
  simp only [linCombHerm, linComb, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext p q; simp [Complex.real_smul]

/-- `B.linComb v` is Hermitian. -/
theorem TracelessOrthoBasis.linComb_isHermitian {M : MetrologyModel d r s}
    (B : TracelessOrthoBasis M) (v : Fin B.n → ℝ) : (B.linComb v).IsHermitian := by
  rw [← B.coe_linCombHerm]; exact isHermitian_coe _

/-- `B.linComb v` is traceless. -/
@[simp] theorem TracelessOrthoBasis.trace_linComb {M : MetrologyModel d r s}
    (B : TracelessOrthoBasis M) (v : Fin B.n → ℝ) : (B.linComb v).trace = 0 := by
  rw [linComb, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [Matrix.trace_smul, B.trace_eq_zero k, smul_zero]

/-- `B.linCombHerm v` lies in `𝒱_⊥`. -/
theorem TracelessOrthoBasis.linCombHerm_mem_hollowOrtho {M : MetrologyModel d r s}
    (B : TracelessOrthoBasis M) (v : Fin B.n → ℝ) : B.linCombHerm v ∈ M.hollowOrtho :=
  Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (B.mem_hollowOrtho k)

/-- Inner product `⟨B.T l, B.linCombHerm v⟩_ℝ = d * v l`. -/
theorem TracelessOrthoBasis.inner_linCombHerm {M : MetrologyModel d r s}
    (B : TracelessOrthoBasis M) (v : Fin B.n → ℝ) (l : Fin B.n) :
    ⟪B.T l, B.linCombHerm v⟫_ℝ = (d : ℝ) * v l := by
  rw [linCombHerm, inner_sum]
  rw [Finset.sum_eq_single l]
  · rw [inner_smul_right, B.inner_eq l l, ite_eq_left rfl, mul_comm]
  · intro k _ hkl; rw [inner_smul_right, B.inner_eq l k, ite_eq_right (Ne.symm hkl), mul_zero]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Squared norm `⟨B.linCombHerm v, B.linCombHerm v⟩_ℝ = d * ∑ k, (v k)²`. -/
theorem TracelessOrthoBasis.inner_linCombHerm_self {M : MetrologyModel d r s}
    (B : TracelessOrthoBasis M) (v : Fin B.n → ℝ) :
    ⟪B.linCombHerm v, B.linCombHerm v⟫_ℝ = (d : ℝ) * ∑ k : Fin B.n, v k ^ 2 := by
  rw [linCombHerm, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, ← linCombHerm, B.inner_linCombHerm]
  simp only [conj_trivial]
  ring

/-- Every `X ∈ 𝒱_⊥` expands uniquely as `α • 1 - v · T` (`α = Tr(X)/d`, `v_k = -⟨T_k, X⟩/d`). -/
theorem TracelessOrthoBasis.exists_decomp_of_mem_hollowOrtho {M : MetrologyModel d r s}
    (B : TracelessOrthoBasis M) {X : HermMat d} (hX : X ∈ M.hollowOrtho) :
    ∃ (α : ℝ) (v : Fin B.n → ℝ), X = α • oneHerm d - B.linCombHerm v := by
  rw [← B.span_eq] at hX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ (rfl | ⟨k, rfl⟩)
    · exact ⟨1, 0, by simp [TracelessOrthoBasis.linCombHerm]⟩
    · refine ⟨0, Pi.single k (-1), ?_⟩
      rw [zero_smul, zero_sub, TracelessOrthoBasis.linCombHerm]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
  · exact ⟨0, 0, by simp [TracelessOrthoBasis.linCombHerm]⟩
  · rintro _ _ _ _ ⟨α₁, v₁, rfl⟩ ⟨α₂, v₂, rfl⟩
    refine ⟨α₁ + α₂, v₁ + v₂, ?_⟩
    have hlin : B.linCombHerm (v₁ + v₂) = B.linCombHerm v₁ + B.linCombHerm v₂ := by
      simp only [TracelessOrthoBasis.linCombHerm, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [add_smul, hlin]
    abel
  · rintro c _ _ ⟨α, v, rfl⟩
    refine ⟨c * α, c • v, ?_⟩
    have hlin : B.linCombHerm (c • v) = c • B.linCombHerm v := by
      simp only [TracelessOrthoBasis.linCombHerm, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
        mul_smul]
    rw [smul_sub, mul_smul, hlin]

/-- Existence of a `TracelessOrthoBasis` of cardinality `n = M.hollowDimN` whenever `1 ≤ d`
and PCC holds (`arXiv:2601.21801`, Eq. (11)). -/
theorem exists_tracelessOrthoBasis (M : MetrologyModel d r s) (hd : 1 ≤ d)
    (hPCC : M.SatisfiesPCC) :
    ∃ B : TracelessOrthoBasis M, B.n = M.hollowDimN := by
  have h1_mem : oneHerm d ∈ M.hollowOrtho := M.oneHerm_mem_hollowOrtho_iff_pcc.mpr hPCC
  have h1_ne : oneHerm d ≠ 0 := by
    intro h
    have htr : ((oneHerm d : Matrix (Fin d) (Fin d) ℂ).trace) = 0 := by
      rw [congrArg Subtype.val h]; simp
    rw [coe_oneHerm, Matrix.trace_one, Fintype.card_fin] at htr
    exact (Nat.cast_ne_zero.mpr (by omega : d ≠ 0)) htr
  let L : Submodule ℝ M.hollowOrtho := Submodule.span ℝ {(⟨oneHerm d, h1_mem⟩ : M.hollowOrtho)}
  let N : Submodule ℝ M.hollowOrtho := Lᗮ
  have hL_dim : Module.finrank ℝ L = 1 := by
    apply finrank_span_singleton
    intro h; exact h1_ne (congrArg Subtype.val h)
  have hN_dim : Module.finrank ℝ N = M.hollowDimN := by
    have hadd := Submodule.finrank_add_finrank_orthogonal L
    rw [hL_dim] at hadd
    rw [M.hollowDimN_eq]
    dsimp only [N]
    omega
  let eN : OrthonormalBasis (Fin (Module.finrank ℝ N)) ℝ N := stdOrthonormalBasis ℝ N
  let T : Fin (Module.finrank ℝ N) → HermMat d :=
    fun k ↦ Real.sqrt (d : ℝ) • (eN k : M.hollowOrtho).1
  have hT_mem : ∀ k, T k ∈ M.hollowOrtho := fun k ↦
    Submodule.smul_mem _ _ (eN k : M.hollowOrtho).2
  have hT_tr : ∀ k, (T k : Matrix (Fin d) (Fin d) ℂ).trace = 0 := by
    intro k
    have horth : ⟪(eN k : M.hollowOrtho), ⟨oneHerm d, h1_mem⟩⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal L (eN k : M.hollowOrtho)).mp (eN k).2 _
        (Submodule.subset_span rfl)
    have hre : ((T k : Matrix (Fin d) (Fin d) ℂ).trace).re = 0 := by
      rw [← inner_oneHerm]
      change ⟪Real.sqrt (d : ℝ) • (eN k : M.hollowOrtho).1, oneHerm d⟫_ℝ = 0
      rw [inner_smul_left, conj_trivial]
      have hinner_val : ⟪(eN k : M.hollowOrtho).1, oneHerm d⟫_ℝ = 0 := horth
      rw [hinner_val, mul_zero]
    have him : ((T k : Matrix (Fin d) (Fin d) ℂ).trace).im = 0 :=
      im_trace_of_isHermitian (isHermitian_coe (T k))
    exact Complex.ext (by simp [hre]) (by simp [him])
  have hT_inner : ∀ k l, ⟪T k, T l⟫_ℝ = if k = l then (d : ℝ) else 0 := by
    intro k l
    change ⟪Real.sqrt (d : ℝ) • (eN k : M.hollowOrtho).1,
      Real.sqrt (d : ℝ) • (eN l : M.hollowOrtho).1⟫_ℝ = _
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    have hsub : ⟪(eN k : M.hollowOrtho).1, (eN l : M.hollowOrtho).1⟫_ℝ = ⟪eN k, eN l⟫_ℝ := rfl
    rw [hsub]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, eN.orthonormal.1 k]
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg d)
      nlinarith [hsq]
    · rw [ite_eq_right hkl, eN.orthonormal.2 hkl, mul_zero, mul_zero]
  have hspan : Submodule.span ℝ ({oneHerm d} ∪ Set.range T) = M.hollowOrtho := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro X (rfl | ⟨k, rfl⟩)
      · exact h1_mem
      · exact hT_mem k
    · intro X hX
      let x : M.hollowOrtho := ⟨X, hX⟩
      have htop : L ⊔ N = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
      have hx_mem : x ∈ L ⊔ N := by rw [htop]; trivial
      rcases Submodule.mem_sup.mp hx_mem with ⟨y, hy, z, hz, hyz⟩
      have hX_eq : X = y.1 + z.1 := congrArg Subtype.val hyz.symm
      rw [hX_eq]
      refine Submodule.add_mem _ ?_ ?_
      · rcases Submodule.mem_span_singleton.mp hy with ⟨c, hc⟩
        have hy_eq : y.1 = c • oneHerm d := congrArg Subtype.val hc.symm
        rw [hy_eq]
        exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inl rfl))
      · have hz_repr := eN.sum_repr ⟨z, hz⟩
        have hz_eq : z.1 = ∑ k, ((eN.repr ⟨z, hz⟩ k) / Real.sqrt (d : ℝ)) • T k := by
          have h1 : z = ∑ k, (eN.repr ⟨z, hz⟩ k) • (eN k : M.hollowOrtho) := by
            have := congrArg Subtype.val hz_repr.symm
            simpa using this
          have h2 : z.1 = ∑ k, (eN.repr ⟨z, hz⟩ k) • (eN k : M.hollowOrtho).1 := by
            have := congrArg Subtype.val h1
            simpa using this
          rw [h2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [T]
          rw [smul_smul]
          congr 1
          have hsqrt : Real.sqrt (d : ℝ) ≠ 0 :=
            Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
          exact (div_mul_cancel₀ _ hsqrt).symm
        rw [hz_eq]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, rfl⟩))
  exact ⟨⟨Module.finrank ℝ N, T, hT_mem, hT_tr, hT_inner, hspan⟩, hN_dim⟩

/-! ### Theorem 2: Outcome-wise Saturability Criterion -/

/-- **Theorem 2 (Outcome-wise saturability criterion)** (`arXiv:2601.21801`, Theorem 2,
`thm:outcome-wise sat`, Eq. (12), `eq:opt-E-struct`, and End Matter Proof of Theorem 2):
When PCC holds (`d ≥ 2`), a rank-one projector `Π = |π⟩⟨π|` (`‖π‖ = 1`) saturates the
outcome-wise QCRB if and only if `Π = (1/d)(I - v · T)` for a non-zero real vector `v ∈ ℝ^n`
such that the traceless Hermitian matrix `v · T` has eigenvalue `1` with multiplicity `d - 1`. -/
theorem outcome_wise_saturability_criterion (M : MetrologyModel d r s) (hd : 2 ≤ d)
    (hPCC : M.SatisfiesPCC) (B : TracelessOrthoBasis M)
    (π : EuclideanSpace ℂ (Fin d)) (hπ : ‖π‖ = 1) :
    M.IsOutcomeOptimal π ↔
      ∃ v : Fin B.n → ℝ,
        v ≠ 0 ∧
        Cslib.Quantum.pureState π = ((d : ℂ)⁻¹) • (1 - B.linComb v) ∧
        eigenspaceDim (B.linComb v) 1 = d - 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne_R : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let π0 : Fin 0 → EuclideanSpace ℂ (Fin d) := Fin.elim0
  have hπ0 : Orthonormal ℂ π0 := ⟨fun q ↦ Fin.elim0 q, fun q ↦ Fin.elim0 q⟩
  have hμ : 0 + 2 ≤ d := by omega
  rw [M.isOutcomeOptimal_iff_mem_hollowOrtho]
  constructor
  · intro hmem
    rcases B.exists_decomp_of_mem_hollowOrtho hmem with ⟨α, w, hEq⟩
    -- Take trace of pureState π = α • 1 - B.linComb w to get α = 1 / d
    have hmat : Cslib.Quantum.pureState π = (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        B.linComb w := by
      have h := congrArg Subtype.val hEq
      simpa [Complex.real_smul] using h
    have htr : (Cslib.Quantum.pureState π).trace = (α : ℂ) * (d : ℂ) := by
      rw [hmat, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        B.trace_linComb, sub_zero, smul_eq_mul]
    rw [Cslib.Quantum.trace_pureState, hπ, one_pow, Complex.ofReal_one] at htr
    have hα : (α : ℂ) = (d : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left htr.symm
    let v : Fin B.n → ℝ := (d : ℝ) • w
    have hv_lin : B.linComb v = (d : ℂ) • B.linComb w := by
      simp only [TracelessOrthoBasis.linComb, v, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
        Complex.ofReal_mul, Complex.ofReal_natCast, mul_smul]
    have hH_eq : B.linComb v = 1 - (d : ℂ) • Cslib.Quantum.pureState π := by
      have h1 := congrArg (fun X ↦ (d : ℂ) • X) hmat
      rw [smul_sub, smul_smul, hα, mul_inv_cancel₀ hd_ne, one_smul, ← hv_lin] at h1
      calc B.linComb v = 1 - (1 - B.linComb v) := by abel
        _ = 1 - (d : ℂ) • Cslib.Quantum.pureState π := by rw [← h1]
    have hspec := (hermitian_traceless_spectral_projector_iff hμ π0 hπ0
      (B.linComb_isHermitian v) (B.trace_linComb v)).mp
    have hI0 : (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ q : Fin 0, Cslib.Quantum.pureState (π0 q) =
      1 := by
      simp
    have hdom : eigenspaceDim (B.linComb v) 1 = d - 1 := by
      have hres := hspec ⟨π, hπ, fun q ↦ Fin.elim0 q, by simpa [hI0] using hH_eq⟩
      simpa using hres.2
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 : B.linComb v = 0 := by simp [TracelessOrthoBasis.linComb, hv0]
      rw [h0] at hH_eq
      have htr0 : (1 - (d : ℂ) • Cslib.Quantum.pureState π) *ᵥ π.ofLp = 0 := by
        rw [← hH_eq, Matrix.zero_mulVec]
      rw [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec, ← ketBra_self, ketBra_mulVec,
        inner_self_eq_norm_sq_to_K, hπ] at htr0
      have hpi0 : (1 - (d : ℂ)) • π.ofLp = 0 := by
        simpa [sub_smul] using htr0
      have h1d : (1 : ℂ) - (d : ℂ) ≠ 0 := by
        intro heq
        have hre : (1 : ℝ) = (d : ℝ) := by
          have := congrArg Complex.re heq; simp at this; linarith
        have : (1 : ℕ) = d := by exact_mod_cast hre
        omega
      have hπ0' : π = 0 := WithLp.ofLp_injective 2 ((smul_eq_zero.mp hpi0).resolve_left h1d)
      rw [hπ0', norm_zero] at hπ
      norm_num at hπ
    refine ⟨v, hv_ne, ?_, hdom⟩
    have h1 : (d : ℂ) • Cslib.Quantum.pureState π = 1 - B.linComb v := by
      rw [hH_eq]; abel
    have h2 := congrArg (fun X ↦ (d : ℂ)⁻¹ • X) h1
    simpa [smul_smul, inv_mul_cancel₀ hd_ne] using h2
  · rintro ⟨v, _, hproj, _⟩
    have h1_mem : oneHerm d ∈ M.hollowOrtho := M.oneHerm_mem_hollowOrtho_iff_pcc.mpr hPCC
    have hv_mem : B.linCombHerm v ∈ M.hollowOrtho := B.linCombHerm_mem_hollowOrtho v
    have hEq : pureStateHerm π = (d : ℝ)⁻¹ • (oneHerm d - B.linCombHerm v) := by
      apply Subtype.ext
      ext p q
      simpa [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast] using
        congrFun (congrFun hproj p) q
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h1_mem hv_mem)

/-- **Constructive converse of Theorem 2**: any `v ∈ ℝ^n` whose matrix `v · T` has eigenvalue `1`
with multiplicity `d - 1` defines a rank-one optimal projector `Π = (1/d)(I - v · T)` with
`∑ k, (v k)² = d - 1` (`arXiv:2601.21801`, Theorem 2 and Eq. (S29)). -/
theorem exists_optimal_projector_of_eigenspaceDim (M : MetrologyModel d r s) (hd : 2 ≤ d)
    (hPCC : M.SatisfiesPCC) (B : TracelessOrthoBasis M) (v : Fin B.n → ℝ)
    (heig : eigenspaceDim (B.linComb v) 1 = d - 1) :
    ∃ π : EuclideanSpace ℂ (Fin d),
      ‖π‖ = 1 ∧
      Cslib.Quantum.pureState π = ((d : ℂ)⁻¹) • (1 - B.linComb v) ∧
      M.IsOutcomeOptimal π ∧
      ∑ k : Fin B.n, v k ^ 2 = (d : ℝ) - 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne_R : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let π0 : Fin 0 → EuclideanSpace ℂ (Fin d) := Fin.elim0
  have hπ0 : Orthonormal ℂ π0 := ⟨fun q ↦ Fin.elim0 q, fun q ↦ Fin.elim0 q⟩
  have hμ : 0 + 2 ≤ d := by omega
  have hH : (B.linComb v).IsHermitian := B.linComb_isHermitian v
  -- First show ker(v · T) = ⊥ because d - 1 eigenvalues are 1 and Tr = 0 forces the last to be 1 -
  -- d ≠ 0
  have hker0 : LinearMap.ker (B.linComb v).mulVecLin =
      Submodule.span ℂ (Set.range fun q : Fin 0 ↦ (π0 q).ofLp) := by
    have hbot : Submodule.span ℂ (Set.range fun q : Fin 0 ↦ (π0 q).ofLp) = ⊥ := by
      simp
    rw [hbot]
    apply Submodule.finrank_eq_zero.mp
    have hdim0 : Module.finrank ℂ (LinearMap.ker (B.linComb v).mulVecLin) =
        eigenspaceDim (B.linComb v) 0 := by
      rw [eigenspaceDim, Complex.ofReal_zero, zero_smul, sub_zero]
    rw [hdim0, eigenspaceDim_eq_card_eigenvalues hH 0]
    let S₁ : Finset (Fin d) := Finset.univ.filter fun i ↦ hH.eigenvalues i = 1
    let S₀ : Finset (Fin d) := Finset.univ.filter fun i ↦ hH.eigenvalues i = 0
    have hS1 : S₁.card = d - 1 := by rw [← eigenspaceDim_eq_card_eigenvalues hH 1, heig]
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_filter]; intro i _ h0 h1; linarith
    by_contra hne0
    have hpos : 0 < S₀.card := Nat.pos_of_ne_zero hne0
    have hunion : (S₀ ∪ S₁).card = d := by
      have hle : (S₀ ∪ S₁).card ≤ d := by
        simpa using Finset.card_le_univ (S₀ ∪ S₁)
      rw [Finset.card_union_of_disjoint hdisj, hS1] at hle ⊢
      omega
    have heq_univ : S₀ ∪ S₁ = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hunion)
    have htr : ∑ i : Fin d, hH.eigenvalues i = 0 := by
      have h1 := hH.trace_eq_sum_eigenvalues
      rw [B.trace_linComb] at h1
      exact Complex.ofReal_eq_zero.mp (by push_cast; exact h1.symm)
    rw [← heq_univ, Finset.sum_union hdisj] at htr
    have hs0 : ∑ i ∈ S₀, hH.eigenvalues i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hs1 : ∑ i ∈ S₁, hH.eigenvalues i = ((d - 1 : ℕ) : ℝ) := by
      have : ∑ i ∈ S₁, hH.eigenvalues i = ∑ _i ∈ S₁, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, hS1]
    rw [hs0, hs1, zero_add] at htr
    have hpos1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hspec := (hermitian_traceless_spectral_projector_iff hμ π0 hπ0 hH
    (B.trace_linComb v)).mpr ⟨hker0, by simpa using heig⟩
  rcases hspec with ⟨π, hπ_norm, _, hH_eq⟩
  have hproj : Cslib.Quantum.pureState π = ((d : ℂ)⁻¹) • (1 - B.linComb v) := by
    have h1 : B.linComb v = 1 - (d : ℂ) • Cslib.Quantum.pureState π := by simpa using hH_eq
    have h2 : (d : ℂ) • Cslib.Quantum.pureState π = 1 - B.linComb v := by rw [h1]; abel
    have h3 := congrArg (fun X ↦ (d : ℂ)⁻¹ • X) h2
    simpa [smul_smul, inv_mul_cancel₀ hd_ne] using h3
  have hopt : M.IsOutcomeOptimal π := by
    rw [M.isOutcomeOptimal_iff_mem_hollowOrtho]
    have h1_mem : oneHerm d ∈ M.hollowOrtho := M.oneHerm_mem_hollowOrtho_iff_pcc.mpr hPCC
    have hv_mem : B.linCombHerm v ∈ M.hollowOrtho := B.linCombHerm_mem_hollowOrtho v
    have hEq : pureStateHerm π = (d : ℝ)⁻¹ • (oneHerm d - B.linCombHerm v) := by
      apply Subtype.ext
      ext p q
      simpa [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast] using
        congrFun (congrFun hproj p) q
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h1_mem hv_mem)
  have hnorm_sq : ∑ k : Fin B.n, v k ^ 2 = (d : ℝ) - 1 := by
    have hinner := B.inner_linCombHerm_self v
    rw [herm_inner_eq_re_trace_mul, B.coe_linCombHerm] at hinner
    have h1 : B.linComb v = 1 - (d : ℂ) • Cslib.Quantum.pureState π := by simpa using hH_eq
    have hP2 : Cslib.Quantum.pureState π * Cslib.Quantum.pureState π =
        Cslib.Quantum.pureState π := by
      rw [← ketBra_self, ketBra_mul_ketBra, inner_self_eq_norm_sq_to_K, hπ_norm]; simp
    have htr2 : (B.linComb v * B.linComb v).trace = ((d * (d - 1) : ℝ) : ℂ) := by
      rw [h1, sub_mul, mul_sub, mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hP2,
        Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
        Cslib.Quantum.trace_pureState, hπ_norm, one_pow, Complex.ofReal_one, smul_eq_mul, mul_one]
      push_cast; ring
    rw [htr2, Complex.ofReal_re] at hinner
    have hcancel : (d : ℝ) * (∑ k : Fin B.n, v k ^ 2) = (d : ℝ) * ((d : ℝ) - 1) := by
      linarith
    exact mul_left_cancel₀ hd_ne_R hcancel
  exact ⟨π, hπ_norm, hproj, hopt, hnorm_sq⟩

/-! ### Theorem S4: Global Saturability Criterion -/

/-- **Theorem S4 (Global saturability criterion)** (`arXiv:2601.21801`, Supplemental Material
Section S4, Theorem S4, `thm:global-sat`, Eq. (S26)):
When PCC holds (`d ≥ 2`), the QCRB is saturable by a rank-one POVM if and only if there exists
a finite family `{(v^(ω), α^(ω) ∈ [0, 1])}` with `eigenspaceDim (v^(ω) · T) 1 = d - 1`,
`∑ ω, α^(ω) = d`, and `∑ ω, α^(ω) v^(ω) = 0`. -/
theorem global_saturability_criterion (M : MetrologyModel d r s) (hd : 2 ≤ d)
    (hPCC : M.SatisfiesPCC) (B : TracelessOrthoBasis M) :
    M.IsQCRBSaturable ↔
      ∃ (k : ℕ) (v : Fin k → Fin B.n → ℝ) (α : Fin k → ℝ),
        (∀ ω : Fin k, 0 ≤ α ω ∧ α ω ≤ 1) ∧
        (∀ ω : Fin k, eigenspaceDim (B.linComb (v ω)) 1 = d - 1) ∧
        (∑ ω : Fin k, α ω = (d : ℝ)) ∧
        (∀ j : Fin B.n, ∑ ω : Fin k, α ω * v ω j = 0) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne_R : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hsat
    rw [M.isQCRBSaturable_iff] at hsat
    rcases hsat with ⟨m, P, hP⟩
    let nz : Finset (Fin m) := Finset.univ.filter fun ω : Fin m ↦ P.vec ω ≠ 0
    let e : Fin nz.card ≃ {ω : Fin m // ω ∈ nz} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe nz)).symm
    let π_nz : Fin nz.card → EuclideanSpace ℂ (Fin d) := fun i ↦ P.vec (e i).1
    have hπ_ne : ∀ i : Fin nz.card, π_nz i ≠ 0 := fun i ↦ (Finset.mem_filter.mp (e i).2).2
    let α : Fin nz.card → ℝ := fun i ↦ ‖π_nz i‖ ^ 2
    let u : Fin nz.card → EuclideanSpace ℂ (Fin d) := fun i ↦ ((‖π_nz i‖ : ℂ)⁻¹) • π_nz i
    have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
      simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hπ_ne i))
    have hE_eq : ∀ i, Cslib.Quantum.pureState (π_nz i) =
      (α i : ℂ) • Cslib.Quantum.pureState (u i) := by
      intro i
      ext p q
      simp only [Cslib.Quantum.pureState_apply, Matrix.smul_apply, smul_eq_mul, u,
        WithLp.ofLp_smul, Pi.smul_apply, star_mul', α]
      have hn : (‖π_nz i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hπ_ne i))
      have hst : star ((‖π_nz i‖ : ℂ)⁻¹) = (‖π_nz i‖ : ℂ)⁻¹ := by simp
      rw [hst]
      push_cast
      field_simp [hn]
    have hu_opt : ∀ i, M.IsOutcomeOptimal (u i) := fun i ↦
      M.isOutcomeOptimal_smul _ _ ((M.isOptimalRankOnePOVM_iff P).mp hP (e i).1)
    have hv_ex : ∀ i : Fin nz.card, ∃ v : Fin B.n → ℝ,
        Cslib.Quantum.pureState (u i) = ((d : ℂ)⁻¹) • (1 - B.linComb v) ∧
        eigenspaceDim (B.linComb v) 1 = d - 1 := by
      intro i
      rcases (M.outcome_wise_saturability_criterion hd hPCC B (u i) (hu_norm i)).mp (hu_opt i) with
        ⟨v, _, h1, h2⟩
      exact ⟨v, h1, h2⟩
    choose v hv_proj hv_eig using hv_ex
    -- Show ∑ i, pureState (π_nz i) = 1
    have hsum_nz : ∑ i : Fin nz.card, Cslib.Quantum.pureState (π_nz i) = 1 := by
      rw [← P.sum_pureState]
      have h1 : ∑ i : Fin nz.card, Cslib.Quantum.pureState (π_nz i) =
          ∑ ω ∈ nz, Cslib.Quantum.pureState (P.vec ω) := by
        rw [← Finset.sum_coe_sort nz fun ω ↦ Cslib.Quantum.pureState (P.vec ω)]
        exact Equiv.sum_comp e (fun ω : {ω : Fin m // ω ∈ nz} ↦ Cslib.Quantum.pureState (P.vec ω.1))
      rw [h1]
      exact Finset.sum_subset (Finset.subset_univ nz) fun ω _ hnot ↦ by
        have h0 : P.vec ω = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hne⟩)
        rw [h0]; ext p q; simp [Cslib.Quantum.pureState_apply]
    -- Show α i ∈ [0, 1]
    have hα_bounds : ∀ i : Fin nz.card, 0 ≤ α i ∧ α i ≤ 1 := by
      intro i
      refine ⟨sq_nonneg _, ?_⟩
      have h1 : braKet (u i) (∑ j : Fin nz.card, Cslib.Quantum.pureState (π_nz j)) (u i) = 1 := by
        rw [hsum_nz, braKet_one, inner_self_eq_norm_sq_to_K, hu_norm i]; simp
      have hre : ∑ j : Fin nz.card, (braKet (u i) (Cslib.Quantum.pureState (π_nz j)) (u i)).re =
        1 := by
        rw [braKet_sum] at h1
        have := congrArg Complex.re h1
        simpa [Complex.re_sum] using this
      have hnonneg : ∀ j : Fin nz.card,
          0 ≤ (braKet (u i) (Cslib.Quantum.pureState (π_nz j)) (u i)).re := fun j ↦ by
        rw [← ketBra_self, braKet_ketBra]
        have hconj : ⟪π_nz j, u i⟫_ℂ = star ⟪u i, π_nz j⟫_ℂ :=
          (inner_conj_symm (𝕜 := ℂ) (π_nz j) (u i)).symm
        rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        exact_mod_cast sq_nonneg ‖⟪u i, π_nz j⟫_ℂ‖
      have hi_val : (braKet (u i) (Cslib.Quantum.pureState (π_nz i)) (u i)).re = α i := by
        rw [hE_eq i, braKet_smul, ← ketBra_self, braKet_ketBra, inner_self_eq_norm_sq_to_K,
          hu_norm i]
        simp
      rw [← hi_val, ← hre]
      exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    -- Completeness gives ∑ α_i = d and ∑ α_i v_i = 0
    have hsum_α : ∑ i : Fin nz.card, α i = (d : ℝ) := by
      have htr := congrArg Matrix.trace hsum_nz
      rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htr
      have hterm : ∀ i, (Cslib.Quantum.pureState (π_nz i)).trace = (α i : ℂ) := fun i ↦ by
        rw [Cslib.Quantum.trace_pureState]
      simp_rw [hterm] at htr
      exact Complex.ofReal_injective (by push_cast; exact htr)
    have hsum_αv : ∀ j : Fin B.n, ∑ i : Fin nz.card, α i * v i j = 0 := by
      have hcomb : ∑ i : Fin nz.card, α i • B.linCombHerm (v i) = 0 := by
        apply Subtype.ext
        have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) =
            ((d : ℂ)⁻¹) • ((∑ i, (α i : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) -
              ∑ i, (α i : ℂ) • B.linComb (v i)) := by
          conv_lhs => rw [← hsum_nz]
          simp_rw [hE_eq, hv_proj, smul_smul]
          rw [smul_sub, Finset.sum_smul, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_sub, smul_smul, smul_smul, mul_comm ((d : ℂ)⁻¹)]
        have hsum_c : (∑ i : Fin nz.card, (α i : ℂ)) = (d : ℂ) := by
          exact_mod_cast hsum_α
        rw [hsum_c] at h1
        have h2 := congrArg (fun X ↦ (d : ℂ) • X) h1
        rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul] at h2
        have hzero : ∑ i : Fin nz.card, (α i : ℂ) • B.linComb (v i) = 0 := by
          have : (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
              ∑ i : Fin nz.card, (α i : ℂ) • B.linComb (v i) =
              (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := h2.symm
          exact sub_eq_self.mp this
        simpa [Complex.real_smul] using hzero
      intro j
      have h0 : ⟪B.T j, ∑ i : Fin nz.card, α i • B.linCombHerm (v i)⟫_ℝ = 0 := by
        rw [hcomb, inner_zero_right]
      rw [inner_sum] at h0
      have hterm : ∀ i, ⟪B.T j, α i • B.linCombHerm (v i)⟫_ℝ = (d : ℝ) * (α i * v i j) := fun i ↦ by
        rw [inner_smul_right, B.inner_linCombHerm]; ring
      simp_rw [hterm, ← Finset.mul_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left hd_ne_R
    exact ⟨nz.card, v, α, hα_bounds, hv_eig, hsum_α, hsum_αv⟩
  · rintro ⟨k, v, α, hα, hv_eig, hsum_α, hsum_αv⟩
    have hproj_ex : ∀ ω : Fin k, ∃ π : EuclideanSpace ℂ (Fin d),
        ‖π‖ = 1 ∧ Cslib.Quantum.pureState π = ((d : ℂ)⁻¹) • (1 - B.linComb (v ω)) ∧
        M.IsOutcomeOptimal π := fun ω ↦ by
      rcases M.exists_optimal_projector_of_eigenspaceDim hd hPCC B (v ω) (hv_eig ω) with
        ⟨π, h1, h2, h3, _⟩
      exact ⟨π, h1, h2, h3⟩
    choose u hu_norm hu_proj hu_opt using hproj_ex
    let vec : Fin k → EuclideanSpace ℂ (Fin d) := fun ω ↦ (Real.sqrt (α ω) : ℂ) • u ω
    have hpure : ∀ ω : Fin k,
        Cslib.Quantum.pureState (vec ω) = (α ω : ℂ) • Cslib.Quantum.pureState (u ω) := fun ω ↦ by
      ext p q
      simp only [Cslib.Quantum.pureState_apply, vec, WithLp.ofLp_smul, Pi.smul_apply,
        Matrix.smul_apply, smul_eq_mul, star_mul']
      have hst : star (Real.sqrt (α ω) : ℂ) = (Real.sqrt (α ω) : ℂ) := by simp
      rw [hst]
      have hsq : (Real.sqrt (α ω) : ℂ) * (Real.sqrt (α ω) : ℂ) = (α ω : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hα ω).1
      calc (Real.sqrt (α ω) : ℂ) * (u ω).ofLp p * ((Real.sqrt (α ω) : ℂ) * star ((u ω).ofLp q))
          = ((Real.sqrt (α ω) : ℂ) * (Real.sqrt (α ω) : ℂ)) *
              ((u ω).ofLp p * star ((u ω).ofLp q)) := by ring
        _ = (α ω : ℂ) * ((u ω).ofLp p * star ((u ω).ofLp q)) := by rw [hsq]
    have hsum : ∑ ω : Fin k, Cslib.Quantum.pureState (vec ω) = 1 := by
      simp_rw [hpure, hu_proj, smul_smul, mul_comm (α _ : ℂ), ← smul_smul, ← Finset.smul_sum,
        smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have h1 : (∑ ω : Fin k, (α ω : ℂ)) = (d : ℂ) := by exact_mod_cast hsum_α
      have h2 : ∑ ω : Fin k, (α ω : ℂ) • B.linComb (v ω) = 0 := by
        simp only [TracelessOrthoBasis.linComb, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← Finset.sum_smul]
        have hj : (∑ ω : Fin k, (α ω : ℂ) * (v ω j : ℂ)) = 0 := by
          exact_mod_cast hsum_αv j
        rw [hj, zero_smul]
      rw [h1, h2, sub_zero, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
    rw [M.isQCRBSaturable_iff]
    refine ⟨k, ⟨vec, hsum⟩, (M.isOptimalRankOnePOVM_iff _).mpr fun ω ↦ ?_⟩
    exact M.isOutcomeOptimal_smul (u ω) _ (hu_opt ω)

/-- **Projective specialization of Theorem S4** (`arXiv:2601.21801`, Eq. (S27)):
When PCC holds (`d ≥ 2`), the QCRB is saturable by a rank-one projective measurement
(orthonormal basis) iff there exist `d` vectors `v^(1), ..., v^(d) ∈ ℝ^n` with
`eigenspaceDim (v^(ω) · T) 1 = d - 1` and `∑ ω, v^(ω) = 0`. -/
theorem projective_saturability_criterion (M : MetrologyModel d r s) (hd : 2 ≤ d)
    (hPCC : M.SatisfiesPCC) (B : TracelessOrthoBasis M) :
    M.IsProjectivelySaturable ↔
      ∃ v : Fin d → Fin B.n → ℝ,
        (∀ ω : Fin d, eigenspaceDim (B.linComb (v ω)) 1 = d - 1) ∧
        (∀ j : Fin B.n, ∑ ω : Fin d, v ω j = 0) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne_R : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [M.isProjectivelySaturable_iff]
  constructor
  · rintro ⟨b, hb⟩
    have hv_ex : ∀ ω : Fin d, ∃ v : Fin B.n → ℝ,
        Cslib.Quantum.pureState (b ω) = ((d : ℂ)⁻¹) • (1 - B.linComb v) ∧
        eigenspaceDim (B.linComb v) 1 = d - 1 := fun ω ↦ by
      rcases (M.outcome_wise_saturability_criterion hd hPCC B (b ω) (b.orthonormal.1 ω)).mp
        (by simpa using (M.isOptimalRankOnePOVM_iff _).mp hb ω) with ⟨v, _, h1, h2⟩
      exact ⟨v, h1, h2⟩
    choose v hv_proj hv_eig using hv_ex
    refine ⟨v, hv_eig, fun j ↦ ?_⟩
    have hsum : ∑ ω : Fin d, Cslib.Quantum.pureState (b ω) = 1 := by
      simpa using (RankOnePOVM.ofOrthonormalBasis b).sum_pureState
    have hcomb : ∑ ω : Fin d, B.linCombHerm (v ω) = 0 := by
      apply Subtype.ext
      have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) =
          ((d : ℂ)⁻¹) • ((d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
            ∑ ω : Fin d, B.linComb (v ω)) := by
        conv_lhs => rw [← hsum]
        simp_rw [hv_proj]
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        congr 2; ext p q; simp
      have h2 := congrArg (fun X ↦ (d : ℂ) • X) h1
      rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul] at h2
      have hzero : ∑ ω : Fin d, B.linComb (v ω) = 0 := sub_eq_self.mp h2.symm
      simpa using hzero
    have h0 : ⟪B.T j, ∑ ω : Fin d, B.linCombHerm (v ω)⟫_ℝ = 0 := by rw [hcomb, inner_zero_right]
    rw [inner_sum] at h0
    simp_rw [B.inner_linCombHerm, ← Finset.mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left hd_ne_R
  · rintro ⟨v, hv_eig, hsum_v⟩
    have hproj_ex : ∀ ω : Fin d, ∃ π : EuclideanSpace ℂ (Fin d),
        ‖π‖ = 1 ∧ Cslib.Quantum.pureState π = ((d : ℂ)⁻¹) • (1 - B.linComb (v ω)) ∧
        M.IsOutcomeOptimal π := fun ω ↦ by
      rcases M.exists_optimal_projector_of_eigenspaceDim hd hPCC B (v ω) (hv_eig ω) with
        ⟨π, h1, h2, h3, _⟩
      exact ⟨π, h1, h2, h3⟩
    choose u hu_norm hu_proj hu_opt using hproj_ex
    -- Since ∑ ω, |u_ω⟩⟨u_ω| = 1 and d vectors in ℂ^d, U = [u_0 | ... | u_{d-1}] satisfies U Uᴴ = 1
    -- hence Uᴴ U = 1, so {u_ω} is an orthonormal basis!
    have hsum_u : ∑ ω : Fin d, Cslib.Quantum.pureState (u ω) = 1 := by
      simp_rw [hu_proj]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      have h2 : ∑ ω : Fin d, B.linComb (v ω) = 0 := by
        simp only [TracelessOrthoBasis.linComb]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← Finset.sum_smul]
        have hj : (∑ ω : Fin d, (v ω j : ℂ)) = 0 := by exact_mod_cast hsum_v j
        rw [hj, zero_smul]
      rw [h2, sub_zero]
      have hd1 : d • (1 : Matrix (Fin d) (Fin d) ℂ) = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext p q; simp
      rw [hd1, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
    let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun p ω ↦ (u ω).ofLp p
    have hUU : U * Uᴴ = 1 := by
      rw [← hsum_u]
      ext p q
      simp [U, Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.sum_apply]
    have hU_orth : Uᴴ * U = 1 := mul_eq_one_comm.mp hUU
    have hu_orth : Orthonormal ℂ u := by
      refine ⟨hu_norm, fun ω₁ ω₂ hne ↦ ?_⟩
      have h := congrFun (congrFun hU_orth ω₁) ω₂
      rw [Matrix.one_apply_ne hne] at h
      dsimp only
      rw [inner_eq_star_dotProduct, dotProduct]
      simpa [U, Matrix.mul_apply] using h
    let b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
      OrthonormalBasis.mkOfOrthogonalEqBot hu_orth (by
        apply Submodule.finrank_eq_zero.mp
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ (Set.range u))
        rw [finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace_fin] at hadd
        omega)
    refine ⟨b, (M.isOptimalRankOnePOVM_iff _).mpr fun ω ↦ ?_⟩
    rw [RankOnePOVM.ofOrthonormalBasis_vec]
    have hbω : b ω = u ω := by simp [b]
    rw [hbω]
    exact hu_opt ω

end MetrologyModel

/-! ### Section S5: Lemma S4, Observation S2, and Observation S3 -/

/-- **Lemma S4** (`arXiv:2601.21801`, Supplemental Material Section S5, Lemma S4,
`lem:rank-one-generalied-structure`):
Given orthonormal `{π_q}_{q=1}^μ` (`μ ≤ d - 2`), projector `I^{(μ+1)} = I - ∑_q |π_q⟩⟨π_q|`,
and traceless Hermitian matrices `{T_k}_{k=1}^m`, a real linear combination of `I^{(μ+1)}` and
`{T_k}` forms a rank-one projector `|u⟩⟨u|` orthogonal to `{π_q}` iff there exists `v ∈ ℝ^m`
such that `ker(v · T) = span_ℂ {π_q}` and `1` is an eigenvalue of `v · T` with multiplicity
`d - μ - 1`. -/
theorem rank_one_generalized_structure {d μ m : ℕ} (hμ : μ + 2 ≤ d)
    (π : Fin μ → EuclideanSpace ℂ (Fin d)) (hπ : Orthonormal ℂ π)
    (T : Fin m → HermMat d) (hT_tr : ∀ k : Fin m, (T k : Matrix (Fin d) (Fin d) ℂ).trace = 0) :
    let I_rem : Matrix (Fin d) (Fin d) ℂ := 1 - ∑ q : Fin μ, Cslib.Quantum.pureState (π q)
    (∃ (u : EuclideanSpace ℂ (Fin d)) (α : ℝ) (v : Fin m → ℝ),
      ‖u‖ = 1 ∧ (∀ q : Fin μ, ⟪π q, u⟫_ℂ = 0) ∧
      Cslib.Quantum.pureState u =
        (((d - μ : ℕ) : ℂ)⁻¹) • ((α : ℂ) • I_rem -
          ∑ k : Fin m, (v k : ℂ) • (T k : Matrix (Fin d) (Fin d) ℂ))) ↔
    (∃ v : Fin m → ℝ,
      let H : Matrix (Fin d) (Fin d) ℂ := ∑ k : Fin m, (v k : ℂ) • (T k : Matrix (Fin d) (Fin d) ℂ)
      LinearMap.ker H.mulVecLin = Submodule.span ℂ (Set.range fun q : Fin μ ↦ (π q).ofLp) ∧
      eigenspaceDim H 1 = d - μ - 1) := by
  intro I_rem
  have hdm_ne : ((d - μ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI_tr : I_rem.trace = ((d - μ : ℕ) : ℂ) := by
    dsimp only [I_rem]
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_sum]
    have ht : ∀ q : Fin μ, (Cslib.Quantum.pureState (π q)).trace = 1 := fun q ↦ by
      rw [Cslib.Quantum.trace_pureState, hπ.1 q]; simp
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega)]
  have hH_herm : ∀ v : Fin m → ℝ,
      (∑ k : Fin m, (v k : ℂ) • (T k : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := fun v ↦ by
    change (∑ k : Fin m, (v k : ℂ) • (T k : Matrix (Fin d) (Fin d) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, (isHermitian_coe (T k)).eq]
    simp
  have hH_tr : ∀ v : Fin m → ℝ,
      (∑ k : Fin m, (v k : ℂ) • (T k : Matrix (Fin d) (Fin d) ℂ)).trace = 0 := fun v ↦ by
    rw [Matrix.trace_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [Matrix.trace_smul, hT_tr k, smul_zero]
  constructor
  · rintro ⟨u, α, v, hu_norm, hu_orth, hEq⟩
    let H : Matrix (Fin d) (Fin d) ℂ := ∑ k : Fin m, (v k : ℂ) • (T k : Matrix (Fin d) (Fin d) ℂ)
    have htr := congrArg Matrix.trace hEq
    rw [Cslib.Quantum.trace_pureState, hu_norm, one_pow, Complex.ofReal_one, Matrix.trace_smul,
      Matrix.trace_sub, Matrix.trace_smul, hI_tr, hH_tr v, sub_zero, smul_eq_mul,
        smul_eq_mul] at htr
    have hα : (α : ℂ) = 1 := by
      have h1 : ((d - μ : ℕ) : ℂ)⁻¹ * ((α : ℂ) * ((d - μ : ℕ) : ℂ)) = (α : ℂ) := by
        field_simp [hdm_ne]
      rw [h1] at htr
      exact htr.symm
    have hH_eq : H = I_rem - ((d - μ : ℕ) : ℂ) • Cslib.Quantum.pureState u := by
      have h1 := congrArg (fun X ↦ ((d - μ : ℕ) : ℂ) • X) hEq
      rw [smul_smul, mul_inv_cancel₀ hdm_ne, one_smul, hα, one_smul] at h1
      calc H = I_rem - (I_rem - H) := by abel
        _ = I_rem - ((d - μ : ℕ) : ℂ) • Cslib.Quantum.pureState u := by rw [← h1]
    exact ⟨v, (hermitian_traceless_spectral_projector_iff hμ π hπ (hH_herm v) (hH_tr v)).mp
      ⟨u, hu_norm, hu_orth, hH_eq⟩⟩
  · rintro ⟨v, hker, heig⟩
    rcases (hermitian_traceless_spectral_projector_iff hμ π hπ (hH_herm v) (hH_tr v)).mpr
      ⟨hker, heig⟩ with ⟨u, hu_norm, hu_orth, hH_eq⟩
    refine ⟨u, 1, v, hu_norm, hu_orth, ?_⟩
    have h1 : ((d - μ : ℕ) : ℂ) • Cslib.Quantum.pureState u =
        I_rem - ∑ k : Fin m, (v k : ℂ) • (T k : Matrix (Fin d) (Fin d) ℂ) := by
      dsimp only [I_rem]; rw [hH_eq]; abel
    have h2 := congrArg (fun X ↦ (((d - μ : ℕ) : ℂ)⁻¹) • X) h1
    simpa [smul_smul, inv_mul_cancel₀ hdm_ne] using h2

/-- **Observation S2** (`arXiv:2601.21801`, Supplemental Material Section S5, Observation S2,
`obs:constraint-counting1`):
Given orthonormal `{π_q}_{q=1}^μ` (`μ ≥ 1`) and Hermitian `T` with `⟨π_q | T | π_q⟩ = 0` for all
`q`, the subspace `span_ℂ {π_q}` equals `ker T` if and only if there exists a real eigenvalue
`λ` whose eigenspace `ker(T - λ I)` equals `span_ℂ {π_q}`. -/
theorem kernel_eq_span_iff_degenerate_in_span {d μ : ℕ} (hμ : 0 < μ)
    (π : Fin μ → EuclideanSpace ℂ (Fin d)) (hπ : Orthonormal ℂ π)
    (T : Matrix (Fin d) (Fin d) ℂ) (hdiag : ∀ q : Fin μ, braKet (π q) T (π q) = 0) :
    LinearMap.ker T.mulVecLin = Submodule.span ℂ (Set.range fun q : Fin μ ↦ (π q).ofLp) ↔
      ∃ lam : ℝ,
        LinearMap.ker (T - (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin =
          Submodule.span ℂ (Set.range fun q : Fin μ ↦ (π q).ofLp) := by
  constructor
  · intro hker
    exact ⟨0, by simpa using hker⟩
  · rintro ⟨lam, hlam⟩
    let q₀ : Fin μ := ⟨0, hμ⟩
    have hmem : (π q₀).ofLp ∈
        LinearMap.ker (T - (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin := by
      rw [hlam]; exact Submodule.subset_span ⟨q₀, rfl⟩
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      one_mulVec, sub_eq_zero] at hmem
    have hbra : braKet (π q₀) T (π q₀) = (lam : ℂ) := by
      rw [braKet_eq_inner_mulVec, hmem]
      have hto : WithLp.toLp 2 ((lam : ℂ) • (π q₀).ofLp) = (lam : ℂ) • π q₀ := rfl
      rw [hto, inner_smul_right, inner_self_eq_norm_sq_to_K, hπ.1 q₀]
      simp
    have hlam0 : lam = 0 := Complex.ofReal_eq_zero.mp (hbra.symm.trans (hdiag q₀))
    rw [hlam0] at hlam
    simpa using hlam

/-- **Observation S3** (`arXiv:2601.21801`, Supplemental Material Section S5, Observation S3,
`obs:constraint-counting2`):
Given orthonormal `{π_1, ..., π_μ}` in `ℂ^d` (`μ ≤ d`), there exists an orthonormal complement
family `{e_1, ..., e_{d-μ}}` such that `x ∈ span_ℂ {π_1, ..., π_μ}` iff the `2(d - μ)` real
equations `Re ⟨e_j | x⟩ = 0` and `Im ⟨e_j | x⟩ = 0` (`j = 1, ..., d - μ`) hold. -/
theorem mem_span_iff_orthogonal_complement_constraints {d μ : ℕ}
    (π : Fin μ → EuclideanSpace ℂ (Fin d)) (hπ : Orthonormal ℂ π) :
    ∃ e : Fin (d - μ) → EuclideanSpace ℂ (Fin d),
      Orthonormal ℂ e ∧
      (∀ (j : Fin (d - μ)) (q : Fin μ), ⟪e j, π q⟫_ℂ = 0) ∧
      ∀ x : EuclideanSpace ℂ (Fin d),
        x ∈ Submodule.span ℂ (Set.range π) ↔
          ∀ j : Fin (d - μ), (⟪e j, x⟫_ℂ).re = 0 ∧ (⟪e j, x⟫_ℂ).im = 0 := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ (Set.range π)
  have hS_dim : Module.finrank ℂ S = μ := by
    rw [finrank_span_eq_card hπ.linearIndependent, Fintype.card_fin]
  have hO_dim : Module.finrank ℂ Sᗮ = d - μ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    rw [hS_dim, finrank_euclideanSpace_fin] at hadd
    omega
  let bO : OrthonormalBasis (Fin (Module.finrank ℂ Sᗮ)) ℂ Sᗮ := stdOrthonormalBasis ℂ Sᗮ
  let eqv : Fin (d - μ) ≃ Fin (Module.finrank ℂ Sᗮ) := finCongr hO_dim.symm
  let e : Fin (d - μ) → EuclideanSpace ℂ (Fin d) := fun j ↦ (bO (eqv j)).1
  have he_orth : Orthonormal ℂ e := by
    refine ⟨fun j ↦ bO.orthonormal.1 (eqv j), fun j₁ j₂ hne ↦ ?_⟩
    exact bO.orthonormal.2 (fun h ↦ hne (eqv.injective h))
  have he_perp : ∀ (j : Fin (d - μ)) (q : Fin μ), ⟪e j, π q⟫_ℂ = 0 := by
    intro j q
    rw [← inner_conj_symm (𝕜 := ℂ) (e j) (π q)]
    have h0 : ⟪π q, e j⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal S (e j)).mp (bO (eqv j)).2 (π q) (Submodule.subset_span ⟨q, rfl⟩)
    rw [h0, map_zero]
  refine ⟨e, he_orth, he_perp, fun x ↦ ?_⟩
  have hspan_O : Submodule.span ℂ (Set.range e) = Sᗮ := by
    have hle : Submodule.span ℂ (Set.range e) ≤ Sᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (bO (eqv j)).2
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin, hO_dim]
  have hOO : Sᗮᗮ = S := Submodule.orthogonal_orthogonal S
  calc x ∈ S ↔ x ∈ Sᗮᗮ := by rw [hOO]
    _ ↔ ∀ y ∈ Sᗮ, ⟪y, x⟫_ℂ = 0 := Submodule.mem_orthogonal Sᗮ x
    _ ↔ ∀ j : Fin (d - μ), ⟪e j, x⟫_ℂ = 0 := by
          constructor
          · intro h j; exact h (e j) (bO (eqv j)).2
          · intro h y hy
            rw [← hspan_O] at hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨j, rfl⟩; exact h j
            · simp
            · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
            · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
    _ ↔ ∀ j : Fin (d - μ), (⟪e j, x⟫_ℂ).re = 0 ∧ (⟪e j, x⟫_ℂ).im = 0 := by
          refine forall_congr' fun j ↦ ?_
          exact Complex.ext_iff

end Papers.arxiv_2601_21801
