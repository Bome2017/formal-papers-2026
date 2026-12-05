module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.MobiusMap
public import Papers.arxiv_2606_20126.DomainChainsAndGrassmann
public import Papers.arxiv_2606_20126.ProjectiveSpace

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Instances.Matrix

/-!
# Möbius Order Isomorphisms `ψ_A : U_A → U_{-A}`

Completion of Proposition `\ref{predmain}` in Peter Šemrl's paper, proving that `ψ_A` is an order
isomorphism of `U_A` onto `U_{-A}` for both the Loewner order `≤` and the strict Loewner order `<`
for every `n : ℕ`, proved under standard Lean axioms.

## Main declarations

* `psiSymm_strictlyLoewnerLT_iff_of_mem_domainU`: strict Loewner order equivalence
  `ψ_A(X) < ψ_A(Y) ↔ X < Y` on `U_A`.
* `psiSymm_le_psiSymm_iff_of_mem_domainU`: Loewner order equivalence `ψ_A(X) ≤ ψ_A(Y) ↔ X ≤ Y`
  on `U_A`.
* `psiSymm_isOrderIsoOn_domainU`: `IsOrderIsoOn (domainU A) (domainU (-A)) (psiSymmDomainU A)`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`):
* Section 1 & Section 3, Proposition `\ref{predmain}` (lines 113–124, proof lines 877–960):
  `psiSymm_strictlyLoewnerLT_iff_of_mem_domainU`, `psiSymm_le_psiSymm_iff_of_mem_domainU`,
  `psiSymm_isOrderIsoOn_domainU`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section PropositionPredmainOrder

private lemma isUnit_iff_rank_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsUnit M ↔ M.rank = n := by
  refine ⟨fun hunit ↦ ?_, fun hrank ↦ ?_⟩
  · have hsurj : Function.Surjective M.mulVecLin := fun v ↦
      ⟨M⁻¹ *ᵥ v, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
          Matrix.one_mulVec]⟩
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
      Fintype.card_fin]
  · have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
      simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using hrank)
    have hsurj : Function.Surjective M.mulVecLin := LinearMap.range_eq_top.mp htop
    have hbij : Function.Bijective M.mulVecLin :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective M.mulVecLin hbij
    let Minv : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    refine ⟨⟨M, Minv, ?_, ?_⟩, rfl⟩
    · apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      have h1 : Matrix.toLin' (M * Minv) v = M *ᵥ e.symm v := by
        rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply,
          Matrix.toLin'_toMatrix']; rfl
      rw [h1, Matrix.toLin'_one, LinearMap.id_apply]; exact e.apply_symm_apply v
    · apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      have h1 : Matrix.toLin' (Minv * M) v = e.symm (M *ᵥ v) := by
        rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
          Matrix.toLin'_apply]; rfl
      rw [h1, Matrix.toLin'_one, LinearMap.id_apply]; exact e.symm_apply_apply v

private lemma rank_smul_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) ℝ) :
    (c • M).rank = M.rank := by
  have hrange : LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext w
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨c • v, by simpa [Matrix.mulVec_smul] using hv⟩,
      fun ⟨v, hv⟩ ↦ ⟨c⁻¹ • v, by
        rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hv]⟩⟩
  rw [Matrix.rank, Matrix.rank, hrange]

private lemma range_mulVecLin_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (LinearMap.range M.mulVecLin).map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap =
      LinearMap.range M.toEuclideanLin := by
  ext v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply,
    LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨WithLp.toLp 2 y, PiLp.ext fun i ↦ ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨M *ᵥ y.ofLp, ⟨y.ofLp, rfl⟩, PiLp.ext fun i ↦ ?_⟩⟩
  · simpa [Matrix.toLpLin_apply] using congr_fun (congr_arg WithLp.ofLp hy) i
  · simpa [Matrix.toLpLin_apply] using congr_fun (congr_arg WithLp.ofLp hy) i

private lemma rank_one_symm_eq_smul_proj {n : ℕ} {S : SymmetricMatrix n}
    (hr : (S : Matrix (Fin n) (Fin n) ℝ).rank = 1) :
    (S : Matrix (Fin n) (Fin n) ℝ).trace ≠ 0 ∧
      ∃ Q : RankOneProj n, S = ((S : Matrix (Fin n) (Fin n) ℝ).trace) • Q.1 := by
  have hrE : Module.finrank ℝ (LinearMap.range (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin) =
      1 := by
    rw [← range_mulVecLin_toEuclideanLin, LinearEquiv.finrank_map_eq]
    exact hr
  obtain ⟨v, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp hrE
  have hnorm_ne : ‖(v : EuclideanSpace ℝ (Fin n))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hv_ne (Subtype.ext h)
  let x : EuclideanSpace ℝ (Fin n) :=
    ‖(v : EuclideanSpace ℝ (Fin n))‖⁻¹ • (v : EuclideanSpace ℝ (Fin n))
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hnorm_ne]
  let Q : RankOneProj n := rankOneProjOfUnitVec x hx
  have hx_mem : x ∈ LinearMap.range (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin :=
    Submodule.smul_mem _ _ v.2
  obtain ⟨r, hr_eq⟩ := hv_span ⟨(S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x,
    LinearMap.mem_range_self _ x⟩
  let c : ℝ := r * ‖(v : EuclideanSpace ℝ (Fin n))‖
  have hSx : (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = c • x := by
    have h' := congr_arg Subtype.val hr_eq
    simp only [Submodule.coe_smul] at h'
    rw [← h', smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one]
  have hsym : (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (symm_isHermitian S)
  have hS_eq : S = c • Q.1 := by
    apply ext_symm
    apply Matrix.toEuclideanLin.injective
    ext z i
    obtain ⟨cz, hcz⟩ := hv_span ⟨(S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z,
      LinearMap.mem_range_self _ z⟩
    have hSz : (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z =
        (cz * ‖(v : EuclideanSpace ℝ (Fin n))‖) • x := by
      have h' := congr_arg Subtype.val hcz
      simp only [Submodule.coe_smul] at h'
      rw [← h', smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one]
    have hcoeff : cz * ‖(v : EuclideanSpace ℝ (Fin n))‖ = c * ⟪x, z⟫_ℝ := by
      calc cz * ‖(v : EuclideanSpace ℝ (Fin n))‖
        _ = (cz * ‖(v : EuclideanSpace ℝ (Fin n))‖) * ⟪x, x⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
        _ = ⟪x, (cz * ‖(v : EuclideanSpace ℝ (Fin n))‖) • x⟫_ℝ := (inner_smul_right x x _).symm
        _ = ⟪x, (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z⟫_ℝ := by rw [← hSz]
        _ = ⟪(S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x, z⟫_ℝ := (hsym x z).symm
        _ = ⟪c • x, z⟫_ℝ := by rw [hSx]
        _ = c * ⟪x, z⟫_ℝ := by rw [inner_smul_left, RCLike.conj_to_real]
    have hinner : ⟪x, z⟫_ℝ = x.ofLp ⬝ᵥ z.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
    rw [hSz, hcoeff]
    simp only [coe_smul_symm, Matrix.toLpLin_apply, Matrix.smul_mulVec, Pi.smul_apply,
      WithLp.ofLp_smul, smul_eq_mul, coe_rankOneProjOfUnitVec, Q, Matrix.mulVec,
      Matrix.vecMulVec_apply, hinner]
    change (c * (x.ofLp ⬝ᵥ z.ofLp)) * x.ofLp i =
      c * ∑ j : Fin n, x.ofLp i * x.ofLp j * z.ofLp j
    rw [dotProduct, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have htr : (S : Matrix (Fin n) (Fin n) ℝ).trace = c := by
    rw [hS_eq, coe_smul_symm, Matrix.trace_smul, smul_eq_mul, trace_rankOneProj Q, mul_one]
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at hS_eq
    rw [hS_eq, coe_zero_symm, Matrix.rank_zero] at hr
    omega
  rw [htr]
  exact ⟨hc0, Q, hS_eq⟩

private lemma eq_of_smul_proj_eq {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0)
    {Q₁ Q₂ : RankOneProj n} (h : c₁ • Q₁.1 = c₂ • Q₂.1) :
    c₁ = c₂ ∧ Q₁ = Q₂ := by
  have htr := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ).trace) h
  simp only [coe_smul_symm, Matrix.trace_smul, smul_eq_mul, trace_rankOneProj, mul_one] at htr
  refine ⟨htr, ?_⟩
  apply Subtype.ext
  have h' : c₁⁻¹ • (c₁ • Q₁.1) = c₁⁻¹ • (c₂ • Q₂.1) := congr_arg (c₁⁻¹ • ·) h
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc₁, one_smul, ← htr, inv_mul_cancel₀ hc₁,
    one_smul] at h'

private lemma eq_of_rank_smul_sub_smul_eq_one {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {Q₁ Q₂ : RankOneProj n}
    (hr : (c₁ • (Q₁.1 : Matrix (Fin n) (Fin n) ℝ) - c₂ • Q₂.1).rank = 1) :
    Q₁ = Q₂ := by
  by_contra hne
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec Q₁
  obtain ⟨y, hy, rfl⟩ := exists_rankOneProjOfUnitVec Q₂
  let d : ℝ := x.ofLp ⬝ᵥ y.ofLp
  have hxy_inner : ⟪x, y⟫_ℝ = d := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [d]
  have hyx_inner : ⟪y, x⟫_ℝ = d := (real_inner_comm x y).trans hxy_inner
  have hxx : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have h1 := real_inner_self_eq_norm_sq x
    rw [hx, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct] using h1
  have hyy : y.ofLp ⬝ᵥ y.ofLp = 1 := by
    have h1 := real_inner_self_eq_norm_sq y
    rw [hy, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct] using h1
  have hd_sq_ne : 1 - d ^ 2 ≠ 0 := by
    intro hd1
    have hnorm0 : ‖x - d • y‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hx, hy, hxy_inner, hyx_inner]
      linarith
    have hxy_eq : x = d • y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    have hd_sq : d ^ 2 = 1 := by linarith
    apply hne
    apply Subtype.ext; apply ext_symm; ext i j
    simp only [coe_rankOneProjOfUnitVec, Matrix.vecMulVec_apply, hxy_eq, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    calc (d * y.ofLp i) * (d * y.ofLp j) = d ^ 2 * (y.ofLp i * y.ofLp j) := by ring
      _ = y.ofLp i * y.ofLp j := by rw [hd_sq, one_mul]
  let M : Matrix (Fin n) (Fin n) ℝ :=
    c₁ • ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) -
      c₂ • ((rankOneProjOfUnitVec y hy).1 : Matrix (Fin n) (Fin n) ℝ)
  have hP_mv : ∀ (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (w : Fin n → ℝ),
      ((rankOneProjOfUnitVec u hu).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w =
        (u.ofLp ⬝ᵥ w) • u.ofLp := fun u hu w ↦ by
    ext i
    simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hMx : M *ᵥ (x.ofLp - d • y.ofLp) = (c₁ * (1 - d ^ 2)) • x.ofLp := by
    dsimp only [M]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hP_mv x hx, hP_mv y hy,
      dotProduct_sub, dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hxx, hyy, show y.ofLp ⬝ᵥ x.ofLp = d from dotProduct_comm _ _]
    change c₁ • ((1 - d * d) • x.ofLp) - c₂ • ((d - d * 1) • y.ofLp) =
      (c₁ * (1 - d ^ 2)) • x.ofLp
    rw [show d - d * 1 = 0 by ring, zero_smul, smul_zero, sub_zero, smul_smul,
      show c₁ * (1 - d * d) = c₁ * (1 - d ^ 2) by ring]
  have hMy : M *ᵥ (y.ofLp - d • x.ofLp) = (-c₂ * (1 - d ^ 2)) • y.ofLp := by
    dsimp only [M]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hP_mv x hx, hP_mv y hy,
      dotProduct_sub, dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hxx, hyy, show y.ofLp ⬝ᵥ x.ofLp = d from dotProduct_comm _ _]
    change c₁ • ((d - d * 1) • x.ofLp) - c₂ • ((1 - d * d) • y.ofLp) =
      (-c₂ * (1 - d ^ 2)) • y.ofLp
    rw [show d - d * 1 = 0 by ring, zero_smul, smul_zero, zero_sub, smul_smul, ← neg_smul,
      show -(c₂ * (1 - d * d)) = -c₂ * (1 - d ^ 2) by ring]
  have hx_range : x.ofLp ∈ LinearMap.range M.mulVecLin := by
    refine ⟨(c₁ * (1 - d ^ 2))⁻¹ • (x.ofLp - d • y.ofLp), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hMx, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero hc₁ hd_sq_ne), one_smul]
  have hy_range : y.ofLp ∈ LinearMap.range M.mulVecLin := by
    refine ⟨(-c₂ * (1 - d ^ 2))⁻¹ • (y.ofLp - d • x.ofLp), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hMy, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hc₂) hd_sq_ne), one_smul]
  have hspan_le : Submodule.span ℝ ({x.ofLp, y.ofLp} : Set (Fin n → ℝ)) ≤
      LinearMap.range M.mulVecLin := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl) <;> assumption
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ by
    have : x = 0 := PiLp.ext fun i ↦ congr_fun h0 i
    rw [this, norm_zero] at hx; norm_num at hx
  have hy_ne : y.ofLp ≠ 0 := fun h0 ↦ by
    have : y = 0 := PiLp.ext fun i ↦ congr_fun h0 i
    rw [this, norm_zero] at hy; norm_num at hy
  have hy_not_mem : y.ofLp ∉ Submodule.span ℝ ({x.ofLp} : Set (Fin n → ℝ)) := by
    intro hmem
    obtain ⟨r, hr_eq⟩ := Submodule.mem_span_singleton.mp hmem
    have hdot : r = d := by
      have := congr_arg (fun z : Fin n → ℝ ↦ x.ofLp ⬝ᵥ z) hr_eq
      rw [dotProduct_smul, smul_eq_mul, hxx, mul_one] at this
      exact this
    have hr_sq : r ^ 2 = 1 := by
      have h1 : y.ofLp ⬝ᵥ y.ofLp = 1 := hyy
      rw [← hr_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hxx, mul_one] at h1
      nlinarith
    rw [hdot] at hr_sq
    exact hd_sq_ne (by linarith)
  have hdisj : Submodule.span ℝ ({x.ofLp} : Set (Fin n → ℝ)) ⊓
      Submodule.span ℝ ({y.ofLp} : Set (Fin n → ℝ)) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hzx, hzy⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hzx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hzy
    by_cases hb0 : b = 0
    · rw [← hb, hb0, zero_smul, Submodule.mem_bot]
    · exfalso
      apply hy_not_mem
      rw [Submodule.mem_span_singleton]
      refine ⟨b⁻¹ * a, ?_⟩
      rw [mul_smul, ha, ← hb, smul_smul, inv_mul_cancel₀ hb0, one_smul]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ ({x.ofLp} : Set (Fin n → ℝ)))
    (Submodule.span ℝ ({y.ofLp} : Set (Fin n → ℝ)))
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hx_ne,
    finrank_span_singleton hy_ne] at hsup
  have hfin2 : Module.finrank ℝ (Submodule.span ℝ ({x.ofLp, y.ofLp} : Set (Fin n → ℝ))) = 2 := by
    rw [Set.pair_comm, Submodule.span_insert, sup_comm]
    exact hsup
  have hle2 : 2 ≤ M.rank := by
    rw [← hfin2]
    exact Submodule.finrank_mono hspan_le
  change M.rank = 1 at hr
  omega

private noncomputable def psiTraceDiff {n : ℕ} (A X : SymmetricMatrix n) (P : RankOneProj n)
    (t : ℝ) : ℝ :=
  (psiMat A ((X : Matrix (Fin n) (Fin n) ℝ) + t • P.1) - psiMat A X).trace

private lemma psiTraceDiff_zero {n : ℕ} (A X : SymmetricMatrix n) (P : RankOneProj n) :
    psiTraceDiff A X P 0 = 0 := by
  simp [psiTraceDiff]

private lemma continuousOn_psiTraceDiff {n : ℕ} (A X : SymmetricMatrix n) (P : RankOneProj n)
    {I : Set ℝ} (hI : ∀ t ∈ I, X + t • P.1 ∈ domainW A) :
    ContinuousOn (psiTraceDiff A X P) I := by
  intro t ht
  have hcont_arg : ContinuousAt
      (fun s : ℝ ↦ ((X : Matrix (Fin n) (Fin n) ℝ) + s • P.1) * A + 1) t :=
    (((continuous_const.add (continuous_id.smul continuous_const)).mul continuous_const).add
      continuous_const).continuousAt
  have hdet : (((X : Matrix (Fin n) (Fin n) ℝ) + t • P.1) * A + 1).det ≠ 0 := by
    have hW := hI t ht
    rw [mem_domainW_iff] at hW
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hW).ne_zero
  have hcont_inv := ContinuousAt.matrix_inv hcont_arg hdet
  have hcont_psi : ContinuousAt (fun s : ℝ ↦ psiMat A ((X : Matrix (Fin n) (Fin n) ℝ) + s • P.1))
      t := by
    simp only [psiMat_def]
    exact hcont_inv.mul (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  exact ((Continuous.matrix_trace (continuous_id.sub continuous_const)).continuousAt.comp
    hcont_psi).continuousWithinAt

private lemma convex_strictMonoOn_of_injOn {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) (hf_cont : ContinuousOn f I) (hf0 : f 0 = 0)
    (hf_inj : Set.InjOn f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (ht₀_pos : 0 < t₀)
    (hft₀_pos : 0 < f t₀) :
    (∀ t ∈ I, 0 < t → 0 < f t) ∧ StrictMonoOn f (I ∩ Set.Ici 0) := by
  have hpos : ∀ t ∈ I, 0 < t → 0 < f t := by
    intro t ht ht_pos
    by_contra hle
    push Not at hle
    have hne0 : f t ≠ 0 := fun h0_eq ↦ ht_pos.ne' (hf_inj ht h0 (h0_eq.trans hf0.symm))
    have hlt0 : f t < 0 := lt_of_le_of_ne hle hne0
    have hmem : (0 : ℝ) ∈ Set.Icc (f t) (f t₀) := ⟨hlt0.le, hft₀_pos.le⟩
    have hsub : Set.uIcc t t₀ ⊆ I := hI.ordConnected.uIcc_subset ht ht₀
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_uIcc (hf_cont.mono hsub)
      (Set.Icc_subset_uIcc hmem)
    have hu_pos : 0 < u := lt_of_lt_of_le (lt_min ht_pos ht₀_pos) hu_mem.1
    exact hu_pos.ne' (hf_inj (hsub hu_mem) h0 (hu_eq.trans hf0.symm))
  refine ⟨hpos, fun a ha b hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha.2 with rfl | ha_pos
  · rw [hf0]; exact hpos b hb.1 hab
  · have hfb_pos : 0 < f b := hpos b hb.1 (ha_pos.trans hab)
    by_contra hle
    push Not at hle
    have hne : f b ≠ f a := fun heq ↦ hab.ne (hf_inj ha.1 hb.1 heq.symm)
    have hlt : f b < f a := lt_of_le_of_ne hle hne
    have hsub : Set.Icc (0 : ℝ) a ⊆ I := hI.ordConnected.out h0 ha.1
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc ha_pos.le (hf_cont.mono hsub)
      ⟨hf0.symm ▸ hfb_pos.le, hlt.le⟩
    have hu_ne : u ≠ b := (lt_of_le_of_lt hu_mem.2 hab).ne
    exact hu_ne (hf_inj (hsub hu_mem) hb.1 hu_eq)

private lemma exists_ball_add_smul_proj_mem_domainU {n : ℕ} (A : SymmetricMatrix n)
    {X : SymmetricMatrix n} (hX : X ∈ domainU A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : RankOneProj n) (t : ℝ), |t| < δ → X + t • P.1 ∈ domainU A := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_domainU A) X hX
  refine ⟨δ, hδ_pos, fun P t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  have hnormP : ‖(P.1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    have h := norm_le_trace_of_nonneg P.2.nonneg
    rwa [trace_rankOneProj] at h
  have hdiff : ((X + t • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      (X : Matrix (Fin n) (Fin n) ℝ) = t • (P.1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  nlinarith [abs_nonneg t]

private lemma line_mem_domainU_rank_one_data {n : ℕ} (A : SymmetricMatrix n)
    {X : SymmetricMatrix n} (hX : X ∈ domainU A) (P : RankOneProj n)
    {t : ℝ} (ht_ne : t ≠ 0) (ht_mem : X + t • P.1 ∈ domainU A) :
    psiTraceDiff A X P t ≠ 0 ∧
      ∃ Q : RankOneProj n,
        psiSymm A ⟨X + t • P.1, domainU_subset_domainW A ht_mem⟩ -
          psiSymm A ⟨X, domainU_subset_domainW A hX⟩ =
          psiTraceDiff A X P t • Q.1 := by
  have hdiff_rank : ((psiSymm A ⟨X + t • P.1, domainU_subset_domainW A ht_mem⟩ -
      psiSymm A ⟨X, domainU_subset_domainW A hX⟩ : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ).rank = 1 := by
    rw [coe_sub_symm, coe_psiSymm, coe_psiSymm,
      rank_psiMat_sub_eq A (domainU_subset_domainW A hX) (domainU_subset_domainW A ht_mem)]
    have hsub : ((X + t • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
        (X : Matrix (Fin n) (Fin n) ℝ) = t • (P.1 : Matrix (Fin n) (Fin n) ℝ) := by
      simp
    rw [hsub, rank_smul_eq ht_ne, P.2.2]
  have htr_eq : ((psiSymm A ⟨X + t • P.1, domainU_subset_domainW A ht_mem⟩ -
      psiSymm A ⟨X, domainU_subset_domainW A hX⟩ : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ).trace = psiTraceDiff A X P t := by
    simp [psiTraceDiff]
  obtain ⟨hc0, Q, hQ⟩ := rank_one_symm_eq_smul_proj hdiff_rank
  rw [htr_eq] at hc0 hQ
  exact ⟨hc0, Q, hQ⟩

private lemma proj_eq_of_line_pair {n : ℕ} (A : SymmetricMatrix n) {X : SymmetricMatrix n}
    (hX : X ∈ domainU A) (P : RankOneProj n) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht₁_mem : X + t₁ • P.1 ∈ domainU A) (ht₂_mem : X + t₂ • P.1 ∈ domainU A)
    {Q₁ Q₂ : RankOneProj n}
    (h₁ : psiSymm A ⟨X + t₁ • P.1, domainU_subset_domainW A ht₁_mem⟩ -
      psiSymm A ⟨X, domainU_subset_domainW A hX⟩ = psiTraceDiff A X P t₁ • Q₁.1)
    (h₂ : psiSymm A ⟨X + t₂ • P.1, domainU_subset_domainW A ht₂_mem⟩ -
      psiSymm A ⟨X, domainU_subset_domainW A hX⟩ = psiTraceDiff A X P t₂ • Q₂.1) :
    Q₁ = Q₂ := by
  by_cases heq : t₁ = t₂
  · subst heq
    have hc0 := (line_mem_domainU_rank_one_data A hX P ht₁ ht₁_mem).1
    exact (eq_of_smul_proj_eq hc0 (h₁.symm.trans h₂)).2
  · have hc₁ := (line_mem_domainU_rank_one_data A hX P ht₁ ht₁_mem).1
    have hc₂ := (line_mem_domainU_rank_one_data A hX P ht₂ ht₂_mem).1
    have hdiff_rank : (psiTraceDiff A X P t₁ • (Q₁.1 : Matrix (Fin n) (Fin n) ℝ) -
        psiTraceDiff A X P t₂ • Q₂.1).rank = 1 := by
      have hsub_mat : psiTraceDiff A X P t₁ • (Q₁.1 : Matrix (Fin n) (Fin n) ℝ) -
          psiTraceDiff A X P t₂ • Q₂.1 =
          psiMat A ((X + t₁ • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
            psiMat A ((X + t₂ • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) := by
        have hm₁ := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ)) h₁
        have hm₂ := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ)) h₂
        rw [coe_sub_symm, coe_smul_symm, coe_psiSymm, coe_psiSymm] at hm₁ hm₂
        rw [← hm₁, ← hm₂]
        abel
      rw [hsub_mat, rank_psiMat_sub_eq A (domainU_subset_domainW A ht₂_mem)
        (domainU_subset_domainW A ht₁_mem)]
      have hsub : ((X + t₁ • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
          ((X + t₂ • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
          (t₁ - t₂) • (P.1 : Matrix (Fin n) (Fin n) ℝ) := by
        simp [sub_smul]
      rw [hsub, rank_smul_eq (sub_ne_zero.mpr heq), P.2.2]
    exact eq_of_rank_smul_sub_smul_eq_one hc₁ hc₂ hdiff_rank

private noncomputable def tauProj {n : ℕ} (A X : SymmetricMatrix n) (hX : X ∈ domainU A)
    (P : RankOneProj n) : RankOneProj n :=
  let h := exists_ball_add_smul_proj_mem_domainU A hX
  let δ := Classical.choose h
  let hδ := Classical.choose_spec h
  Classical.choose
    (line_mem_domainU_rank_one_data A hX P (half_pos hδ.1).ne'
      (hδ.2 P (δ / 2) (by rw [abs_of_pos (half_pos hδ.1)]; linarith [hδ.1]))).2

private lemma tauProj_spec_interval {n : ℕ} (A X : SymmetricMatrix n) (hX : X ∈ domainU A)
    (P : RankOneProj n) {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hI_mem : ∀ t ∈ I, X + t • P.1 ∈ domainU A) {t : ℝ} (ht : t ∈ I) :
    psiSymm A ⟨X + t • P.1, domainU_subset_domainW A (hI_mem t ht)⟩ -
      psiSymm A ⟨X, domainU_subset_domainW A hX⟩ =
      psiTraceDiff A X P t • (tauProj A X hX P).1 := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [psiTraceDiff_zero]
  · let h := exists_ball_add_smul_proj_mem_domainU A hX
    let δ := Classical.choose h
    let hδ := Classical.choose_spec h
    have hδ_pos : 0 < δ := hδ.1
    have ht₀_mem : X + (δ / 2) • P.1 ∈ domainU A :=
      hδ.2 P (δ / 2) (by rw [abs_of_pos (half_pos hδ_pos)]; linarith)
    have hQ₀ : psiSymm A ⟨X + (δ / 2) • P.1, domainU_subset_domainW A ht₀_mem⟩ -
        psiSymm A ⟨X, domainU_subset_domainW A hX⟩ =
        psiTraceDiff A X P (δ / 2) • (tauProj A X hX P).1 :=
      Classical.choose_spec
        (line_mem_domainU_rank_one_data A hX P (half_pos hδ_pos).ne' ht₀_mem).2
    let c : ℝ := min 1 (δ / (2 * |t|))
    have hc_pos : 0 < c := lt_min zero_lt_one (div_pos hδ_pos (by positivity [abs_pos.mpr ht0]))
    have hc_le : c ≤ 1 := min_le_left _ _
    let u : ℝ := c * t
    have hu_mem_I : u ∈ I := by
      have hseg : c • t + (1 - c) • (0 : ℝ) = u := by simp [u]
      rw [← hseg]
      exact hI.add_smul_sub_mem h0 ht ⟨hc_pos.le, hc_le⟩
        |> fun h' ↦ by simpa [u] using h'
    have hu0 : u ≠ 0 := mul_ne_zero hc_pos.ne' ht0
    have hu_abs : |u| < δ := by
      rw [abs_mul, abs_of_pos hc_pos]
      have hle : c * |t| ≤ δ / 2 := by
        calc c * |t| ≤ (δ / (2 * |t|)) * |t| := mul_le_mul_of_nonneg_right (min_le_right _ _)
              (abs_nonneg t)
          _ = δ / 2 := by field_simp [abs_pos.mpr ht0]
      linarith
    have hu_mem_U : X + u • P.1 ∈ domainU A := hδ.2 P u hu_abs
    obtain ⟨_, Qt, hQt⟩ := line_mem_domainU_rank_one_data A hX P ht0 (hI_mem t ht)
    obtain ⟨_, Qu, hQu⟩ := line_mem_domainU_rank_one_data A hX P hu0 hu_mem_U
    have hQt_Qu : Qt = Qu := proj_eq_of_line_pair A hX P ht0 hu0 (hI_mem t ht) hu_mem_U hQt hQu
    have hQu_Q₀ : Qu = tauProj A X hX P :=
      proj_eq_of_line_pair A hX P hu0 (half_pos hδ_pos).ne' hu_mem_U ht₀_mem hQu hQ₀
    rw [hQt, hQt_Qu, hQu_Q₀]

private lemma psiTraceDiff_injOn {n : ℕ} (A X : SymmetricMatrix n) (hX : X ∈ domainU A)
    (P : RankOneProj n) {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hI_mem : ∀ t ∈ I, X + t • P.1 ∈ domainU A) :
    Set.InjOn (psiTraceDiff A X P) I := by
  intro t₁ ht₁ t₂ ht₂ heq
  by_contra hne
  have h1 := tauProj_spec_interval A X hX P hI h0 hI_mem ht₁
  have h2 := tauProj_spec_interval A X hX P hI h0 hI_mem ht₂
  have hsub : psiSymm A ⟨X + t₁ • P.1, domainU_subset_domainW A (hI_mem t₁ ht₁)⟩ -
      psiSymm A ⟨X + t₂ • P.1, domainU_subset_domainW A (hI_mem t₂ ht₂)⟩ = 0 := by
    have h' : (psiSymm A ⟨X + t₁ • P.1, domainU_subset_domainW A (hI_mem t₁ ht₁)⟩ -
        psiSymm A ⟨X, domainU_subset_domainW A hX⟩) -
        (psiSymm A ⟨X + t₂ • P.1, domainU_subset_domainW A (hI_mem t₂ ht₂)⟩ -
          psiSymm A ⟨X, domainU_subset_domainW A hX⟩) = 0 := by
      rw [h1, h2, heq, sub_self]
    simpa only [sub_sub_sub_cancel_right] using h'
  have hr := rank_psiMat_sub_eq A (domainU_subset_domainW A (hI_mem t₂ ht₂))
    (domainU_subset_domainW A (hI_mem t₁ ht₁))
  have hlhs : psiMat A ((X + t₁ • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      psiMat A ((X + t₂ • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    have hm := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ)) hsub
    rw [coe_sub_symm, coe_psiSymm, coe_psiSymm] at hm
    exact hm
  have hrhs : ((X + t₁ • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      ((X + t₂ • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      (t₁ - t₂) • (P.1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [sub_smul]
  rw [hlhs, hrhs, Matrix.rank_zero, rank_smul_eq (sub_ne_zero.mpr hne), P.2.2] at hr
  omega

private lemma tauProj_inv {n : ℕ} (A X : SymmetricMatrix n) (hX : X ∈ domainU A)
    (P : RankOneProj n) :
    tauProj (-A) (psiSymm A ⟨X, domainU_subset_domainW A hX⟩) (psiSymm_mem_domainU_neg A hX)
      (tauProj A X hX P) = P := by
  let X' := psiSymm A ⟨X, domainU_subset_domainW A hX⟩
  have hX' : X' ∈ domainU (-A) := psiSymm_mem_domainU_neg A hX
  let Q := tauProj A X hX P
  let hA := exists_ball_add_smul_proj_mem_domainU A hX
  let δA := Classical.choose hA
  have hδA := Classical.choose_spec hA
  let hnegA := exists_ball_add_smul_proj_mem_domainU (-A) hX'
  let δnegA := Classical.choose hnegA
  have hδnegA := Classical.choose_spec hnegA
  let t₁ : ℝ := δA / 2
  have ht₁_pos : 0 < t₁ := half_pos hδA.1
  have hI_A : ∀ t ∈ Set.Icc (0 : ℝ) t₁, X + t • P.1 ∈ domainU A := fun t ht ↦
    hδA.2 P t (by rw [abs_of_nonneg ht.1]; dsimp only [t₁] at ht; linarith [ht.2, hδA.1])
  have hs₁_ne : psiTraceDiff A X P t₁ ≠ 0 :=
    (line_mem_domainU_rank_one_data A hX P ht₁_pos.ne' (hI_A t₁ ⟨ht₁_pos.le, le_rfl⟩)).1
  have hf_cont : ContinuousOn (psiTraceDiff A X P) (Set.Icc 0 t₁) :=
    continuousOn_psiTraceDiff A X P fun t ht ↦ domainU_subset_domainW A (hI_A t ht)
  let r : ℝ := if 0 < psiTraceDiff A X P t₁
    then min (psiTraceDiff A X P t₁ / 2) (δnegA / 2)
    else max (psiTraceDiff A X P t₁ / 2) (-(δnegA / 2))
  have hr_ne : r ≠ 0 := by
    dsimp only [r]
    split_ifs with hs
    · exact ne_of_gt (lt_min (half_pos hs) (half_pos hδnegA.1))
    · have hs_lt : psiTraceDiff A X P t₁ < 0 := lt_of_le_of_ne (not_lt.mp hs) hs₁_ne
      exact ne_of_lt (max_lt (by linarith) (by linarith [hδnegA.1]))
  have hr_abs : |r| < δnegA := by
    dsimp only [r]
    split_ifs with hs
    · have hpos : 0 < min (psiTraceDiff A X P t₁ / 2) (δnegA / 2) :=
        lt_min (half_pos hs) (half_pos hδnegA.1)
      rw [abs_of_pos hpos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδnegA.1)
    · have hs_lt : psiTraceDiff A X P t₁ < 0 := lt_of_le_of_ne (not_lt.mp hs) hs₁_ne
      have hneg : max (psiTraceDiff A X P t₁ / 2) (-(δnegA / 2)) < 0 :=
        max_lt (by linarith) (by linarith [hδnegA.1])
      rw [abs_of_neg hneg]
      have h1 : -(δnegA / 2) ≤ max (psiTraceDiff A X P t₁ / 2) (-(δnegA / 2)) := le_max_right _ _
      linarith [hδnegA.1]
  have hr_mem : r ∈ Set.uIcc (psiTraceDiff A X P 0) (psiTraceDiff A X P t₁) := by
    rw [psiTraceDiff_zero]
    dsimp only [r]
    split_ifs with hs
    · exact Set.Icc_subset_uIcc
        ⟨(lt_min (half_pos hs) (half_pos hδnegA.1)).le, (min_le_left _ _).trans (by linarith)⟩
    · have hs_lt : psiTraceDiff A X P t₁ < 0 := lt_of_le_of_ne (not_lt.mp hs) hs₁_ne
      exact Set.Icc_subset_uIcc'
        ⟨(by linarith : psiTraceDiff A X P t₁ ≤ psiTraceDiff A X P t₁ / 2).trans (le_max_left _ _),
          (max_lt (by linarith) (by linarith [hδnegA.1])).le⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_uIcc
    (hf_cont.mono (by rw [Set.uIcc_of_le ht₁_pos.le])) hr_mem
  rw [Set.uIcc_of_le ht₁_pos.le] at hu_mem
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, psiTraceDiff_zero] at hu_eq
    exact hr_ne hu_eq.symm
  have hQ_eq := tauProj_spec_interval A X hX P (convex_Icc 0 t₁)
    ⟨le_rfl, ht₁_pos.le⟩ hI_A hu_mem
  rw [hu_eq] at hQ_eq
  have hX'_add : X' + r • Q.1 =
      psiSymm A ⟨X + u • P.1, domainU_subset_domainW A (hI_A u hu_mem)⟩ := by
    have h1 := eq_add_of_sub_eq hQ_eq
    simpa [X', Q, add_comm] using h1.symm
  have hI_negA : ∀ s ∈ Set.Ioo (-δnegA) δnegA, X' + s • Q.1 ∈ domainU (-A) := fun s hs ↦
    hδnegA.2 Q s (abs_lt.mpr hs)
  have hr_Ioo : r ∈ Set.Ioo (-δnegA) δnegA := abs_lt.mp hr_abs
  have hQ'_eq := tauProj_spec_interval (-A) X' hX' Q (convex_Ioo (-δnegA) δnegA)
    ⟨neg_lt_zero.mpr hδnegA.1, hδnegA.1⟩ hI_negA hr_Ioo
  have h1 : psiSymm (-A) ⟨X' + r • Q.1, domainU_subset_domainW (-A) (hI_negA r hr_Ioo)⟩ =
      X + u • P.1 := by
    have hsub : (⟨X' + r • Q.1, domainU_subset_domainW (-A) (hI_negA r hr_Ioo)⟩ : domainW (-A)) =
        ⟨psiSymm A ⟨X + u • P.1, domainU_subset_domainW A (hI_A u hu_mem)⟩,
          psiSymm_mem_domainW_neg A (domainU_subset_domainW A (hI_A u hu_mem))⟩ :=
      Subtype.ext hX'_add
    rw [hsub]
    exact psiSymm_neg_psiSymm A (domainU_subset_domainW A (hI_A u hu_mem))
  have h2 : psiSymm (-A) ⟨X', domainU_subset_domainW (-A) hX'⟩ = X :=
    psiSymm_neg_psiSymm A (domainU_subset_domainW A hX)
  rw [h1, h2, add_sub_cancel_left] at hQ'_eq
  exact (eq_of_smul_proj_eq hu0 hQ'_eq).2.symm

private lemma tauProj_congr {n : ℕ} {A₁ A₂ X₁ X₂ : SymmetricMatrix n}
    (hA : A₁ = A₂) (hX : X₁ = X₂) (h₁ : X₁ ∈ domainU A₁) (h₂ : X₂ ∈ domainU A₂)
    (P : RankOneProj n) :
    tauProj A₁ X₁ h₁ P = tauProj A₂ X₂ h₂ P := by
  subst hA; subst hX; rfl

private lemma tauProj_bijective {n : ℕ} (A X : SymmetricMatrix n) (hX : X ∈ domainU A) :
    Function.Bijective (tauProj A X hX) := by
  let X' := psiSymm A ⟨X, domainU_subset_domainW A hX⟩
  have hX' : X' ∈ domainU (-A) := psiSymm_mem_domainU_neg A hX
  refine ⟨fun P₁ P₂ hP ↦ ?_, fun Q ↦ ?_⟩
  · have h1 := tauProj_inv A X hX P₁
    have h2 := tauProj_inv A X hX P₂
    rw [hP] at h1
    exact h1.symm.trans h2
  · refine ⟨tauProj (-A) X' hX' Q, ?_⟩
    have hinv := tauProj_inv (-A) X' hX' Q
    have hcongr := tauProj_congr (neg_neg A)
      (psiSymm_neg_psiSymm A (domainU_subset_domainW A hX))
      (psiSymm_mem_domainU_neg (-A) hX') hX (tauProj (-A) X' hX' Q)
    exact hcongr.symm.trans hinv

private lemma continuous_psiTraceDiff_proj {n : ℕ} (A X : SymmetricMatrix n)
    {t : ℝ} (ht_mem : ∀ P : RankOneProj n, X + t • P.1 ∈ domainU A) :
    Continuous (fun P : RankOneProj n ↦ psiTraceDiff A X P t) := by
  rw [continuous_iff_continuousAt]
  intro P
  have hcont_P : Continuous (fun Q : RankOneProj n ↦ (Q.1 : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hcont_add : Continuous (fun Q : RankOneProj n ↦
      (X : Matrix (Fin n) (Fin n) ℝ) + t • (Q.1 : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_const.add (hcont_P.const_smul t)
  have hcont_arg : ContinuousAt (fun Q : RankOneProj n ↦
      ((X : Matrix (Fin n) (Fin n) ℝ) + t • Q.1) * A + 1) P :=
    ((hcont_add.mul continuous_const).add continuous_const).continuousAt
  have hdet : (((X : Matrix (Fin n) (Fin n) ℝ) + t • P.1) * A + 1).det ≠ 0 := by
    have hW := domainU_subset_domainW A (ht_mem P)
    rw [mem_domainW_iff] at hW
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hW).ne_zero
  have hcont_inv := ContinuousAt.matrix_inv hcont_arg hdet
  have hcont_psi : ContinuousAt (fun Q : RankOneProj n ↦
      psiMat A ((X : Matrix (Fin n) (Fin n) ℝ) + t • Q.1)) P := by
    simp only [psiMat_def]
    exact hcont_inv.mul hcont_add.continuousAt
  exact (Continuous.matrix_trace (continuous_id.sub continuous_const)).continuousAt.comp
    hcont_psi

private lemma isClosed_le_symm {n : ℕ} (C : SymmetricMatrix n) :
    IsClosed {Z : SymmetricMatrix n | C ≤ Z} := by
  have heq : {Z : SymmetricMatrix n | C ≤ Z} =
      ⋂ v : Fin n → ℝ, {Z : SymmetricMatrix n |
        0 ≤ v ⬝ᵥ ((Z : Matrix (Fin n) (Fin n) ℝ) - (C : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, symm_le_iff]
    constructor
    · intro hP v
      simpa using hP.dotProduct_mulVec_nonneg v
    · intro hv
      exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((symm_isHermitian Z).sub (symm_isHermitian C)) fun v ↦ by simpa using hv v
  rw [heq]
  refine isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
  have hcont_mat : Continuous (fun Z : SymmetricMatrix n ↦
      ((Z : Matrix (Fin n) (Fin n) ℝ) - (C : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) :=
    ((continuous_subtype_val.sub continuous_const).matrix_mulVec continuous_const)
  exact continuous_const.dotProduct hcont_mat

private lemma strictlyLoewnerLT_zero_of_nonneg_of_rank_eq {n : ℕ} {M : SymmetricMatrix n}
    (hM : 0 ≤ M) (hr : (M : Matrix (Fin n) (Fin n) ℝ).rank = n) :
    StrictlyLoewnerLT 0 M := by
  rw [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero]
  have hpsd : (M : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using symm_le_iff.mp hM
  exact hpsd.posDef_iff_isUnit.mpr (isUnit_iff_rank_eq.mpr hr)

private lemma strictOrder_on_Icc_of_sign {n : ℕ} (_hn : 1 ≤ n) (A : SymmetricMatrix n)
    {X Y : SymmetricMatrix n} (hX : X ∈ domainU A) (hY : Y ∈ domainU A)
    (hXY : StrictlyLoewnerLT X Y)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_mem : ∀ (P : RankOneProj n) (t : ℝ), |t| < δ → X + t • P.1 ∈ domainU A)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hsign : ∀ P : RankOneProj n, 0 < s * psiTraceDiff A X P (δ / 2)) :
    ∀ Z W : SymmetricMatrix n, ∀ (_hZ : Z ∈ Set.Icc X Y) (_hW : W ∈ Set.Icc X Y),
      StrictlyLoewnerLT Z W →
      StrictlyLoewnerLT (s • psiSymm A ⟨X, domainU_subset_domainW A hX⟩)
        (s • psiSymm A ⟨Y, domainU_subset_domainW A hY⟩) ∧
        StrictlyLoewnerLT
          (s • psiSymm A ⟨Z, domainU_subset_domainW A (lemma_uzivee A hX hY _hZ)⟩)
          (s • psiSymm A ⟨W, domainU_subset_domainW A (lemma_uzivee A hX hY _hW)⟩) := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let φ : ∀ Z : SymmetricMatrix n, Z ∈ domainU A → SymmetricMatrix n :=
    fun Z hZ ↦ s • psiSymm A ⟨Z, domainU_subset_domainW A hZ⟩
  let f : RankOneProj n → ℝ → ℝ := fun P t ↦ s * psiTraceDiff A X P t
  have hray_mem : ∀ (P : RankOneProj n) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) (alpha X P Y) →
      X + t • P.1 ∈ Set.Icc X Y := fun P {t} ht ↦ by
    refine ⟨?_, (le_alpha_iff P hXY.le t).mp ht.2⟩
    rw [symm_le_iff, coe_add_symm, coe_smul_symm, add_sub_cancel_left]
    exact P.2.posSemidef.smul ht.1
  have hray_U : ∀ (P : RankOneProj n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) (alpha X P Y) →
      X + t • P.1 ∈ domainU A := fun P t ht ↦ lemma_uzivee A hX hY (hray_mem P ht)
  have hf_props : ∀ P : RankOneProj n,
      (∀ t ∈ Set.Icc (0 : ℝ) (alpha X P Y), 0 < t → 0 < f P t) ∧
      StrictMonoOn (f P) (Set.Icc (0 : ℝ) (alpha X P Y)) ∧
      (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (alpha X P Y)),
        φ (X + t • P.1) (hray_U P t ht) - φ X hX = f P t • (tauProj A X hX P).1) := by
    intro P
    let I₁ : Set ℝ := Set.Icc 0 (δ / 2)
    have hI₁_U : ∀ t ∈ I₁, X + t • P.1 ∈ domainU A := fun t ht ↦
      hδ_mem P t (by rw [abs_of_nonneg ht.1]; linarith [ht.2, hδ_pos])
    have hcont₁ : ContinuousOn (f P) I₁ :=
      continuous_const.continuousOn.mul (continuousOn_psiTraceDiff A X P fun t ht ↦
        domainU_subset_domainW A (hI₁_U t ht))
    have hI₁_pos : ∀ t ∈ I₁, 0 < t → 0 < f P t :=
      (convex_strictMonoOn_of_injOn (f := f P) (convex_Icc 0 (δ / 2))
        ⟨le_rfl, (half_pos hδ_pos).le⟩ hcont₁
        (by dsimp only [f]; simp [psiTraceDiff_zero])
        (fun a ha b hb hab ↦ psiTraceDiff_injOn A X hX P (convex_Icc _ _)
          ⟨le_rfl, (half_pos hδ_pos).le⟩ hI₁_U ha hb (mul_left_cancel₀ hs_ne hab))
        ⟨(half_pos hδ_pos).le, le_rfl⟩ (half_pos hδ_pos) (hsign P)).1
    let tmax : ℝ := alpha X P Y
    have htmax_pos : 0 < tmax := (alpha_eq_inv_trace_of_strictlyLoewnerLT hXY P).2
    let I₂ : Set ℝ := Set.Icc 0 tmax
    let t₁ : ℝ := min tmax (δ / 2)
    have ht₁_pos : 0 < t₁ := lt_min htmax_pos (half_pos hδ_pos)
    have ht₁_I₁ : t₁ ∈ I₁ := ⟨ht₁_pos.le, min_le_right _ _⟩
    have ht₁_I₂ : t₁ ∈ I₂ := ⟨ht₁_pos.le, min_le_left _ _⟩
    have hcont₂ : ContinuousOn (f P) I₂ :=
      continuous_const.continuousOn.mul (continuousOn_psiTraceDiff A X P fun t ht ↦
        domainU_subset_domainW A (hray_U P t ht))
    have hI₂_mono := convex_strictMonoOn_of_injOn (f := f P) (convex_Icc 0 tmax)
      ⟨le_rfl, htmax_pos.le⟩ hcont₂ (by dsimp only [f]; simp [psiTraceDiff_zero])
      (fun a ha b hb hab ↦ psiTraceDiff_injOn A X hX P (convex_Icc _ _)
        ⟨le_rfl, htmax_pos.le⟩ (hray_U P) ha hb (mul_left_cancel₀ hs_ne hab))
      ht₁_I₂ ht₁_pos (hI₁_pos t₁ ht₁_I₁ ht₁_pos)
    refine ⟨hI₂_mono.1, ?_, fun t ht ↦ ?_⟩
    · have hinter : Set.Icc 0 tmax ∩ Set.Ici (0 : ℝ) = Set.Icc 0 (alpha X P Y) :=
        Set.inter_eq_left.mpr fun t ht ↦ ht.1
      exact hinter ▸ hI₂_mono.2
    · have hspec := tauProj_spec_interval A X hX P (convex_Icc 0 tmax)
        ⟨le_rfl, htmax_pos.le⟩ (hray_U P) ht
      calc φ (X + t • P.1) (hray_U P t ht) - φ X hX
        _ = s • (psiSymm A ⟨X + t • P.1, domainU_subset_domainW A (hray_U P t ht)⟩ -
              psiSymm A ⟨X, domainU_subset_domainW A hX⟩) := by simp only [φ, smul_sub]
        _ = f P t • (tauProj A X hX P).1 := by rw [hspec, smul_smul]
  have hStepA : ∀ {Z : SymmetricMatrix n} (hZ : Z ∈ Set.Icc X Y), StrictlyLoewnerLT X Z →
      StrictlyLoewnerLT (φ X hX) (φ Z (lemma_uzivee A hX hY hZ)) ∧
      ∀ P : RankOneProj n,
        alpha (φ X hX) (tauProj A X hX P) (φ Z (lemma_uzivee A hX hY hZ)) =
          f P (alpha X P Z) := by
    intro Z hZ hXZ
    have hZ_U : Z ∈ domainU A := lemma_uzivee A hX hY hZ
    have hrank_eq : ∀ (P : RankOneProj n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (alpha X P Y)),
        (((φ Z hZ_U : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
          ((φ X hX : Matrix (Fin n) (Fin n) ℝ) + f P t • (tauProj A X hX P).1)).rank =
          ((Z : Matrix (Fin n) (Fin n) ℝ) - ((X : Matrix (Fin n) (Fin n) ℝ) + t • P.1)).rank := by
      intro P t ht
      have hsum : (φ X hX : Matrix (Fin n) (Fin n) ℝ) + f P t • (tauProj A X hX P).1 =
          (φ (X + t • P.1) (hray_U P t ht) : SymmetricMatrix n) := by
        rw [← coe_smul_symm, ← coe_add_symm, ← (hf_props P).2.2 t ht, add_sub_cancel]
      rw [hsum]
      have hmat : ((φ Z hZ_U : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
          (φ (X + t • P.1) (hray_U P t ht) : SymmetricMatrix n) =
          s • (psiMat A Z - psiMat A ((X + t • P.1 : SymmetricMatrix n) :
            Matrix (Fin n) (Fin n) ℝ)) := by
        simp only [φ, coe_smul_symm, coe_psiSymm, smul_sub]
      rw [hmat, rank_smul_eq hs_ne, rank_psiMat_sub_eq A
        (domainU_subset_domainW A (hray_U P t ht)) (domainU_subset_domainW A hZ_U),
        coe_add_symm, coe_smul_symm]
    have h_lt : StrictlyLoewnerLT (φ X hX) (φ Z hZ_U) := by
      refine lemma_frusti fun Q ↦ ?_
      obtain ⟨P, rfl⟩ := (tauProj_bijective A X hX).2 Q
      let t₁ : ℝ := alpha X P Z
      have ht₁_pos : 0 < t₁ := (alpha_eq_inv_trace_of_strictlyLoewnerLT hXZ P).2
      have ht₁_le : t₁ ≤ alpha X P Y := (lemma_less hXZ.le hXY.le).mp hZ.2 P
      let t₀ : ℝ := t₁ / 2
      have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) (alpha X P Y) :=
        ⟨by positivity, by dsimp only [t₀, t₁]; linarith⟩
      have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) (alpha X P Y) := ⟨ht₁_pos.le, ht₁_le⟩
      refine ⟨f P t₀, (hf_props P).1 t₀ ht₀_mem (half_pos ht₁_pos),
        f P t₁, (hf_props P).1 t₁ ht₁_mem ht₁_pos, ?_, ?_⟩
      · rw [isUnit_iff_rank_eq, hrank_eq P ht₀_mem]
        exact isUnit_iff_rank_eq.mp ((corollary_picnar hXZ P t₀).1
          (by dsimp only [t₀]; linarith))
      · rw [hrank_eq P ht₁_mem]
        exact (corollary_picnar hXZ P t₁).2 rfl
    refine ⟨h_lt, fun P ↦ ?_⟩
    by_contra hne
    have ht₁_pos : 0 < alpha X P Z := (alpha_eq_inv_trace_of_strictlyLoewnerLT hXZ P).2
    have ht₁_le : alpha X P Z ≤ alpha X P Y := (lemma_less hXZ.le hXY.le).mp hZ.2 P
    have hunit := (corollary_picnar h_lt (tauProj A X hX P) (f P (alpha X P Z))).1 (Ne.symm hne)
    have hrn := isUnit_iff_rank_eq.mp hunit
    rw [hrank_eq P ⟨ht₁_pos.le, ht₁_le⟩, (corollary_picnar hXZ P (alpha X P Z)).2 rfl] at hrn
    omega
  have hStepB : ∀ {Z W : SymmetricMatrix n} (hZ : Z ∈ Set.Icc X Y) (hW : W ∈ Set.Icc X Y),
      StrictlyLoewnerLT X Z → Z ≤ W →
      φ Z (lemma_uzivee A hX hY hZ) ≤ φ W (lemma_uzivee A hX hY hW) := by
    intro Z W hZ hW hXZ hZW
    have hXW : StrictlyLoewnerLT X W := hXZ.trans_le hZW
    obtain ⟨hφZ, hαZ⟩ := hStepA hZ hXZ
    obtain ⟨hφW, hαW⟩ := hStepA hW hXW
    refine (lemma_less hφZ.le hφW.le).mpr fun Q ↦ ?_
    obtain ⟨P, rfl⟩ := (tauProj_bijective A X hX).2 Q
    rw [hαZ P, hαW P]
    exact (hf_props P).2.1.monotoneOn
      ⟨alpha_nonneg P hXZ.le, (lemma_less hXZ.le hXY.le).mp hZ.2 P⟩
      ⟨alpha_nonneg P hXW.le, (lemma_less hXW.le hXY.le).mp hW.2 P⟩
      ((lemma_less hXZ.le hXW.le).mp hZW P)
  have hStepC : ∀ {Z W : SymmetricMatrix n} (hZ : Z ∈ Set.Icc X Y) (hW : W ∈ Set.Icc X Y),
      Z ≤ W → φ Z (lemma_uzivee A hX hY hZ) ≤ φ W (lemma_uzivee A hX hY hW) := by
    intro Z W hZ hW hZW
    let ε : ℕ → ℝ := fun k ↦ 1 / (k + 2 : ℝ)
    have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by positivity
    have hε_lt : ∀ k : ℕ, ε k < 1 := fun k ↦ by
      dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    let Zseq : ℕ → SymmetricMatrix n := fun k ↦ (1 - ε k) • Z + ε k • Y
    let Wseq : ℕ → SymmetricMatrix n := fun k ↦ (1 - ε k) • W + ε k • Y
    have hZseq_Icc : ∀ k : ℕ, Zseq k ∈ Set.Icc X Y := fun k ↦ by
      have h1ε : 0 ≤ 1 - ε k := sub_nonneg.mpr (hε_lt k).le
      refine ⟨?_, ?_⟩
      · rw [symm_le_iff]
        have hmat : ((Zseq k : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - X =
            (1 - ε k) • ((Z : Matrix (Fin n) (Fin n) ℝ) - X) +
              ε k • ((Y : Matrix (Fin n) (Fin n) ℝ) - X) := by
          ext i j; simp [Zseq]; ring
        rw [hmat]
        exact ((symm_le_iff.mp hZ.1).smul h1ε).add
          ((symm_le_iff.mp hXY.le).smul (hε_pos k).le)
      · rw [symm_le_iff]
        have hmat : (Y : Matrix (Fin n) (Fin n) ℝ) - (Zseq k : SymmetricMatrix n) =
            (1 - ε k) • ((Y : Matrix (Fin n) (Fin n) ℝ) - Z) := by
          ext i j; simp [Zseq]; ring
        rw [hmat]
        exact (symm_le_iff.mp hZ.2).smul h1ε
    have hWseq_Icc : ∀ k : ℕ, Wseq k ∈ Set.Icc X Y := fun k ↦ by
      have h1ε : 0 ≤ 1 - ε k := sub_nonneg.mpr (hε_lt k).le
      refine ⟨?_, ?_⟩
      · rw [symm_le_iff]
        have hmat : ((Wseq k : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - X =
            (1 - ε k) • ((W : Matrix (Fin n) (Fin n) ℝ) - X) +
              ε k • ((Y : Matrix (Fin n) (Fin n) ℝ) - X) := by
          ext i j; simp [Wseq]; ring
        rw [hmat]
        exact ((symm_le_iff.mp hW.1).smul h1ε).add
          ((symm_le_iff.mp hXY.le).smul (hε_pos k).le)
      · rw [symm_le_iff]
        have hmat : (Y : Matrix (Fin n) (Fin n) ℝ) - (Wseq k : SymmetricMatrix n) =
            (1 - ε k) • ((Y : Matrix (Fin n) (Fin n) ℝ) - W) := by
          ext i j; simp [Wseq]; ring
        rw [hmat]
        exact (symm_le_iff.mp hW.2).smul h1ε
    have hXZseq : ∀ k : ℕ, StrictlyLoewnerLT X (Zseq k) := fun k ↦ by
      rw [strictlyLoewnerLT_iff]
      have hmat : ((Zseq k : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - X =
          (1 - ε k) • ((Z : Matrix (Fin n) (Fin n) ℝ) - X) +
            ε k • ((Y : Matrix (Fin n) (Fin n) ℝ) - X) := by
        ext i j; simp [Zseq]; ring
      rw [hmat]
      exact (hXY.smul (hε_pos k)).posSemidef_add
        ((symm_le_iff.mp hZ.1).smul (sub_nonneg.mpr (hε_lt k).le))
    have hZWseq : ∀ k : ℕ, Zseq k ≤ Wseq k := fun k ↦ by
      rw [symm_le_iff]
      have hmat : ((Wseq k : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - Zseq k =
          (1 - ε k) • ((W : Matrix (Fin n) (Fin n) ℝ) - Z) := by
        ext i j; simp [Zseq, Wseq]; ring
      rw [hmat]
      exact (symm_le_iff.mp hZW).smul (sub_nonneg.mpr (hε_lt k).le)
    have hφ_le : ∀ k : ℕ, (0 : SymmetricMatrix n) ≤
        φ (Wseq k) (lemma_uzivee A hX hY (hWseq_Icc k)) -
          φ (Zseq k) (lemma_uzivee A hX hY (hZseq_Icc k)) := fun k ↦
      sub_nonneg.mpr (hStepB (hZseq_Icc k) (hWseq_Icc k) (hXZseq k) (hZWseq k))
    have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
      have heq : ε = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
        ext k; dsimp only [ε]; push_cast; ring
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hZ_lim : Filter.Tendsto Zseq Filter.atTop (nhds Z) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hε_lim).smul
        (tendsto_const_nhds (x := Z))).add (hε_lim.smul (tendsto_const_nhds (x := Y)))
      simpa [Zseq] using h
    have hW_lim : Filter.Tendsto Wseq Filter.atTop (nhds W) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hε_lim).smul
        (tendsto_const_nhds (x := W))).add (hε_lim.smul (tendsto_const_nhds (x := Y)))
      simpa [Wseq] using h
    have hZ_W : Filter.Tendsto
        (fun k ↦ (⟨Zseq k, domainU_subset_domainW A (lemma_uzivee A hX hY (hZseq_Icc k))⟩ :
          domainW A))
        Filter.atTop (nhds ⟨Z, domainU_subset_domainW A (lemma_uzivee A hX hY hZ)⟩) :=
      tendsto_subtype_rng.mpr hZ_lim
    have hW_W : Filter.Tendsto
        (fun k ↦ (⟨Wseq k, domainU_subset_domainW A (lemma_uzivee A hX hY (hWseq_Icc k))⟩ :
          domainW A))
        Filter.atTop (nhds ⟨W, domainU_subset_domainW A (lemma_uzivee A hX hY hW)⟩) :=
      tendsto_subtype_rng.mpr hW_lim
    have hdiff_lim : Filter.Tendsto
        (fun k ↦ φ (Wseq k) (lemma_uzivee A hX hY (hWseq_Icc k)) -
          φ (Zseq k) (lemma_uzivee A hX hY (hZseq_Icc k)))
        Filter.atTop
        (nhds (φ W (lemma_uzivee A hX hY hW) - φ Z (lemma_uzivee A hX hY hZ))) :=
      (tendsto_const_nhds.smul ((continuous_psiSymm A).tendsto _ |>.comp hW_W)).sub
        (tendsto_const_nhds.smul ((continuous_psiSymm A).tendsto _ |>.comp hZ_W))
    exact sub_nonneg.mp ((isClosed_le_symm 0).mem_of_tendsto hdiff_lim
      (Filter.Eventually.of_forall hφ_le))
  intro Z W hZ hW hZW
  have hStepD : ∀ {U V : SymmetricMatrix n} (hU : U ∈ Set.Icc X Y) (hV : V ∈ Set.Icc X Y),
      StrictlyLoewnerLT U V →
      StrictlyLoewnerLT (φ U (lemma_uzivee A hX hY hU)) (φ V (lemma_uzivee A hX hY hV)) := by
    intro U V hU hV hUV
    have hle : 0 ≤ φ V (lemma_uzivee A hX hY hV) - φ U (lemma_uzivee A hX hY hU) :=
      sub_nonneg.mpr (hStepC hU hV hUV.le)
    have hr : ((φ V (lemma_uzivee A hX hY hV) -
        φ U (lemma_uzivee A hX hY hU) : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank =
        n := by
      have hmat : ((φ V (lemma_uzivee A hX hY hV) -
          φ U (lemma_uzivee A hX hY hU) : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
          s • (psiMat A V - psiMat A U) := by
        simp only [φ, coe_sub_symm, coe_smul_symm, coe_psiSymm, smul_sub]
      rw [hmat, rank_smul_eq hs_ne,
        rank_psiMat_sub_eq A (domainU_subset_domainW A (lemma_uzivee A hX hY hU))
          (domainU_subset_domainW A (lemma_uzivee A hX hY hV))]
      exact isUnit_iff_rank_eq.mp hUV.isUnit
    have hlt0 := strictlyLoewnerLT_zero_of_nonneg_of_rank_eq hle hr
    simpa only [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero, coe_sub_symm] using hlt0
  exact ⟨hStepD (Set.left_mem_Icc.mpr hXY.le) (Set.right_mem_Icc.mpr hXY.le) hXY,
    hStepD hZ hW hZW⟩

private def IsLocalPosSign {n : ℕ} (A X : SymmetricMatrix n) (s : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ (∀ (P : RankOneProj n) (t : ℝ), |t| < δ → X + t • P.1 ∈ domainU A) ∧
    ∀ P : RankOneProj n, 0 < s * psiTraceDiff A X P (δ / 2)

private lemma exists_localSign_of_mem_domainU {n : ℕ} (hn : 1 ≤ n) (A : SymmetricMatrix n)
    {X : SymmetricMatrix n} (hX : X ∈ domainU A) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ IsLocalPosSign A X s := by
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := exists_ball_add_smul_proj_mem_domainU A hX
  let Spos : Set (RankOneProj n) := {P : RankOneProj n | 0 < psiTraceDiff A X P (δ / 2)}
  let Sneg : Set (RankOneProj n) := {P : RankOneProj n | psiTraceDiff A X P (δ / 2) < 0}
  have hcont : Continuous (fun P : RankOneProj n ↦ psiTraceDiff A X P (δ / 2)) :=
    continuous_psiTraceDiff_proj A X fun P ↦
      hδ_mem P (δ / 2) (by rw [abs_of_pos (half_pos hδ_pos)]; linarith)
  have hopen_pos : IsOpen Spos := isOpen_lt continuous_const hcont
  have hopen_neg : IsOpen Sneg := isOpen_lt hcont continuous_const
  have hdisj : Disjoint Spos Sneg := Set.disjoint_iff.mpr fun P ⟨h1, h2⟩ ↦ by
    have h1' : 0 < psiTraceDiff A X P (δ / 2) := h1
    have h2' : psiTraceDiff A X P (δ / 2) < 0 := h2
    linarith
  have huniv : Set.univ ⊆ Spos ∪ Sneg := fun P _ ↦ by
    have hne : psiTraceDiff A X P (δ / 2) ≠ 0 :=
      (line_mem_domainU_rank_one_data A hX P (half_pos hδ_pos).ne'
        (hδ_mem P (δ / 2) (by rw [abs_of_pos (half_pos hδ_pos)]; linarith))).1
    exact lt_or_gt_of_ne hne |>.elim Or.inr Or.inl
  rcases (isConnected_rankOneProj hn).isPreconnected.subset_or_subset
      hopen_pos hopen_neg hdisj huniv with hsub | hsub
  · refine ⟨1, Or.inl rfl, δ, hδ_pos, hδ_mem, fun P ↦ ?_⟩
    have hpos : 0 < psiTraceDiff A X P (δ / 2) := hsub (Set.mem_univ P)
    linarith
  · refine ⟨-1, Or.inr rfl, δ, hδ_pos, hδ_mem, fun P ↦ ?_⟩
    have hlt : psiTraceDiff A X P (δ / 2) < 0 := hsub (Set.mem_univ P)
    linarith

private lemma eq_of_both_posDef {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {M : SymmetricMatrix n}
    (h₁ : StrictlyLoewnerLT 0 (s₁ • M)) (h₂ : StrictlyLoewnerLT 0 (s₂ • M)) : s₁ = s₂ := by
  by_contra hne
  have hsum : s₁ + s₂ = 0 := by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
      first | exact absurd rfl hne | norm_num
  have hpd : (0 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
    have h0 : (0 : Matrix (Fin n) (Fin n) ℝ) =
        ((s₁ • M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) +
          ((s₂ • M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) := by
      simp only [coe_smul_symm, ← add_smul, hsum, zero_smul]
    rw [h0]
    exact (by simpa [strictlyLoewnerLT_iff] using h₁ :
      ((s₁ • M : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).PosDef).add
      (by simpa [strictlyLoewnerLT_iff] using h₂)
  have hv : (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h ↦ by
    have := congr_fun h ⟨0, hn⟩; simp at this
  have hlt := hpd.dotProduct_mulVec_pos hv
  simp at hlt

private lemma add_smul_one_mem_ball {n : ℕ} (M : SymmetricMatrix n) {c ε : ℝ}
    (hc : 0 < c) (hce : c < ε) : M + c • 1 ∈ Metric.ball M ε := by
  have hnorm1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    have h := (norm_sub_le_iff_Icc_smul_one (X := (1 : SymmetricMatrix n)) (A := 0)
      zero_le_one).mpr ⟨?_, by simp⟩
    · simpa using h
    · rw [symm_le_iff, coe_one_symm, coe_sub_symm, coe_zero_symm, coe_smul_symm, coe_one_symm,
        zero_sub, one_smul, sub_neg_eq_add, ← two_smul ℝ]
      exact Matrix.PosDef.one.posSemidef.smul zero_le_two
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  have hdiff : ((M + c • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - M =
      c • (1 : Matrix (Fin n) (Fin n) ℝ) := by simp
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  nlinarith

private lemma localSign_eq_on_overlap {n : ℕ} (hn : 1 ≤ n) (A : SymmetricMatrix n)
    {A₁ B₁ A₂ B₂ : SymmetricMatrix n}
    (hA₁ : A₁ ∈ domainU A) (hB₁ : B₁ ∈ domainU A) (hAB₁ : StrictlyLoewnerLT A₁ B₁)
    {s₁ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hloc₁ : IsLocalPosSign A A₁ s₁)
    (hA₂ : A₂ ∈ domainU A) (hB₂ : B₂ ∈ domainU A) (hAB₂ : StrictlyLoewnerLT A₂ B₂)
    {s₂ : ℝ} (hs₂ : s₂ = 1 ∨ s₂ = -1) (hloc₂ : IsLocalPosSign A A₂ s₂)
    (hov : (interior (Set.Icc A₁ B₁ ∩ Set.Icc A₂ B₂)).Nonempty) :
    s₁ = s₂ := by
  obtain ⟨M, hM⟩ := hov
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior M hM
  have hE_mem : M ∈ Set.Icc A₁ B₁ ∩ Set.Icc A₂ B₂ :=
    interior_subset (hball (Metric.mem_ball_self hε_pos))
  have hF_mem : M + (ε / 2) • 1 ∈ Set.Icc A₁ B₁ ∩ Set.Icc A₂ B₂ :=
    interior_subset (hball (add_smul_one_mem_ball M (half_pos hε_pos) (half_lt_self hε_pos)))
  have hEF : StrictlyLoewnerLT M (M + (ε / 2) • 1) := by
    rw [strictlyLoewnerLT_iff, coe_add_symm, coe_smul_symm, coe_one_symm, add_sub_cancel_left]
    exact Matrix.PosDef.one.smul (half_pos hε_pos)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_mem, hsign₁⟩ := hloc₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂_mem, hsign₂⟩ := hloc₂
  have h1 := (strictOrder_on_Icc_of_sign hn A hA₁ hB₁ hAB₁ hδ₁_pos hδ₁_mem hs₁ hsign₁
    M (M + (ε / 2) • 1) hE_mem.1 hF_mem.1 hEF).2
  have h2 := (strictOrder_on_Icc_of_sign hn A hA₂ hB₂ hAB₂ hδ₂_pos hδ₂_mem hs₂ hsign₂
    M (M + (ε / 2) • 1) hE_mem.2 hF_mem.2 hEF).2
  have h1' : StrictlyLoewnerLT 0 (s₁ • (psiSymm A ⟨M + (ε / 2) • 1,
      domainU_subset_domainW A (lemma_uzivee A hA₁ hB₁ hF_mem.1)⟩ -
      psiSymm A ⟨M, domainU_subset_domainW A (lemma_uzivee A hA₁ hB₁ hE_mem.1)⟩)) := by
    simpa [strictlyLoewnerLT_iff, smul_sub] using h1
  have h2' : StrictlyLoewnerLT 0 (s₂ • (psiSymm A ⟨M + (ε / 2) • 1,
      domainU_subset_domainW A (lemma_uzivee A hA₁ hB₁ hF_mem.1)⟩ -
      psiSymm A ⟨M, domainU_subset_domainW A (lemma_uzivee A hA₁ hB₁ hE_mem.1)⟩)) := by
    simpa [strictlyLoewnerLT_iff, smul_sub] using h2
  exact eq_of_both_posDef hn hs₁ hs₂ h1' h2'

private lemma localSign_eq_of_mem_openMatrixInterval {n : ℕ} (hn : 1 ≤ n) (A : SymmetricMatrix n)
    {C D Y : SymmetricMatrix n} (hY_open : Y ∈ OpenMatrixInterval C D)
    (hC : C ∈ domainU A) (hD : D ∈ domainU A) (hCD : StrictlyLoewnerLT C D)
    (hY : Y ∈ domainU A)
    {sC sY : ℝ} (hsC : sC = 1 ∨ sC = -1) (hsY : sY = 1 ∨ sY = -1)
    (hlocC : IsLocalPosSign A C sC) (hlocY : IsLocalPosSign A Y sY) :
    sY = sC := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_openMatrixInterval C D) Y hY_open
  let Z : SymmetricMatrix n := Y + (r / 2) • 1
  have hZ_open : Z ∈ OpenMatrixInterval C D :=
    hball (add_smul_one_mem_ball Y (half_pos hr_pos) (half_lt_self hr_pos))
  have hZ_U : Z ∈ domainU A := lemma_uzivee A hC hD (openMatrixInterval_subset_Icc C D hZ_open)
  have hYZ : StrictlyLoewnerLT Y Z := by
    rw [strictlyLoewnerLT_iff, coe_add_symm, coe_smul_symm, coe_one_symm, add_sub_cancel_left]
    exact Matrix.PosDef.one.smul (half_pos hr_pos)
  have hsub : OpenMatrixInterval Y Z ⊆ Set.Icc Y Z ∩ Set.Icc C D := fun W hW ↦
    ⟨openMatrixInterval_subset_Icc Y Z hW,
      openMatrixInterval_subset_Icc C D ⟨hY_open.1.trans hW.1, hW.2.trans hZ_open.2⟩⟩
  obtain ⟨W₀, hW₀⟩ := nonempty_openMatrixInterval_iff.mpr hYZ
  have hov : (interior (Set.Icc Y Z ∩ Set.Icc C D)).Nonempty :=
    ⟨W₀, interior_maximal hsub (isOpen_openMatrixInterval Y Z) hW₀⟩
  exact localSign_eq_on_overlap hn A hY hZ_U hYZ hsY hlocY hC hD hCD hsC hlocC hov

private lemma localSign_eq_of_isIntervalChain {n : ℕ} (hn : 1 ≤ n) (A : SymmetricMatrix n)
    {s₀ : ℝ} (hs₀ : s₀ = 1 ∨ s₀ = -1) (hloc₀ : IsLocalPosSign A 0 s₀)
    {X : SymmetricMatrix n} (hX : X ∈ domainU A)
    {sX : ℝ} (hsX : sX = 1 ∨ sX = -1) (hlocX : IsLocalPosSign A X sX) :
    sX = s₀ := by
  obtain ⟨m, hm, Ach, Bch, hAB, hov, h0_in, hX_in⟩ :=
    lemma_trivialn (isMatrixDomain_domainU A) (zero_mem_domainU A) X hX
  let σ : Fin m → ℝ := fun j ↦
    Classical.choose (exists_localSign_of_mem_domainU hn A (hAB j).1)
  have hσ_spec : ∀ j : Fin m,
      (σ j = 1 ∨ σ j = -1) ∧ IsLocalPosSign A (Ach j) (σ j) := fun j ↦
    Classical.choose_spec (exists_localSign_of_mem_domainU hn A (hAB j).1)
  have hσ_const : ∀ (j : ℕ) (hj : j < m), σ ⟨j, hj⟩ = σ ⟨0, hm⟩ := by
    intro j
    induction j with
    | zero => intro hj; rfl
    | succ k ih =>
      intro hk1
      have hk : k < m := Nat.lt_of_succ_lt hk1
      have h_adj := localSign_eq_on_overlap hn A (hAB ⟨k, hk⟩).1 (hAB ⟨k, hk⟩).2.1
        (hAB ⟨k, hk⟩).2.2.1 (hσ_spec ⟨k, hk⟩).1 (hσ_spec ⟨k, hk⟩).2
        (hAB ⟨k + 1, hk1⟩).1 (hAB ⟨k + 1, hk1⟩).2.1 (hAB ⟨k + 1, hk1⟩).2.2.1
        (hσ_spec ⟨k + 1, hk1⟩).1 (hσ_spec ⟨k + 1, hk1⟩).2 (hov ⟨k, hk⟩ hk1)
      exact h_adj.symm.trans (ih hk)
  have h0_eq : s₀ = σ ⟨0, hm⟩ :=
    localSign_eq_of_mem_openMatrixInterval hn A h0_in (hAB ⟨0, hm⟩).1 (hAB ⟨0, hm⟩).2.1
      (hAB ⟨0, hm⟩).2.2.1 (zero_mem_domainU A) (hσ_spec ⟨0, hm⟩).1 hs₀
      (hσ_spec ⟨0, hm⟩).2 hloc₀
  have hX_eq : sX = σ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
    localSign_eq_of_mem_openMatrixInterval hn A hX_in
      (hAB ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).1
      (hAB ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).2.1
      (hAB ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).2.2.1
      hX (hσ_spec ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).1 hsX
      (hσ_spec ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).2 hlocX
  exact hX_eq.trans ((hσ_const (m - 1) (Nat.sub_lt hm Nat.one_pos)).trans h0_eq.symm)

private lemma exists_strictlyLoewnerLT_psiSymm_self_pos {n : ℕ} (A : SymmetricMatrix n) :
    ∃ (X Y : SymmetricMatrix n) (hX : X ∈ domainU A) (hY : Y ∈ domainU A),
      StrictlyLoewnerLT X Y ∧
        StrictlyLoewnerLT (psiSymm A ⟨X, domainU_subset_domainW A hX⟩)
          (psiSymm A ⟨Y, domainU_subset_domainW A hY⟩) := by
  obtain ⟨r₁, hr₁_pos, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_domainU A) 0 (zero_mem_domainU A)
  obtain ⟨r₂, hr₂_pos, hball₂⟩ := Metric.isOpen_iff.mp
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin n) (𝕜 := ℝ)) 1 Matrix.PosDef.one
  let a : ℝ := min (r₁ / 4) (r₂ / (4 * (‖(A : Matrix (Fin n) (Fin n) ℝ)‖ + 1)))
  have ha_pos : 0 < a := by positivity
  have h2a_r₁ : 2 * a < r₁ := by
    have : a ≤ r₁ / 4 := min_le_left _ _; linarith
  have ha_r₁ : a < r₁ := by linarith
  have h2a_A : 2 * a * ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ < r₂ := by
    have hle : a ≤ r₂ / (4 * (‖(A : Matrix (Fin n) (Fin n) ℝ)‖ + 1)) := min_le_right _ _
    have hden : 0 < 4 * (‖(A : Matrix (Fin n) (Fin n) ℝ)‖ + 1) := by positivity
    have hmul : a * (4 * (‖(A : Matrix (Fin n) (Fin n) ℝ)‖ + 1)) ≤ r₂ :=
      (le_div_iff₀ hden).mp hle
    have hnn : 0 ≤ ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ := norm_nonneg _
    nlinarith
  let X : SymmetricMatrix n := a • 1
  let Y : SymmetricMatrix n := (2 * a) • 1
  have hX_U : X ∈ domainU A := hball₁ (by simpa [X] using add_smul_one_mem_ball 0 ha_pos ha_r₁)
  have hY_U : Y ∈ domainU A :=
    hball₁ (by simpa [Y] using add_smul_one_mem_ball 0 (by positivity) h2a_r₁)
  have hXY : StrictlyLoewnerLT X Y := by
    rw [strictlyLoewnerLT_iff]
    have hmat : ((Y : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - X =
        a • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [X, Y]; ring
    rw [hmat]
    exact Matrix.PosDef.one.smul ha_pos
  have hZ_pd : ((1 + (2 * a) • A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).PosDef := by
    refine hball₂ ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, coe_add_symm, add_sub_cancel_left,
      coe_smul_symm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact h2a_A
  let B₁ : Matrix (Fin n) (Fin n) ℝ := (1 / (2 * a)) • 1 + (A : Matrix (Fin n) (Fin n) ℝ)
  let B₂ : Matrix (Fin n) (Fin n) ℝ := (1 / a) • 1 + (A : Matrix (Fin n) (Fin n) ℝ)
  have hB₁_eq : B₁ = (1 / (2 * a)) • ((1 : Matrix (Fin n) (Fin n) ℝ) + (2 * a) • A) := by
    ext i j; simp [B₁]; field_simp [ha_pos.ne']
  have hB₁_pd : B₁.PosDef := by
    rw [hB₁_eq]
    have hZ_pd' : ((1 : Matrix (Fin n) (Fin n) ℝ) + (2 * a) • A).PosDef := by
      simpa only [coe_add_symm, coe_one_symm, coe_smul_symm] using hZ_pd
    exact hZ_pd'.smul (by positivity)
  have hB₁₂_pd : (B₂ - B₁).PosDef := by
    have hmat : B₂ - B₁ = (1 / (2 * a)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [B₁, B₂]; ring
    rw [hmat]
    exact Matrix.PosDef.one.smul (by positivity)
  have hB₂_pd : B₂.PosDef := by
    simpa only [add_sub_cancel] using hB₁_pd.add hB₁₂_pd
  have hpsi_inv : ∀ {c : ℝ} (hc : 0 < c) {B : Matrix (Fin n) (Fin n) ℝ}
      (hc_mem : c • (1 : SymmetricMatrix n) ∈ domainW A)
      (hB_eq : B = (1 / c) • 1 + (A : Matrix (Fin n) (Fin n) ℝ)) (hB : B.PosDef),
      psiMat A ((c • (1 : SymmetricMatrix n) : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
        B⁻¹ := by
    intro c hc B hc_mem hB_eq hB
    let M : Matrix (Fin n) (Fin n) ℝ :=
      ((c • (1 : SymmetricMatrix n) : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) * A + 1
    let _ : Invertible M := ((mem_domainW_iff).mp hc_mem).invertible
    let _ : Invertible B := hB.isUnit.invertible
    have hMB : M = (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * B := by
      rw [hB_eq, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul, one_div,
        mul_inv_cancel₀ hc.ne', one_smul, add_comm]
      simp [M]
    have hmul : M * B⁻¹ = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hMB, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    have hinv_mul := congr_arg (M⁻¹ * ·) hmul
    rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul] at hinv_mul
    simpa [psiMat_def, M] using hinv_mul.symm
  have hpsiX : psiMat A (X : Matrix (Fin n) (Fin n) ℝ) = B₂⁻¹ :=
    hpsi_inv ha_pos (domainU_subset_domainW A hX_U) rfl hB₂_pd
  have hpsiY : psiMat A (Y : Matrix (Fin n) (Fin n) ℝ) = B₁⁻¹ :=
    hpsi_inv (by positivity) (domainU_subset_domainW A hY_U) rfl hB₁_pd
  have hinv_le : B₂⁻¹ ≤ B₁⁻¹ := hB₁_pd.inv_le_inv hB₁₂_pd.posSemidef
  have hinv_unit : IsUnit (B₁⁻¹ - B₂⁻¹) := by
    let _ : Invertible B₁ := hB₁_pd.isUnit.invertible
    let _ : Invertible B₂ := hB₂_pd.isUnit.invertible
    have hfac : B₁⁻¹ - B₂⁻¹ = B₁⁻¹ * (B₂ - B₁) * B₂⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
        Matrix.mul_one, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rw [hfac]
    exact (hB₁_pd.inv.isUnit.mul hB₁₂_pd.isUnit).mul hB₂_pd.inv.isUnit
  have hinv_pd : (B₁⁻¹ - B₂⁻¹).PosDef :=
    (Matrix.le_iff.mp hinv_le).posDef_iff_isUnit.mpr hinv_unit
  refine ⟨X, Y, hX_U, hY_U, hXY, ?_⟩
  rw [strictlyLoewnerLT_iff, coe_psiSymm, coe_psiSymm, hpsiY, hpsiX]
  exact hinv_pd

private lemma psiSymm_strictlyLoewnerLT_of_mem_domainU {n : ℕ} (A : SymmetricMatrix n)
    {X Y : SymmetricMatrix n} (hX : X ∈ domainU A) (hY : Y ∈ domainU A)
    (hXY : StrictlyLoewnerLT X Y) :
    StrictlyLoewnerLT (psiSymm A ⟨X, domainU_subset_domainW A hX⟩)
      (psiSymm A ⟨Y, domainU_subset_domainW A hY⟩) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [strictlyLoewnerLT_iff]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((symm_isHermitian _).sub (symm_isHermitian _)) fun v hv ↦
      absurd (Subsingleton.elim v 0) hv
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    obtain ⟨s₀, hs₀, hloc₀⟩ := exists_localSign_of_mem_domainU hn A (zero_mem_domainU A)
    obtain ⟨X₀, Y₀, hX₀, hY₀, hX₀Y₀, hpsi₀⟩ := exists_strictlyLoewnerLT_psiSymm_self_pos A
    obtain ⟨sX₀, hsX₀, hlocX₀⟩ := exists_localSign_of_mem_domainU hn A hX₀
    have hsX₀_eq : sX₀ = s₀ :=
      localSign_eq_of_isIntervalChain hn A hs₀ hloc₀ hX₀ hsX₀ hlocX₀
    rw [hsX₀_eq] at hlocX₀
    obtain ⟨δ₀, hδ₀_pos, hδ₀_mem, hsign₀⟩ := hlocX₀
    have hlt₀ := (strictOrder_on_Icc_of_sign hn A hX₀ hY₀ hX₀Y₀ hδ₀_pos hδ₀_mem hs₀ hsign₀
      X₀ Y₀ (Set.left_mem_Icc.mpr hX₀Y₀.le) (Set.right_mem_Icc.mpr hX₀Y₀.le) hX₀Y₀).1
    have hs₀_pos : s₀ = 1 :=
      eq_of_both_posDef hn hs₀ (Or.inl rfl)
        (M := psiSymm A ⟨Y₀, domainU_subset_domainW A hY₀⟩ -
          psiSymm A ⟨X₀, domainU_subset_domainW A hX₀⟩)
        (by
          simpa only [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero, coe_smul_symm,
            coe_sub_symm, smul_sub] using hlt₀)
        (by
          simpa only [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero, one_smul,
            coe_sub_symm] using hpsi₀)
    obtain ⟨sX, hsX, hlocX⟩ := exists_localSign_of_mem_domainU hn A hX
    have hsX_eq : sX = 1 :=
      (localSign_eq_of_isIntervalChain hn A hs₀ hloc₀ hX hsX hlocX).trans hs₀_pos
    rw [hsX_eq] at hlocX
    obtain ⟨δ, hδ_pos, hδ_mem, hsign⟩ := hlocX
    have hlt := (strictOrder_on_Icc_of_sign hn A hX hY hXY hδ_pos hδ_mem (Or.inl rfl) hsign
      X Y (Set.left_mem_Icc.mpr hXY.le) (Set.right_mem_Icc.mpr hXY.le) hXY).1
    simpa only [one_smul] using hlt

/-- Proposition `\ref{predmain}` (strict Loewner order equivalence on `U_A`): for `X, Y ∈ U_A`,
`ψ_A(X) < ψ_A(Y) ↔ X < Y`. -/
theorem psiSymm_strictlyLoewnerLT_iff_of_mem_domainU {n : ℕ} (A : SymmetricMatrix n)
    {X Y : SymmetricMatrix n} (hX : X ∈ domainU A) (hY : Y ∈ domainU A) :
    StrictlyLoewnerLT (psiSymm A ⟨X, domainU_subset_domainW A hX⟩)
        (psiSymm A ⟨Y, domainU_subset_domainW A hY⟩) ↔
      StrictlyLoewnerLT X Y := by
  refine ⟨fun hpsi ↦ ?_, psiSymm_strictlyLoewnerLT_of_mem_domainU A hX hY⟩
  have h1 := psiSymm_strictlyLoewnerLT_of_mem_domainU (-A)
    (psiSymm_mem_domainU_neg A hX) (psiSymm_mem_domainU_neg A hY) hpsi
  simpa only [psiSymm_neg_psiSymm A (domainU_subset_domainW A hX),
    psiSymm_neg_psiSymm A (domainU_subset_domainW A hY)] using h1

private lemma psiSymm_le_of_le_of_mem_domainU {n : ℕ} (A : SymmetricMatrix n)
    {X Y : SymmetricMatrix n} (hX : X ∈ domainU A) (hY : Y ∈ domainU A) (hXY : X ≤ Y) :
    psiSymm A ⟨X, domainU_subset_domainW A hX⟩ ≤
      psiSymm A ⟨Y, domainU_subset_domainW A hY⟩ := by
  let Yseq : ℕ → SymmetricMatrix n := fun k ↦ Y + (1 / ((k : ℝ) + 1)) • 1
  have hY_lim : Filter.Tendsto Yseq Filter.atTop (nhds Y) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) : ℝ))
        Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • (1 : SymmetricMatrix n))
        Filter.atTop (nhds 0) := by
      simpa using h0.smul (tendsto_const_nhds (x := (1 : SymmetricMatrix n)))
    simpa [Yseq] using tendsto_const_nhds.add h1
  have hev_U : ∀ᶠ k in Filter.atTop, Yseq k ∈ domainU A :=
    hY_lim.eventually ((isOpen_domainU A).mem_nhds hY)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_U
  let seqW : ℕ → domainW A := fun k ↦
    ⟨Yseq (k + N), domainU_subset_domainW A (hN (k + N) (Nat.le_add_left N k))⟩
  have hseqW_lim : Filter.Tendsto seqW Filter.atTop
      (nhds ⟨Y, domainU_subset_domainW A hY⟩) := by
    rw [tendsto_subtype_rng]
    exact hY_lim.comp (Filter.tendsto_add_atTop_nat N)
  have hpsi_lim : Filter.Tendsto (fun k ↦ psiSymm A (seqW k)) Filter.atTop
      (nhds (psiSymm A ⟨Y, domainU_subset_domainW A hY⟩)) :=
    ((continuous_psiSymm A).tendsto _).comp hseqW_lim
  have hall_mem : ∀ k : ℕ, psiSymm A (seqW k) ∈ {Z : SymmetricMatrix n |
      psiSymm A ⟨X, domainU_subset_domainW A hX⟩ ≤ Z} := fun k ↦ by
    have hltY : StrictlyLoewnerLT Y (Yseq (k + N)) := by
      rw [strictlyLoewnerLT_iff, coe_add_symm, coe_smul_symm, coe_one_symm, add_sub_cancel_left]
      exact Matrix.PosDef.one.smul (by positivity)
    exact (psiSymm_strictlyLoewnerLT_of_mem_domainU A hX
      (hN (k + N) (Nat.le_add_left N k)) (StrictlyLoewnerLT.le_trans hXY hltY)).le
  exact (isClosed_le_symm _).mem_of_tendsto hpsi_lim (Filter.Eventually.of_forall hall_mem)

/-- Proposition `\ref{predmain}` (Item 3, Loewner order equivalence on `U_A`): for `X, Y ∈ U_A`,
`ψ_A(X) ≤ ψ_A(Y) ↔ X ≤ Y`. -/
theorem psiSymm_le_psiSymm_iff_of_mem_domainU {n : ℕ} (A : SymmetricMatrix n)
    {X Y : SymmetricMatrix n} (hX : X ∈ domainU A) (hY : Y ∈ domainU A) :
    psiSymm A ⟨X, domainU_subset_domainW A hX⟩ ≤
        psiSymm A ⟨Y, domainU_subset_domainW A hY⟩ ↔
      X ≤ Y := by
  refine ⟨fun hpsi ↦ ?_, psiSymm_le_of_le_of_mem_domainU A hX hY⟩
  have h1 := psiSymm_le_of_le_of_mem_domainU (-A)
    (psiSymm_mem_domainU_neg A hX) (psiSymm_mem_domainU_neg A hY) hpsi
  simpa only [psiSymm_neg_psiSymm A (domainU_subset_domainW A hX),
    psiSymm_neg_psiSymm A (domainU_subset_domainW A hY)] using h1

/-- Proposition `\ref{predmain}` (Item 3, order isomorphism): `ψ_A` is an order isomorphism of
`U_A` onto `U_{-A}`. -/
theorem psiSymm_isOrderIsoOn_domainU {n : ℕ} (A : SymmetricMatrix n) :
    IsOrderIsoOn (domainU A) (domainU (-A)) (psiSymmDomainU A) := by
  refine ⟨(psiSymmHomeomorphDomainU A).bijective, fun X Y ↦ ?_⟩
  change X.1 ≤ Y.1 ↔ (psiSymmDomainU A X).1 ≤ (psiSymmDomainU A Y).1
  rw [coe_psiSymmDomainU, coe_psiSymmDomainU]
  exact (psiSymm_le_psiSymm_iff_of_mem_domainU A X.2 Y.2).symm

end PropositionPredmainOrder

end Papers.arxiv_2606_20126
