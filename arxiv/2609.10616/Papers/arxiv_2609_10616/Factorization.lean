module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Dbeibia, "A note on the Browder
   S-spectrum of a bounded quaternionic operator", arXiv:2609.10616,
   https://arxiv.org/abs/2609.10616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10616.Preliminaries
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Factorization Lemma and Commuting Compact Stability

This module formalizes Section 3 of Mohamed Ali Dbeibia, *"A note on the
Browder S-spectrum of a bounded quaternionic operator"* (`arXiv:2609.10616`):

- `Papers.arxiv_2609_10616.ker_mul_pow_eq_of_commute_of_isUnit`,
  `range_mul_pow_eq_of_commute_of_isUnit`, `ascent_mul_eq_of_commute_of_isUnit`,
  `descent_mul_eq_of_commute_of_isUnit`: invariance of kernels, ranges,
  ascent, and descent under left multiplication by a commuting invertible operator $R$.
- `Papers.arxiv_2609_10616.one_sub_mem_Br_of_mem_Bo`: the quaternionic
  Riesz--Schauder theorem, proving $\mathrm{id} - B_1 \in \mathfrak{Br}(V)$ for any compact
  operator $B_1 \in \mathcal{B}_0(V)$ via real inner-product orthogonality and codimension
  counting, without dualization.
- `Papers.arxiv_2609_10616.sQuadraticPencil_mem_Br_of_isUnit_add`: the
  factorization lemma: if $K \in \mathcal{B}_0(V)$ commutes with $A$ and $Q_q(A + K)$ is
  invertible, then $Q_q(A) \in \mathfrak{Br}(V)$.
- `Papers.arxiv_2609_10616.sigb_subset_sS_add`: the contrapositive
  one-sided stability $\sigma_b^S(A) \subseteq \sigma_S(A + K)$ for $K \in \mathcal{C}_A$.

## Source correspondence

- `Arxiv_paper.tex`:
  -  (lines 173–187)
  -  (lines 189–221)
  -  (lines 223–245)
  -  (lines 247–253).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Submodule Module.End Topology
open scoped Quaternion InnerProductSpace

namespace Papers.arxiv_2609_10616

/-! ### 1. Invariance of ascent and descent (`lem:invar`) -/

section Invar

variable {V : Type*} [NormedAddCommGroup V] [Module ℍᵐᵒᵖ V]

private theorem injective_pow_of_isUnit {R : V →L[ℍᵐᵒᵖ] V} (hR : R ∈ G V) (n : ℕ) :
    Function.Injective (R ^ n : V →L[ℍᵐᵒᵖ] V) := by
  have hn : IsUnit (R ^ n) := hR.pow n
  obtain ⟨u, hu⟩ := hn
  intro x y hxy
  have hinv := congrArg (fun z ↦ (u.inv : V →L[ℍᵐᵒᵖ] V) z) hxy
  have hl := DFunLike.congr_fun (hu ▸ u.inv_val : (u.inv : V →L[ℍᵐᵒᵖ] V) * (R ^ n) = 1) x
  have hr := DFunLike.congr_fun (hu ▸ u.inv_val : (u.inv : V →L[ℍᵐᵒᵖ] V) * (R ^ n) = 1) y
  change (u.inv : V →L[ℍᵐᵒᵖ] V) ((R ^ n) x) = x at hl
  change (u.inv : V →L[ℍᵐᵒᵖ] V) ((R ^ n) y) = y at hr
  rw [hl, hr] at hinv
  exact hinv

private theorem surjective_of_isUnit {R : V →L[ℍᵐᵒᵖ] V} (hR : R ∈ G V) :
    Function.Surjective R := by
  obtain ⟨u, hu⟩ := hR
  intro y
  refine ⟨(u.inv : V →L[ℍᵐᵒᵖ] V) y, ?_⟩
  have hr := DFunLike.congr_fun (hu ▸ u.val_inv : R * (u.inv : V →L[ℍᵐᵒᵖ] V) = 1) y
  exact hr

/-- **Lemma (`lem:invar`, kernel invariance)**: if $R \in \mathcal{G}(V)$ commutes with
$X \in \mathcal{B}(V)$, then $\ker((RX)^n) = \ker(X^n)$ for all $n \ge 0$. -/
theorem ker_mul_pow_eq_of_commute_of_isUnit {X R : V →L[ℍᵐᵒᵖ] V} (hR : R ∈ G V)
    (hcomm : Commute R X) (n : ℕ) :
    LinearMap.ker (((R * X : V →L[ℍᵐᵒᵖ] V) : Module.End ℍᵐᵒᵖ V) ^ n) =
      LinearMap.ker ((X : Module.End ℍᵐᵒᵖ V) ^ n) := by
  ext v
  simp only [LinearMap.mem_ker, ← ContinuousLinearMap.toLinearMap_pow, hcomm.mul_pow,
    ContinuousLinearMap.coe_coe, mul_apply_eq_comp]
  have hinj := injective_pow_of_isUnit hR n
  constructor
  · intro hv
    apply hinj
    rw [hv, map_zero]
  · intro hv
    rw [hv, map_zero]

/-- **Lemma (`lem:invar`, range invariance)**: if $R \in \mathcal{G}(V)$ commutes with
$X \in \mathcal{B}(V)$, then $\mathrm{ran}((RX)^n) = \mathrm{ran}(X^n)$ for all $n \ge 0$. -/
theorem range_mul_pow_eq_of_commute_of_isUnit {X R : V →L[ℍᵐᵒᵖ] V} (hR : R ∈ G V)
    (hcomm : Commute R X) (n : ℕ) :
    LinearMap.range (((R * X : V →L[ℍᵐᵒᵖ] V) : Module.End ℍᵐᵒᵖ V) ^ n) =
      LinearMap.range ((X : Module.End ℍᵐᵒᵖ V) ^ n) := by
  have hR_step : ∀ m : ℕ, Submodule.map (R : V →ₗ[ℍᵐᵒᵖ] V)
      (LinearMap.range ((X : Module.End ℍᵐᵒᵖ V) ^ m)) =
      LinearMap.range ((X : Module.End ℍᵐᵒᵖ V) ^ m) := by
    intro m
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, ← ContinuousLinearMap.toLinearMap_pow,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨w, ⟨z, rfl⟩, rfl⟩
      refine ⟨R z, ?_⟩
      have hc : Commute R (X ^ m) := hcomm.pow_right m
      exact (DFunLike.congr_fun hc.eq z).symm
    · rintro ⟨z, rfl⟩
      obtain ⟨w, hw⟩ := surjective_of_isUnit hR z
      refine ⟨(X ^ m) w, ⟨w, rfl⟩, ?_⟩
      have hc : Commute R (X ^ m) := hcomm.pow_right m
      have hcw := DFunLike.congr_fun hc.eq w
      change R ((X ^ m) w) = (X ^ m) (R w) at hcw
      rw [hcw, hw]
  have hRn_eq : ∀ k : ℕ, ∀ v : V,
      v ∈ LinearMap.range (((R ^ k : V →L[ℍᵐᵒᵖ] V) ∘L (X ^ n : V →L[ℍᵐᵒᵖ] V) :
        V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V) ↔
      v ∈ LinearMap.range ((X : Module.End ℍᵐᵒᵖ V) ^ n) := by
    intro k
    induction k with
    | zero =>
      intro v
      simp [pow_zero, LinearMap.mem_range, ContinuousLinearMap.toLinearMap_pow]
    | succ k ih =>
      intro v
      rw [pow_succ']
      constructor
      · rintro ⟨w, hw⟩
        have hw1 : (R ^ k) ((X ^ n) w) ∈ LinearMap.range ((X : Module.End ℍᵐᵒᵖ V) ^ n) :=
          (ih _).mp ⟨w, rfl⟩
        have hw2 : R ((R ^ k) ((X ^ n) w)) ∈ Submodule.map (R : V →ₗ[ℍᵐᵒᵖ] V)
            (LinearMap.range ((X : Module.End ℍᵐᵒᵖ V) ^ n)) :=
          ⟨(R ^ k) ((X ^ n) w), hw1, rfl⟩
        rw [hR_step n] at hw2
        simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
          ContinuousLinearMap.toLinearMap_mul, Function.comp_apply] using hw ▸ hw2
      · intro hv
        have hv' : v ∈ Submodule.map (R : V →ₗ[ℍᵐᵒᵖ] V)
            (LinearMap.range ((X : Module.End ℍᵐᵒᵖ V) ^ n)) := by
          rwa [hR_step n]
        obtain ⟨y, hy, hyr⟩ := hv'
        obtain ⟨w, hw⟩ := (ih y).mpr hy
        refine ⟨w, ?_⟩
        change (R * (R ^ k)) ((X ^ n) w) = v
        change R ((R ^ k) ((X ^ n) w)) = v
        have hstep : ((R ^ k) ((X ^ n) w)) = y := hw
        rw [hstep]
        exact hyr
  ext v
  have h1 : (((R * X : V →L[ℍᵐᵒᵖ] V) : Module.End ℍᵐᵒᵖ V) ^ n) =
      (((R ^ n : V →L[ℍᵐᵒᵖ] V) ∘L (X ^ n : V →L[ℍᵐᵒᵖ] V) : V →L[ℍᵐᵒᵖ] V) :
        V →ₗ[ℍᵐᵒᵖ] V) := by
    rw [← ContinuousLinearMap.toLinearMap_pow, hcomm.mul_pow]
    rfl
  rw [h1]
  exact hRn_eq n v

/-- **Lemma (`lem:invar`, ascent invariance)**: if $R \in \mathcal{G}(V)$ commutes with
$X \in \mathcal{B}(V)$, then $\mathrm{asc}(RX) = \mathrm{asc}(X)$. -/
theorem ascent_mul_eq_of_commute_of_isUnit {X R : V →L[ℍᵐᵒᵖ] V} (hR : R ∈ G V)
    (hcomm : Commute R X) :
    Module.End.ascent ((R * X : V →L[ℍᵐᵒᵖ] V) : Module.End ℍᵐᵒᵖ V) =
      Module.End.ascent (X : Module.End ℍᵐᵒᵖ V) := by
  simp only [Module.End.ascent_def, Module.End.hasAscentAt_iff,
    ker_mul_pow_eq_of_commute_of_isUnit hR hcomm]

/-- **Lemma (`lem:invar`, descent invariance)**: if $R \in \mathcal{G}(V)$ commutes with
$X \in \mathcal{B}(V)$, then $\mathrm{dsc}(RX) = \mathrm{dsc}(X)$. -/
theorem descent_mul_eq_of_commute_of_isUnit {X R : V →L[ℍᵐᵒᵖ] V} (hR : R ∈ G V)
    (hcomm : Commute R X) :
    Module.End.descent ((R * X : V →L[ℍᵐᵒᵖ] V) : Module.End ℍᵐᵒᵖ V) =
      Module.End.descent (X : Module.End ℍᵐᵒᵖ V) := by
  simp only [Module.End.descent_def, Module.End.hasDescentAt_iff,
    range_mul_pow_eq_of_commute_of_isUnit hR hcomm]

end Invar

/-! ### 2. Quaternionic Riesz--Schauder theorem (`lem:RS`) -/

section RieszSchauder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

omit [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V] in
private theorem exists_unit_mem_orthogonal_of_ssubset {K₁ K₂ : Submodule ℝ V}
    (hK₁ : IsClosed (K₁ : Set V)) (hsub : K₁ < K₂) :
    ∃ x ∈ K₂, ‖x‖ = 1 ∧ ∀ y ∈ K₁, inner ℝ y x = 0 := by
  have : CompleteSpace K₁ := hK₁.completeSpace_coe
  have : K₁.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K₁
  have hex : ∃ v ∈ K₂, v ∉ K₁ := by
    by_contra hnot
    push Not at hnot
    exact hsub.not_ge hnot
  obtain ⟨v, hvK₂, hvK₁⟩ := hex
  set p : V := K₁.starProjection v
  have hpK₁ : p ∈ K₁ := K₁.coe_mem (K₁.orthogonalProjectionOnto v)
  set z : V := v - p
  have hz_ne : z ≠ 0 := fun hz ↦ hvK₁ (sub_eq_zero.mp hz ▸ hpK₁)
  have hz_orth : z ∈ K₁ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hzK₂ : z ∈ K₂ := K₂.sub_mem hvK₂ (hsub.le hpK₁)
  refine ⟨‖z‖⁻¹ • z, K₂.smul_mem _ hzK₂, ?_, fun y hy ↦ ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  · rw [real_inner_smul_right, real_inner_comm, (K₁.mem_orthogonal' z).mp hz_orth y hy, mul_zero]

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
/-- **Lemma (`lem:RS`, Riesz--Schauder)**: if $B_1 \in \mathcal{B}_0(V)$, then
$\mathrm{id} - B_1 \in \mathfrak{Br}(V)$. -/
theorem one_sub_mem_Br_of_mem_Bo {B₁ : V →L[ℍᵐᵒᵖ] V} (hB₁ : B₁ ∈ Bo V) :
    (1 - B₁ : V →L[ℍᵐᵒᵖ] V) ∈ Br V := by
  set T : V →L[ℍᵐᵒᵖ] V := 1 - B₁
  have hT_eq : T = 1 + (-B₁) := sub_eq_add_neg 1 B₁
  have h1_unit : (1 : V →L[ℍᵐᵒᵖ] V) ∈ G V := isUnit_one
  have h1_F : (1 : V →L[ℍᵐᵒᵖ] V) ∈ F V :=
    R3_W_subset_F (R3_Br_subset_W (R3_G_subset_Br h1_unit))
  have hnegB₁_Bo : (-B₁ : V →L[ℍᵐᵒᵖ] V) ∈ Bo V := by
    simpa only [mem_Bo_iff, FunLike.coe_neg] using hB₁.neg
  have hT_F : T ∈ F V := by
    rw [hT_eq]
    exact R2_add_mem_F_of_isUnit_of_mem_Bo h1_unit hnegB₁_Bo
  have hT_index : T.index = 0 := by
    rw [hT_eq, R2_index_add_of_mem_Bo h1_F hnegB₁_Bo, ContinuousLinearMap.index_def,
      ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, LinearMap.index_id]
  have hTn_F : ∀ n : ℕ, T ^ n ∈ F V := fun n ↦ R2_pow_mem_F hT_F n
  have hTn_index : ∀ n : ℕ, (T ^ n).index = 0 := fun n ↦ by
    rw [R2_index_pow hT_F n, hT_index, mul_zero]
  have hasc : HasFiniteAscent (T : Module.End ℍᵐᵒᵖ V) := by
    by_contra hnot
    rw [hasFiniteAscent_iff] at hnot
    push Not at hnot
    let K (n : ℕ) : Submodule ℝ V :=
      (LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ n)).restrictScalars ℝ
    have hK_closed : ∀ n : ℕ, IsClosed (K n : Set V) := fun n ↦ by
      have heq : (K n : Set V) =
          (LinearMap.ker ((T ^ n : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V) : Set V) := by
        ext v
        change v ∈ LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ n) ↔
          v ∈ LinearMap.ker ((T ^ n : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V)
        rw [← ContinuousLinearMap.toLinearMap_pow]
      rw [heq]
      exact (T ^ n).isClosed_ker
    have hK_strict : ∀ n : ℕ, K n < K (n + 1) := fun n ↦ by
      have hle : K n ≤ K (n + 1) := LinearMap.ker_pow_le_succ (T : Module.End ℍᵐᵒᵖ V) n
      refine lt_of_le_of_ne hle fun heq ↦ hnot n (Submodule.ext fun v ↦ ?_)
      exact Submodule.ext_iff.mp heq v
    have hchoice : ∀ n : ℕ, ∃ x ∈ K (n + 1), ‖x‖ = 1 ∧ ∀ y ∈ K n, inner ℝ y x = 0 :=
      fun n ↦ exists_unit_mem_orthogonal_of_ssubset (hK_closed n) (hK_strict n)
    choose x hxK hx_norm hx_orth using hchoice
    have hpair : ∀ ⦃m n : ℕ⦄, m < n → 1 ≤ ‖B₁ (x n) - B₁ (x m)‖ := by
      intro m n hmn
      set y : V := T (x n) - T (x m) + x m
      have hx_mem_ker : ∀ k : ℕ, (T ^ (k + 1)) (x k) = 0 := fun k ↦ by
        have h := hxK k
        change x k ∈ LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ (k + 1)) at h
        rwa [LinearMap.mem_ker, ← ContinuousLinearMap.toLinearMap_pow] at h
      have hxm_n : (T ^ n) (x m) = 0 := by
        have hle : LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ (m + 1)) ≤
            LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ n) :=
          (T : Module.End ℍᵐᵒᵖ V).iterateKer.monotone hmn
        have hv : x m ∈ LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ n) := hle (hxK m)
        rwa [LinearMap.mem_ker, ← ContinuousLinearMap.toLinearMap_pow] at hv
      have hyn : y ∈ K n := by
        change y ∈ LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ n)
        rw [LinearMap.mem_ker, ← ContinuousLinearMap.toLinearMap_pow]
        change (T ^ n) (T (x n) - T (x m) + x m) = 0
        have hm1 : (T ^ n) (T (x n)) = (T ^ (n + 1)) (x n) := by
          rw [pow_succ]
          rfl
        have hm2 : (T ^ n) (T (x m)) = T ((T ^ n) (x m)) := by
          have heq : (T ^ n) * T = T * (T ^ n) := (pow_succ T n).symm.trans (pow_succ' T n)
          exact DFunLike.congr_fun heq (x m)
        rw [map_add, map_sub, hm1, hm2, hx_mem_ker n, hxm_n, T.map_zero, sub_zero, zero_add]
      have hdiff : x n - y = B₁ (x n) - B₁ (x m) := by
        have hTx : ∀ v : V, T v = v - B₁ v := fun v ↦ rfl
        dsimp only [y]
        rw [hTx (x n), hTx (x m)]
        abel
      have hinner : inner ℝ (x n) y = 0 := by
        rw [real_inner_comm]
        exact hx_orth n y hyn
      have hsq : ‖B₁ (x n) - B₁ (x m)‖ ^ 2 = ‖x n‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [← hdiff, norm_sub_sq_real, hinner, mul_zero, sub_zero]
      have hge1 : 1 ≤ ‖B₁ (x n) - B₁ (x m)‖ ^ 2 := by
        rw [hsq, hx_norm n, one_pow]
        exact le_add_of_nonneg_right (sq_nonneg ‖y‖)
      nlinarith [norm_nonneg (B₁ (x n) - B₁ (x m))]
    have hB₁_comp : IsCompactOperator (B₁.restrictScalars ℝ) := hB₁
    obtain ⟨S, hS_comp, hS_sub⟩ :=
      IsCompactOperator.image_closedBall_subset_compact (𝕜₁ := ℝ) (𝕜₂ := ℝ) hB₁_comp 1
    obtain ⟨z, _, ψ, hψ_strict, hψ_tend⟩ := hS_comp.tendsto_subseq
      (fun n ↦ hS_sub ⟨x n, by simp [hx_norm n], rfl⟩)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hψ_tend.cauchySeq 1 one_pos
    have hlt : ‖B₁ (x (ψ (N + 1))) - B₁ (x (ψ N))‖ < 1 := by
      simpa [dist_eq_norm] using hN (N + 1) (Nat.le_succ N)
    exact hlt.not_ge (hpair (hψ_strict (Nat.lt_succ_self N)))
  have hdsc : HasFiniteDescent (T : Module.End ℍᵐᵒᵖ V) := by
    obtain ⟨m₀, hm₀⟩ := hasc
    refine ⟨m₀, le_antisymm ?_ (LinearMap.range_pow_succ_le (T : Module.End ℍᵐᵒᵖ V) m₀)⟩
    have hker_eq : LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ (m₀ + 1)) =
        LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ m₀) := hm₀.symm
    have hF_m0 : ((T : Module.End ℍᵐᵒᵖ V) ^ m₀).IsFredholmLinearMap := by
      simpa [ContinuousLinearMap.toLinearMap_pow] using hTn_F m₀
    have hF_m1 : ((T : Module.End ℍᵐᵒᵖ V) ^ (m₀ + 1)).IsFredholmLinearMap := by
      simpa [ContinuousLinearMap.toLinearMap_pow] using hTn_F (m₀ + 1)
    have : FiniteDimensional ℍᵐᵒᵖ (LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ m₀)) := hF_m0.1
    have : FiniteDimensional ℍᵐᵒᵖ (LinearMap.ker ((T : Module.End ℍᵐᵒᵖ V) ^ (m₀ + 1))) := hF_m1.1
    have : FiniteDimensional ℍᵐᵒᵖ (V ⧸ LinearMap.range ((T : Module.End ℍᵐᵒᵖ V) ^ m₀)) :=
      hF_m0.2
    have : FiniteDimensional ℍᵐᵒᵖ (V ⧸ LinearMap.range ((T : Module.End ℍᵐᵒᵖ V) ^ (m₀ + 1))) :=
      hF_m1.2
    have hind0 : ((T : Module.End ℍᵐᵒᵖ V) ^ m₀).index = 0 := by
      have h := hTn_index m₀
      rwa [ContinuousLinearMap.index_def, ContinuousLinearMap.toLinearMap_pow] at h
    have hind1 : ((T : Module.End ℍᵐᵒᵖ V) ^ (m₀ + 1)).index = 0 := by
      have h := hTn_index (m₀ + 1)
      rwa [ContinuousLinearMap.index_def, ContinuousLinearMap.toLinearMap_pow] at h
    rw [LinearMap.index_eq_finrank_sub] at hind0 hind1
    have hc_eq : Module.finrank ℍᵐᵒᵖ (V ⧸ LinearMap.range ((T : Module.End ℍᵐᵒᵖ V) ^ (m₀ + 1))) =
        Module.finrank ℍᵐᵒᵖ (V ⧸ LinearMap.range ((T : Module.End ℍᵐᵒᵖ V) ^ m₀)) := by
      rw [hker_eq] at hind1
      omega
    have hsurj := Submodule.factor_surjective
      (LinearMap.range_pow_succ_le (T : Module.End ℍᵐᵒᵖ V) m₀)
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hc_eq).mpr hsurj
    intro y hy
    exact (Submodule.Quotient.mk_eq_zero _).mp
      (hinj (((Submodule.Quotient.mk_eq_zero _).mpr hy).trans (map_zero _).symm))
  exact ⟨hT_F, hasc, hdsc⟩

end RieszSchauder

/-! ### 3. Factorization lemma (`lem:fact`) and stability (`cor:stab`) -/

section Factorization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
/-- **Lemma (`lem:fact`, factorization lemma)**: if $A \in \mathcal{B}(V)$, $K \in \mathcal{B}_0(V)$
commutes with $A$, and $Q_q(A + K)$ is invertible, then $Q_q(A) \in \mathfrak{Br}(V)$. -/
theorem sQuadraticPencil_mem_Br_of_isUnit_add {A K : V →L[ℍᵐᵒᵖ] V} (hK : K ∈ Bo V)
    (hcomm : Commute A K) {q : ℍ} (hR : Quaternion.sQuadraticPencil q (A + K) ∈ G V) :
    Quaternion.sQuadraticPencil q A ∈ Br V := by
  set B : V →L[ℍᵐᵒᵖ] V := Quaternion.sQuadraticPencil q A
  set R : V →L[ℍᵐᵒᵖ] V := Quaternion.sQuadraticPencil q (A + K)
  set K' : V →L[ℍᵐᵒᵖ] V := (2 : ℝ) • (A * K) + K ^ 2 - (2 * q.re) • K
  have hK'_Bo : K' ∈ Bo V := by
    rw [mem_Bo_iff] at hK ⊢
    have h1 : IsCompactOperator (⇑(A * K)) := hK.clm_comp (A.restrictScalars ℝ)
    have h2 : IsCompactOperator (⇑(K ^ 2)) := by
      rw [sq]
      exact hK.clm_comp (K.restrictScalars ℝ)
    have h3 : IsCompactOperator (⇑((2 : ℝ) • (A * K))) := by
      simpa only [FunLike.coe_smul] using h1.smul (2 : ℝ)
    have h4 : IsCompactOperator (⇑((2 * q.re) • K)) := by
      simpa only [FunLike.coe_smul] using hK.smul (2 * q.re)
    have h5 : IsCompactOperator (⇑((2 : ℝ) • (A * K) + K ^ 2)) := h3.add h2
    exact h5.sub h4
  have hpert : R = B + K' := perturbation_identity hcomm q
  have hcomm_K'_A : Commute K' A := by
    have hc1 : Commute (A * K) A := (Commute.refl A).mul_left hcomm.symm
    have hc2 : Commute (K ^ 2) A := (hcomm.symm).pow_left 2
    have hc3 : Commute K A := hcomm.symm
    exact ((hc1.smul_left 2).add_left hc2).sub_left (hc3.smul_left (2 * q.re))
  have hcomm_K'_K : Commute K' K := by
    have hc1 : Commute (A * K) K := (Commute.mul_left hcomm (Commute.refl K))
    have hc2 : Commute (K ^ 2) K := Commute.pow_self K 2
    have hc3 : Commute K K := Commute.refl K
    exact ((hc1.smul_left 2).add_left hc2).sub_left (hc3.smul_left (2 * q.re))
  have hcomm_AK_K' : Commute (A + K) K' := (hcomm_K'_A.symm).add_left hcomm_K'_K.symm
  have hcomm_R_K' : Commute R K' := commute_sQuadraticPencil_of_commute q hcomm_AK_K'
  obtain ⟨u, hu⟩ := hR
  set Rinv : V →L[ℍᵐᵒᵖ] V := u.inv
  have hRRinv : R * Rinv = 1 := hu ▸ u.val_inv
  have hRinvR : Rinv * R = 1 := hu ▸ u.inv_val
  have hcomm_Rinv_K' : Commute Rinv K' := by
    change Rinv * K' = K' * Rinv
    calc Rinv * K' = Rinv * K' * (R * Rinv) := by rw [hRRinv, mul_one]
      _ = Rinv * (K' * R) * Rinv := by simp only [mul_assoc]
      _ = Rinv * (R * K') * Rinv := by rw [hcomm_R_K'.eq]
      _ = (Rinv * R) * (K' * Rinv) := by simp only [mul_assoc]
      _ = K' * Rinv := by rw [hRinvR, one_mul]
  set B₁ : V →L[ℍᵐᵒᵖ] V := Rinv * K'
  have hB₁_Bo : B₁ ∈ Bo V := hK'_Bo.clm_comp (Rinv.restrictScalars ℝ)
  have hcomm_R_B₁ : Commute R B₁ := by
    have hcomm_R_Rinv : Commute R Rinv := hRRinv.trans hRinvR.symm
    exact hcomm_R_Rinv.mul_right hcomm_R_K'
  have hcomm_R_X : Commute R (1 - B₁) := (Commute.one_right R).sub_right hcomm_R_B₁
  have hfactor : R * (1 - B₁) = B := by
    calc R * (1 - B₁) = R - R * (Rinv * K') := by rw [mul_sub, mul_one]
      _ = R - (R * Rinv) * K' := by simp only [mul_assoc]
      _ = R - K' := by rw [hRRinv, one_mul]
      _ = B := by rw [hpert, add_sub_cancel_right]
  have h1B₁_Br : (1 - B₁ : V →L[ℍᵐᵒᵖ] V) ∈ Br V := one_sub_mem_Br_of_mem_Bo hB₁_Bo
  have hR_unit : R ∈ G V := ⟨u, hu⟩
  have hB_F : B ∈ F V := by
    rw [← hfactor]
    exact R2_mul_mem_F (R3_W_subset_F (R3_Br_subset_W (R3_G_subset_Br hR_unit)))
      (R3_W_subset_F (R3_Br_subset_W h1B₁_Br))
  have hB_asc : HasFiniteAscent (B : Module.End ℍᵐᵒᵖ V) := by
    rw [← ascent_lt_top_iff, ← hfactor,
      ascent_mul_eq_of_commute_of_isUnit hR_unit hcomm_R_X, ascent_lt_top_iff]
    exact h1B₁_Br.2.1
  have hB_dsc : HasFiniteDescent (B : Module.End ℍᵐᵒᵖ V) := by
    rw [← descent_lt_top_iff, ← hfactor,
      descent_mul_eq_of_commute_of_isUnit hR_unit hcomm_R_X, descent_lt_top_iff]
    exact h1B₁_Br.2.2
  exact ⟨hB_F, hB_asc, hB_dsc⟩

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
/-- **Corollary (`cor:stab`)**: if $A \in \mathcal{B}(V)$ and $K \in \mathcal{B}_0(V)$ commutes
with $A$, then $\sigma_b^S(A) \subseteq \sigma_S(A + K)$. -/
theorem sigb_subset_sS_add {A K : V →L[ℍᵐᵒᵖ] V} (hK : K ∈ Bo V) (hcomm : Commute A K) :
    sigb A ⊆ sS (A + K) := by
  intro q hq
  by_contra hnot
  have hunit : Quaternion.sQuadraticPencil q (A + K) ∈ G V := by
    rw [sS_def, Quaternion.sSpectrum_def, Set.mem_compl_iff, not_not,
      Quaternion.mem_sResolventSet_iff] at hnot
    exact hnot
  exact hq (sQuadraticPencil_mem_Br_of_isUnit_add hK hcomm hunit)

end Factorization

end Papers.arxiv_2609_10616
