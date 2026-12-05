module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19946.LpBasics

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# `ℓ_1` Unit-Distance Freeness of `sphereTupleInterLp 1 X₀`

Unit-distance freeness of the `ℓ_1` sphere-intersection set `sphereTupleInterLp 1 X₀`
supporting Claim 6 (`main.tex:480-493`) of Didin and Voronov (2026), *"The chromatic number of
Euclidean space with dense color classes"* (`arXiv:2607.19946`), proved via kernel elimination of a
`(2n + 1) × (2n)` rational linear system and sign compatibility on shared sphere centers.

## Main declarations

- `Papers.arxiv_2607_19946.unitDistFreeLp_sphereTupleInter_one`

## Source correspondence

- `main.tex:480-493` (Claim 6, `p = 1` case): `unitDistFreeLp_sphereTupleInter_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open scoped ENNReal

section LpOneUnitDistFree

private lemma exists_rat_signs_dist_one_one {n : ℕ} {u v : PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hd : Dist.dist u v = 1) :
    ∃ σ : Fin n → ℚ, (∀ i : Fin n, σ i = 1 ∨ σ i = -1) ∧
      ∑ i : Fin n, (σ i : ℝ) * (u i - v i) = 1 := by
  have hp_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  rw [PiLp.dist_eq_sum hp_pos] at hd
  simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, Real.dist_eq] at hd
  refine ⟨fun i ↦ if v i ≤ u i then 1 else -1, fun i ↦ by dsimp only; split_ifs <;> simp, ?_⟩
  rw [← hd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  split_ifs with h
  · simp [abs_of_nonneg (sub_nonneg.mpr h)]
  · simp [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]

/-- If the indexed coordinates of `X₀ ⊆ PiLp 1 (Fin n → ℝ)` are algebraically independent over
`ℚ`, then `sphereTupleInterLp 1 X₀` is unit-distance-free in the `ℓ_1`-metric. -/
theorem unitDistFreeLp_sphereTupleInter_one {n : ℕ}
    {X₀ : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀)) :
    ∀ ⦃y₁ y₂ : PiLp 1 (fun _ : Fin n ↦ ℝ)⦄,
      y₁ ∈ sphereTupleInterLp 1 X₀ → y₂ ∈ sphereTupleInterLp 1 X₀ → Dist.dist y₁ y₂ ≠ 1 := by
  classical
  intro y₁ y₂ hy₁ hy₂ hd12
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : y₁ = y₂ := Subsingleton.elim y₁ y₂
    simp at hd12
  rw [mem_sphereTupleInterLp_iff] at hy₁ hy₂
  rcases hy₁ with ⟨x₁, hx₁_inj, hx₁_mem, hx₁_d⟩
  rcases hy₂ with ⟨x₂, hx₂_inj, hx₂_mem, hx₂_d⟩
  have hσ₁_ex : ∀ j : Fin n, ∃ σ : Fin n → ℚ,
      (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∑ i : Fin n, (σ i : ℝ) * (y₁ i - x₁ j i) = 1 := fun j ↦
    exists_rat_signs_dist_one_one (by rw [_root_.dist_comm]; exact hx₁_d j)
  have hσ₂_ex : ∀ j : Fin n, ∃ σ : Fin n → ℚ,
      (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∑ i : Fin n, (σ i : ℝ) * (y₂ i - x₂ j i) = 1 := fun j ↦
    exists_rat_signs_dist_one_one (by rw [_root_.dist_comm]; exact hx₂_d j)
  choose σ₁ hσ₁_sign hσ₁_eq using hσ₁_ex
  choose σ₂ hσ₂_sign hσ₂_eq using hσ₂_ex
  obtain ⟨τ, _, hτ_eq⟩ := exists_rat_signs_dist_one_one hd12
  let i₀ : Fin n := ⟨0, hn⟩
  let Φ : ((Fin n → ℚ) × (Fin n → ℚ) × ℚ) →ₗ[ℚ] ((Fin n → ℚ) × (Fin n → ℚ)) :=
    { toFun := fun v ↦
        (fun i ↦ ∑ j : Fin n, v.1 j * σ₁ j i + v.2.2 * τ i,
         fun i ↦ ∑ j : Fin n, v.2.1 j * σ₂ j i - v.2.2 * τ i)
      map_add' := fun u v ↦ by
        ext i <;> simp [Finset.sum_add_distrib, add_mul] <;> ring
      map_smul' := fun c v ↦ by
        ext i <;> dsimp
        · rw [mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
          · ring
        · rw [mul_sub, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
          · ring }
  have hker_nontriv : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
    have hle := Φ.finrank_le_finrank_of_injective hinj
    have h1 : Module.finrank ℚ ((Fin n → ℚ) × (Fin n → ℚ) × ℚ) = 2 * n + 1 := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
      ring
    have h2 : Module.finrank ℚ ((Fin n → ℚ) × (Fin n → ℚ)) = 2 * n := by
      rw [Module.finrank_prod, Module.finrank_fin_fun]
      ring
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
  rw [LinearMap.mem_ker] at hv_ker
  rcases v with ⟨α, β, γ⟩
  have hker₁ : ∀ i : Fin n, ∑ j : Fin n, α j * σ₁ j i + γ * τ i = 0 := fun i ↦
    congrFun (congrArg Prod.fst hv_ker) i
  have hker₂ : ∀ i : Fin n, ∑ j : Fin n, β j * σ₂ j i - γ * τ i = 0 := fun i ↦
    congrFun (congrArg Prod.snd hv_ker) i
  let mkVar : ∀ (x : PiLp 1 (fun _ : Fin n ↦ ℝ)), x ∈ X₀ → Fin n →
      ↥(WithLp.ofLp '' X₀) × Fin n :=
    fun x hx i ↦ (⟨WithLp.ofLp x, ⟨x, hx, rfl⟩⟩, i)
  have heval_zero : ∀ P : MvPolynomial (↥(WithLp.ofLp '' X₀) × Fin n) ℚ,
      MvPolynomial.aeval (fun q : ↥(WithLp.ofLp '' X₀) × Fin n ↦ (q.1 : Fin n → ℝ) q.2) P = 0 →
      P = 0 :=
    fun P hP ↦ algebraicIndependent_iff.mp hXi P hP
  by_cases hγ : γ = 0
  · have hαβ : α ≠ 0 ∨ β ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hv_ne (Prod.ext hnone.1 (Prod.ext hnone.2 hγ))
    rcases hαβ with hα | hβ
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, α j₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hα (funext h)
      have hker₁' : ∀ i : Fin n, ∑ j : Fin n, α j * σ₁ j i = 0 := fun i ↦ by
        simpa [hγ] using hker₁ i
      let P : MvPolynomial (↥(WithLp.ofLp '' X₀) × Fin n) ℚ :=
        ∑ j : Fin n, MvPolynomial.C (α j) *
          (∑ i : Fin n, MvPolynomial.C (σ₁ j i) * MvPolynomial.X (mkVar (x₁ j) (hx₁_mem j) i) + 1)
      have hP_eval : MvPolynomial.aeval
          (fun q : ↥(WithLp.ofLp '' X₀) × Fin n ↦ (q.1 : Fin n → ℝ) q.2) P = 0 := by
        simp only [P, mkVar, map_sum, map_mul, map_add, map_one, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, eq_ratCast]
        have hstep : ∀ j : Fin n,
            ∑ i : Fin n, (σ₁ j i : ℝ) * x₁ j i + 1 = ∑ i : Fin n, (σ₁ j i : ℝ) * y₁ i := by
          intro j
          have h := hσ₁_eq j
          simp only [mul_sub, Finset.sum_sub_distrib] at h
          linarith
        simp_rw [hstep, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hsum_coeff : ∑ j : Fin n, (α j : ℝ) * (σ₁ j i : ℝ) = 0 := by
          exact_mod_cast hker₁' i
        simp_rw [← Finset.sum_mul]
        rw [hsum_coeff, zero_mul]
      have hP0 := heval_zero P hP_eval
      let v₀ := mkVar (x₁ j₀) (hx₁_mem j₀) i₀
      have hcoeff : P.coeff (Finsupp.single v₀ 1) = α j₀ * σ₁ j₀ i₀ := by
        simp only [P, mul_add, mul_one, Finset.mul_sum, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
        have hsingle : ∀ j : Fin n,
            (MvPolynomial.C (α j)).coeff (Finsupp.single v₀ 1) = 0 := fun j ↦ by
          rw [MvPolynomial.coeff_C, ite_eq_right]
          intro h
          have hv := DFunLike.congr_fun h v₀
          simp at hv
        simp_rw [hsingle, add_zero, ← mul_assoc, MvPolynomial.coeff_X]
        rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single i₀]
          · simp [v₀]
          · intro i _ hi
            rw [ite_eq_right, mul_zero]
            intro heq
            exact hi (congrArg Prod.snd (Finsupp.single_left_injective one_ne_zero heq))
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        · intro j _ hj
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [ite_eq_right, mul_zero]
          intro heq
          exact hj (hx₁_inj (WithLp.ofLp_injective 1
            (congrArg (fun q ↦ q.1.1) (Finsupp.single_left_injective one_ne_zero heq))))
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      have h0 : α j₀ * σ₁ j₀ i₀ = 0 := by
        rw [← hcoeff, hP0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hσ_ne : σ₁ j₀ i₀ ≠ 0 := by rcases hσ₁_sign j₀ i₀ with h | h <;> rw [h] <;> norm_num
      exact hj₀ ((mul_eq_zero.mp h0).resolve_right hσ_ne)
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, β j₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hβ (funext h)
      have hker₂' : ∀ i : Fin n, ∑ j : Fin n, β j * σ₂ j i = 0 := fun i ↦ by
        simpa [hγ] using hker₂ i
      let P : MvPolynomial (↥(WithLp.ofLp '' X₀) × Fin n) ℚ :=
        ∑ j : Fin n, MvPolynomial.C (β j) *
          (∑ i : Fin n, MvPolynomial.C (σ₂ j i) * MvPolynomial.X (mkVar (x₂ j) (hx₂_mem j) i) + 1)
      have hP_eval : MvPolynomial.aeval
          (fun q : ↥(WithLp.ofLp '' X₀) × Fin n ↦ (q.1 : Fin n → ℝ) q.2) P = 0 := by
        simp only [P, mkVar, map_sum, map_mul, map_add, map_one, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, eq_ratCast]
        have hstep : ∀ j : Fin n,
            ∑ i : Fin n, (σ₂ j i : ℝ) * x₂ j i + 1 = ∑ i : Fin n, (σ₂ j i : ℝ) * y₂ i := by
          intro j
          have h := hσ₂_eq j
          simp only [mul_sub, Finset.sum_sub_distrib] at h
          linarith
        simp_rw [hstep, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hsum_coeff : ∑ j : Fin n, (β j : ℝ) * (σ₂ j i : ℝ) = 0 := by
          exact_mod_cast hker₂' i
        simp_rw [← Finset.sum_mul]
        rw [hsum_coeff, zero_mul]
      have hP0 := heval_zero P hP_eval
      let v₀ := mkVar (x₂ j₀) (hx₂_mem j₀) i₀
      have hcoeff : P.coeff (Finsupp.single v₀ 1) = β j₀ * σ₂ j₀ i₀ := by
        simp only [P, mul_add, mul_one, Finset.mul_sum, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
        have hsingle : ∀ j : Fin n,
            (MvPolynomial.C (β j)).coeff (Finsupp.single v₀ 1) = 0 := fun j ↦ by
          rw [MvPolynomial.coeff_C, ite_eq_right]
          intro h
          have hv := DFunLike.congr_fun h v₀
          simp at hv
        simp_rw [hsingle, add_zero, ← mul_assoc, MvPolynomial.coeff_X]
        rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single i₀]
          · simp [v₀]
          · intro i _ hi
            rw [ite_eq_right, mul_zero]
            intro heq
            exact hi (congrArg Prod.snd (Finsupp.single_left_injective one_ne_zero heq))
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        · intro j _ hj
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [ite_eq_right, mul_zero]
          intro heq
          exact hj (hx₂_inj (WithLp.ofLp_injective 1
            (congrArg (fun q ↦ q.1.1) (Finsupp.single_left_injective one_ne_zero heq))))
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      have h0 : β j₀ * σ₂ j₀ i₀ = 0 := by
        rw [← hcoeff, hP0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hσ_ne : σ₂ j₀ i₀ ≠ 0 := by rcases hσ₂_sign j₀ i₀ with h | h <;> rw [h] <;> norm_num
      exact hj₀ ((mul_eq_zero.mp h0).resolve_right hσ_ne)
  · let P : MvPolynomial (↥(WithLp.ofLp '' X₀) × Fin n) ℚ :=
      ∑ j : Fin n, MvPolynomial.C (α j) *
          (∑ i : Fin n, MvPolynomial.C (σ₁ j i) * MvPolynomial.X (mkVar (x₁ j) (hx₁_mem j) i) + 1) +
      ∑ j : Fin n, MvPolynomial.C (β j) *
          (∑ i : Fin n, MvPolynomial.C (σ₂ j i) * MvPolynomial.X (mkVar (x₂ j) (hx₂_mem j) i) + 1) +
      MvPolynomial.C γ
    have hP_eval : MvPolynomial.aeval
        (fun q : ↥(WithLp.ofLp '' X₀) × Fin n ↦ (q.1 : Fin n → ℝ) q.2) P = 0 := by
      simp only [P, mkVar, map_add, map_sum, map_mul, map_one, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, eq_ratCast]
      have h1 : ∀ j : Fin n,
          ∑ i : Fin n, (σ₁ j i : ℝ) * x₁ j i + 1 = ∑ i : Fin n, (σ₁ j i : ℝ) * y₁ i := by
        intro j
        have h := hσ₁_eq j
        simp only [mul_sub, Finset.sum_sub_distrib] at h
        linarith
      have h2 : ∀ j : Fin n,
          ∑ i : Fin n, (σ₂ j i : ℝ) * x₂ j i + 1 = ∑ i : Fin n, (σ₂ j i : ℝ) * y₂ i := by
        intro j
        have h := hσ₂_eq j
        simp only [mul_sub, Finset.sum_sub_distrib] at h
        linarith
      simp_rw [h1, h2, Finset.mul_sum, ← mul_assoc]
      have hswap₁ : ∑ j : Fin n, ∑ i : Fin n, (α j : ℝ) * (σ₁ j i : ℝ) * y₁ i =
          ∑ i : Fin n, (-(γ : ℝ) * (τ i : ℝ)) * y₁ i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hk : (∑ j : Fin n, (α j : ℝ) * (σ₁ j i : ℝ)) = -(γ : ℝ) * (τ i : ℝ) := by
          have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hker₁ i)
          push_cast at this
          linarith
        simp_rw [← Finset.sum_mul, hk]
      have hswap₂ : ∑ j : Fin n, ∑ i : Fin n, (β j : ℝ) * (σ₂ j i : ℝ) * y₂ i =
          ∑ i : Fin n, ((γ : ℝ) * (τ i : ℝ)) * y₂ i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hk : (∑ j : Fin n, (β j : ℝ) * (σ₂ j i : ℝ)) = (γ : ℝ) * (τ i : ℝ) := by
          have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hker₂ i)
          push_cast at this
          linarith
        simp_rw [← Finset.sum_mul, hk]
      rw [hswap₁, hswap₂]
      have hdiff : ∑ i : Fin n, -(γ : ℝ) * (τ i : ℝ) * y₁ i +
          ∑ i : Fin n, (γ : ℝ) * (τ i : ℝ) * y₂ i =
          -(γ : ℝ) * ∑ i : Fin n, (τ i : ℝ) * (y₁ i - y₂ i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hdiff, hτ_eq]
      ring
    have hP0 := heval_zero P hP_eval
    have hconst : ∑ j : Fin n, α j + ∑ j : Fin n, β j + γ = 0 := by
      have hc := congrArg (fun q : MvPolynomial _ ℚ ↦ q.coeff 0) hP0
      have hP_c : P.coeff 0 = ∑ j : Fin n, α j + ∑ j : Fin n, β j + γ := by
        simp only [P, mul_add, mul_one, Finset.mul_sum, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
          ite_true, MvPolynomial.coeff_X]
        simp
      rwa [hP_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hnot_opp : ∀ (j₁ j₂ : Fin n), x₁ j₁ = x₂ j₂ → σ₂ j₂ ≠ -σ₁ j₁ := by
      intro j₁ j₂ hxeq hneg
      have hsum2 : ∑ i : Fin n, (σ₁ j₁ i : ℝ) * (y₁ i - y₂ i) = 2 := by
        have hsum_eq : ∑ i : Fin n, (σ₁ j₁ i : ℝ) * (y₁ i - y₂ i) =
            ∑ i : Fin n, (σ₁ j₁ i : ℝ) * (y₁ i - x₁ j₁ i) +
              ∑ i : Fin n, (σ₂ j₂ i : ℝ) * (y₂ i - x₂ j₂ i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hxi : x₂ j₂ i = x₁ j₁ i := congrArg (fun p : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ p i)
            hxeq.symm
          have hsi : σ₂ j₂ i = -σ₁ j₁ i := congrFun hneg i
          rw [hxi, hsi]
          push_cast
          ring
        rw [hsum_eq, hσ₁_eq j₁, hσ₂_eq j₂]
        norm_num
      have hle1 : ∑ i : Fin n, (σ₁ j₁ i : ℝ) * (y₁ i - y₂ i) ≤ 1 := by
        have hp_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
        have hd_sum : ∑ i : Fin n, |y₁ i - y₂ i| = 1 := by
          rw [PiLp.dist_eq_sum hp_pos] at hd12
          simpa [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, Real.dist_eq] using hd12
        calc ∑ i : Fin n, (σ₁ j₁ i : ℝ) * (y₁ i - y₂ i)
            ≤ ∑ i : Fin n, |(σ₁ j₁ i : ℝ) * (y₁ i - y₂ i)| :=
              Finset.sum_le_sum fun i _ ↦ le_abs_self _
          _ = ∑ i : Fin n, |y₁ i - y₂ i| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [abs_mul]
              rcases hσ₁_sign j₁ i with h | h <;> rw [h] <;> simp
          _ = 1 := hd_sum
      linarith
    have hcoeff_single : ∀ (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (hx : x ∈ X₀) (i : Fin n),
        P.coeff (Finsupp.single (mkVar x hx i) 1) =
          (∑ j : Fin n, if x₁ j = x then α j * σ₁ j i else 0) +
          (∑ j : Fin n, if x₂ j = x then β j * σ₂ j i else 0) := by
      intro x hx i
      simp only [P, mul_add, mul_one, Finset.mul_sum, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
        MvPolynomial.coeff_X]
      have h0 : Finsupp.single (mkVar x hx i) 1 ≠ (0 : ↥(WithLp.ofLp '' X₀) × Fin n →₀ ℕ) := by
        simp
      simp only [h0.symm, ite_false, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : x₁ j = x
        · subst hj
          rw [ite_eq_left rfl, Finset.sum_eq_single i]
          · simp
          · intro i' _ hi'
            rw [ite_eq_right, mul_zero, mul_zero]
            intro heq
            exact hi' (congrArg Prod.snd (Finsupp.single_left_injective one_ne_zero heq))
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [ite_eq_right hj]
          refine Finset.sum_eq_zero fun i' _ ↦ ?_
          rw [ite_eq_right, mul_zero, mul_zero]
          intro heq
          exact hj (WithLp.ofLp_injective 1
            (congrArg (fun q ↦ q.1.1) (Finsupp.single_left_injective one_ne_zero heq)))
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : x₂ j = x
        · subst hj
          rw [ite_eq_left rfl, Finset.sum_eq_single i]
          · simp
          · intro i' _ hi'
            rw [ite_eq_right, mul_zero, mul_zero]
            intro heq
            exact hi' (congrArg Prod.snd (Finsupp.single_left_injective one_ne_zero heq))
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [ite_eq_right hj]
          refine Finset.sum_eq_zero fun i' _ ↦ ?_
          rw [ite_eq_right, mul_zero, mul_zero]
          intro heq
          exact hj (WithLp.ofLp_injective 1
            (congrArg (fun q ↦ q.1.1) (Finsupp.single_left_injective one_ne_zero heq)))
    have hα_nonshared : ∀ j : Fin n, x₁ j ∉ Set.range x₂ → α j = 0 := by
      intro j hnot
      have hc := congrArg (fun q : MvPolynomial _ ℚ ↦
        q.coeff (Finsupp.single (mkVar (x₁ j) (hx₁_mem j) i₀) 1)) hP0
      rw [hcoeff_single (x₁ j) (hx₁_mem j) i₀, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        at hc
      have h1 : (∑ j' : Fin n, if x₁ j' = x₁ j then α j' * σ₁ j' i₀ else 0) = α j * σ₁ j i₀ := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; rw [ite_eq_right (fun heq ↦ hj' (hx₁_inj heq))]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have h2 : (∑ j' : Fin n, if x₂ j' = x₁ j then β j' * σ₂ j' i₀ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        rw [ite_eq_right (fun heq ↦ hnot ⟨j', heq⟩)]
      rw [h1, h2, add_zero] at hc
      have hσ_ne : σ₁ j i₀ ≠ 0 := by rcases hσ₁_sign j i₀ with h | h <;> rw [h] <;> norm_num
      exact (mul_eq_zero.mp hc).resolve_right hσ_ne
    have hβ_nonshared : ∀ j : Fin n, x₂ j ∉ Set.range x₁ → β j = 0 := by
      intro j hnot
      have hc := congrArg (fun q : MvPolynomial _ ℚ ↦
        q.coeff (Finsupp.single (mkVar (x₂ j) (hx₂_mem j) i₀) 1)) hP0
      rw [hcoeff_single (x₂ j) (hx₂_mem j) i₀, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        at hc
      have h1 : (∑ j' : Fin n, if x₁ j' = x₂ j then α j' * σ₁ j' i₀ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        rw [ite_eq_right (fun heq ↦ hnot ⟨j', heq⟩)]
      have h2 : (∑ j' : Fin n, if x₂ j' = x₂ j then β j' * σ₂ j' i₀ else 0) = β j * σ₂ j i₀ := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; rw [ite_eq_right (fun heq ↦ hj' (hx₂_inj heq))]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [h1, h2, zero_add] at hc
      have hσ_ne : σ₂ j i₀ ≠ 0 := by rcases hσ₂_sign j i₀ with h | h <;> rw [h] <;> norm_num
      exact (mul_eq_zero.mp hc).resolve_right hσ_ne
    have hshared : ∀ j₁ j₂ : Fin n, x₁ j₁ = x₂ j₂ → α j₁ + β j₂ = 0 := by
      intro j₁ j₂ hxeq
      have hrel : ∀ i : Fin n, α j₁ * σ₁ j₁ i + β j₂ * σ₂ j₂ i = 0 := by
        intro i
        have hc := congrArg (fun q : MvPolynomial _ ℚ ↦
          q.coeff (Finsupp.single (mkVar (x₁ j₁) (hx₁_mem j₁) i) 1)) hP0
        rw [hcoeff_single (x₁ j₁) (hx₁_mem j₁) i, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          at hc
        have h1 : (∑ j' : Fin n, if x₁ j' = x₁ j₁ then α j' * σ₁ j' i else 0) =
            α j₁ * σ₁ j₁ i := by
          rw [Finset.sum_eq_single j₁]
          · simp
          · intro j' _ hj'; rw [ite_eq_right (fun heq ↦ hj' (hx₁_inj heq))]
          · intro hj; exact absurd (Finset.mem_univ j₁) hj
        have h2 : (∑ j' : Fin n, if x₂ j' = x₁ j₁ then β j' * σ₂ j' i else 0) =
            β j₂ * σ₂ j₂ i := by
          rw [Finset.sum_eq_single j₂]
          · simp [hxeq]
          · intro j' _ hj'; rw [ite_eq_right (fun heq ↦ hj' (hx₂_inj (heq.trans hxeq)))]
          · intro hj; exact absurd (Finset.mem_univ j₂) hj
        rwa [h1, h2] at hc
      have hsq : α j₁ ^ 2 = β j₂ ^ 2 := by
        have hi0 := hrel i₀
        have h1 : (α j₁ * σ₁ j₁ i₀) ^ 2 = α j₁ ^ 2 := by
          rcases hσ₁_sign j₁ i₀ with h | h <;> rw [h] <;> ring
        have h2 : (β j₂ * σ₂ j₂ i₀) ^ 2 = β j₂ ^ 2 := by
          rcases hσ₂_sign j₂ i₀ with h | h <;> rw [h] <;> ring
        have heq : α j₁ * σ₁ j₁ i₀ = -(β j₂ * σ₂ j₂ i₀) := eq_neg_of_add_eq_zero_left hi0
        calc α j₁ ^ 2 = (α j₁ * σ₁ j₁ i₀) ^ 2 := h1.symm
          _ = (-(β j₂ * σ₂ j₂ i₀)) ^ 2 := by rw [heq]
          _ = (β j₂ * σ₂ j₂ i₀) ^ 2 := neg_sq _
          _ = β j₂ ^ 2 := h2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
      · by_cases hα0 : α j₁ = 0
        · rw [hα0] at heq ⊢
          linarith
        · exfalso
          refine hnot_opp j₁ j₂ hxeq ?_
          ext i
          have hi := hrel i
          rw [heq] at hi
          have hβ0 : β j₂ ≠ 0 := heq ▸ hα0
          have hsumσ : σ₁ j₁ i + σ₂ j₂ i = 0 := by
            have hfac : β j₂ * (σ₁ j₁ i + σ₂ j₂ i) = 0 := by linarith
            exact (mul_eq_zero.mp hfac).resolve_left hβ0
          exact eq_neg_of_add_eq_zero_right hsumσ
      · linarith
    have hsum_zero : ∑ j : Fin n, α j + ∑ j : Fin n, β j = 0 := by
      let S₁ : Finset (Fin n) := Finset.univ.filter (fun j ↦ x₁ j ∈ Set.range x₂)
      let S₂ : Finset (Fin n) := Finset.univ.filter (fun j ↦ x₂ j ∈ Set.range x₁)
      have hα_sub : ∑ j : Fin n, α j = ∑ j ∈ S₁, α j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x₁ j ∈ Set.range x₂) α]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ x₁ j ∈ Set.range x₂), α j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hα_nonshared j (Finset.mem_filter.mp hj).2
        rw [h0, add_zero]
      have hβ_sub : ∑ j : Fin n, β j = ∑ j ∈ S₂, β j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x₂ j ∈ Set.range x₁) β]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ x₂ j ∈ Set.range x₁), β j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hβ_nonshared j (Finset.mem_filter.mp hj).2
        rw [h0, add_zero]
      rw [hα_sub, hβ_sub]
      have hβ_eq : ∑ j ∈ S₁, (-α j) = ∑ j ∈ S₂, β j := by
        refine Finset.sum_bij' (s := S₁) (t := S₂)
          (i := fun j₁ hj₁ ↦ ((Finset.mem_filter.mp hj₁).2).choose)
          (j := fun j₂ hj₂ ↦ ((Finset.mem_filter.mp hj₂).2).choose)
          ?_ ?_ ?_ ?_ ?_
        · intro j₁ hj₁
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₁, ?_⟩⟩
          exact ((Finset.mem_filter.mp hj₁).2).choose_spec.symm
        · intro j₂ hj₂
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₂, ?_⟩⟩
          exact ((Finset.mem_filter.mp hj₂).2).choose_spec.symm
        · intro j₁ hj₁
          have hspec1 := ((Finset.mem_filter.mp hj₁).2).choose_spec
          have hmem2 : ((Finset.mem_filter.mp hj₁).2).choose ∈ S₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₁, hspec1.symm⟩⟩
          have hspec2 := ((Finset.mem_filter.mp hmem2).2).choose_spec
          exact hx₁_inj (hspec2.trans hspec1)
        · intro j₂ hj₂
          have hspec1 := ((Finset.mem_filter.mp hj₂).2).choose_spec
          have hmem1 : ((Finset.mem_filter.mp hj₂).2).choose ∈ S₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₂, hspec1.symm⟩⟩
          have hspec2 := ((Finset.mem_filter.mp hmem1).2).choose_spec
          exact hx₂_inj (hspec2.trans hspec1)
        · intro j₁ hj₁
          have hspec1 := ((Finset.mem_filter.mp hj₁).2).choose_spec
          have hsum := hshared j₁ ((Finset.mem_filter.mp hj₁).2).choose hspec1.symm
          linarith
      rw [← hβ_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ by ring
    exact hγ (by linarith)

end LpOneUnitDistFree

end Papers.arxiv_2607_19946
