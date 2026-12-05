module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanya Li, "Diffeomorphism Invariance of
   the Favre-Filtered Compressible Navier--Stokes System under Spacetime Dilation",
   arXiv:2609.11566, https://arxiv.org/abs/2609.11566. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11566.DiffeomorphismInvariance
public import PaperLib.Analysis.LocallyConvex.KoetheSpace

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Genuine-Carrier Counterexamples and Intended-Domain Witnesses

Compiling genuine-carrier counterexamples for all 7 statement discrepancies recorded in
`README.md#formalization-notes`, together with non-trivial steady and unsteady LES solution
witnesses for `Papers.«arxiv-2609.11566»`.

## Main declarations

- `counterexample_nonlinear_seminorm_bound`: nonlinear continuous map violating finite-seminorm
  boundedness (Definition 1.1).
- `counterexample_section_infinite_dim_base`: non-Fréchet smooth section space over `ℓ²(ℕ, ℝ)`
  (Proposition 1.5(4)).
- `counterexample_pointwise_deriv_not_local_diffeo`: Bastiani `C^∞` tame map
  `f(x)_n = x_n - n x_0 x_n` on the tame Fréchet sequence space `s(ℕ)` with proved norm property,
  tame smoothing operators, degree-1 tame map/derivative bounds, and `Df(0) = id`, failing local
  injectivity near `0` (Proposition 1.5(5)).
- `counterexample_residual_codomain_dim_three`: dimension obstruction between `ℝ⁵` and `ℝ³`
  (Definition 1.8).
- `counterexample_noninvariant_domain_dilation`: non-invariance of `(1, 2) × ℝ³` under `ϕ_2`
  (Definition 2.1 & Theorem 2.2).
- `counterexampleConfig`, `counterexample_unaugmented_equivariance_fails`,
  `unsteadySourceConfig`, `unsteadySourceConfig_mem_lesSolutionSet`,
  `counterexample_unaugmented_solution_not_preserved`: failure of unaugmented equivariance and
  solution preservation when `Q̇ω ≠ 0` and `L = 2 ≠ 1` (Proposition 4.5, Theorem 4.7,
  Theorem 5.1(iv)–(vi)).
- `counterexample_lieDeriv_energy_sign`: sign refutation for `-R_4 - Q̇ω` vs `-R_4 + Q̇ω`
  (Proposition 6.1).
- `nontrivialLesSolution`, `nontrivialLesSolution_mem_solutionSet`,
  `unsteadySourceConfig_mem_augmentedSolutionSet`: intended-domain non-vacuity witnesses.

## Source correspondence

- `diffeomorphism_one.tex` and
  `README.md#formalization-notes`: companion disproofs and non-vacuity witnesses for Sections
  1–6.
-/

@[expose] public section

noncomputable section

open Filter LocallyConvex Set TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_2609_11566

/-! ### Genuine-Carrier Counterexamples & Intended-Domain Non-Vacuity Witnesses -/

/-- **Counterexample to nonlinear seminorm boundedness**: the constant map `fun _ : ℝ ↦ (1 : ℝ)`
between real Fréchet spaces is continuous, yet violates `‖f(v)‖ ≤ C * ‖v‖` at `v = 0` for every
`C > 0`. -/
theorem counterexample_nonlinear_seminorm_bound :
    ∃ f : ℝ → ℝ, Continuous f ∧ ¬ ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ‖f v‖ ≤ C * ‖v‖ := by
  refine ⟨fun _ ↦ 1, continuous_const, ?_⟩
  rintro ⟨C, _, hC⟩
  have h0 := hC 0
  norm_num at h0

/-- **Counterexample over infinite-dimensional base manifolds**: for the separable Hilbert/Fréchet
base space `X = ℓ²(ℕ, ℝ)`, the smooth section space `C^∞(X, ℝ) = SmoothMap ⊤ ℝ` is not a
Fréchet space. -/
theorem counterexample_section_infinite_dim_base :
    ¬ IsFrechetSpace ℝ (SmoothMap (⊤ : Opens (lp (fun _ : ℕ ↦ ℝ) 2)) ℝ) := by
  have : Nonempty (⊤ : Opens (lp (fun _ : ℕ ↦ ℝ) 2)) := ⟨⟨0, Set.mem_univ 0⟩⟩
  exact SmoothMap.not_isFrechetSpace_lp_two ℝ ⊤ ℝ

private abbrev RapidSeqSpace : Type :=
  KoetheSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix

private lemma rapidSeqSpace_coord_abs_le (x : RapidSeqSpace) (n : ℕ) :
    |x n| ≤ KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x := by
  have hle := lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0)
    (KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x) n
  have hcoord : KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x n =
      x n := by
    have h0 : KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x n =
        (rapidlyDecreasingMatrix n 0 : ℝ) * x n :=
      KoetheSpace.weightMap_apply_coord ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
        rapidlyDecreasingMatrix 0 x n
    have h1 : (rapidlyDecreasingMatrix n 0 : ℝ) * x n = x n := by
      rw [rapidlyDecreasingMatrix_apply, pow_zero, one_mul]
    exact h0.trans h1
  calc |x n|
      = ‖x n‖ := (Real.norm_eq_abs (x n)).symm
    _ = ‖KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x n‖ :=
        congrArg norm hcoord.symm
    _ ≤ ‖KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x‖ := hle
    _ = KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x := rfl

/-- Mode-coupled bilinear map `(x, y) ↦ (n ↦ -n * x 0 * y n)` on the rapidly decreasing Fréchet
sequence space `s(ℕ) := KoetheSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix`. -/
private def koetheCoupledBilin :
    RapidSeqSpace →ₗ[ℝ] RapidSeqSpace →ₗ[ℝ] RapidSeqSpace where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun n ↦ -(n : ℝ) * x 0 * y n
          mem' := fun k ↦ by
            let w : lp (fun _ : ℕ ↦ ℝ) 1 :=
              (KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x) •
                KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
                  rapidlyDecreasingMatrix (k + 1) y
            have hdom : ∀ n : ℕ, ‖((rapidlyDecreasingMatrix n k : ℝ)) * (-(n : ℝ) * x 0 * y n)‖ ≤
                ‖w n‖ := fun n ↦ by
              have hw : w n =
                  (KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x) *
                    (((n : ℝ) + 1) ^ (k + 1) * y n) :=
                congrArg
                  ((KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
                    rapidlyDecreasingMatrix 0 x) * ·)
                  (KoetheSpace.weightMap_apply_coord ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
                    rapidlyDecreasingMatrix (k + 1) y n)
              rw [rapidlyDecreasingMatrix_apply, Real.norm_eq_abs, Real.norm_eq_abs]
              have hx0 : |x 0| ≤
                  KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x :=
                rapidSeqSpace_coord_abs_le x 0
              have hn0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ k := by positivity
              have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
              calc |((n : ℝ) + 1) ^ k * (-(n : ℝ) * x 0 * y n)|
                  = ((n : ℝ) + 1) ^ k * (n : ℝ) * |x 0| * |y n| := by
                      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hn0,
                        abs_of_nonneg (Nat.cast_nonneg n)]
                      ring
                _ ≤ ((n : ℝ) + 1) ^ k * ((n : ℝ) + 1) *
                      KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x *
                      |y n| := by
                      gcongr
                _ = |KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x *
                      (((n : ℝ) + 1) ^ (k + 1) * y n)| := by
                      rw [pow_succ, abs_mul, abs_mul, abs_of_nonneg (apply_nonneg _ x),
                        abs_of_nonneg (mul_nonneg hn0 (by positivity))]
                      ring
                _ = |w n| := congrArg abs hw.symm
            obtain ⟨z, hz, _⟩ := IsSolidBanachSequenceSpace.solid (𝕜 := ℝ) w
              (fun n ↦ (rapidlyDecreasingMatrix n k : ℝ) * (-(n : ℝ) * x 0 * y n)) hdom
            exact ⟨z, hz⟩ }
      map_add' := fun y₁ y₂ ↦ KoetheSpace.ext_of_forall fun n ↦ by
        simp only [KoetheSpace.coe_add]
        change -(n : ℝ) * x 0 * (y₁ n + y₂ n) =
          -(n : ℝ) * x 0 * y₁ n + -(n : ℝ) * x 0 * y₂ n
        ring
      map_smul' := fun r y ↦ KoetheSpace.ext_of_forall fun n ↦ by
        simp only [KoetheSpace.coe_smul, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' := fun x₁ x₂ ↦ by
    ext y n
    simp only [LinearMap.add_apply, KoetheSpace.coe_add]
    change -(n : ℝ) * (x₁ 0 + x₂ 0) * y n =
      -(n : ℝ) * x₁ 0 * y n + -(n : ℝ) * x₂ 0 * y n
    ring
  map_smul' := fun r x ↦ by
    ext y n
    simp only [LinearMap.smul_apply, KoetheSpace.coe_smul, RingHom.id_apply, smul_eq_mul]
    change -(n : ℝ) * (r * x 0) * y n = r * (-(n : ℝ) * x 0 * y n)
    ring

private lemma koetheCoupledBilin_apply (x y : RapidSeqSpace) (n : ℕ) :
    koetheCoupledBilin x y n = -(n : ℝ) * x 0 * y n := rfl

private lemma koetheCoupledBilin_seminorm_le (k : ℕ) (x y : RapidSeqSpace) :
    KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k
        (koetheCoupledBilin x y) ≤
      KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0 x *
        KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix (k + 1) y := by
  let p := KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix
  let w : lp (fun _ : ℕ ↦ ℝ) 1 :=
    p 0 x • KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix (k + 1) y
  have hdom : ∀ n : ℕ,
      ‖KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k
          (koetheCoupledBilin x y) n‖ ≤ ‖w n‖ := fun n ↦ by
    have h1 : KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k
        (koetheCoupledBilin x y) n = ((n : ℝ) + 1) ^ k * (-(n : ℝ) * x 0 * y n) :=
      KoetheSpace.weightMap_apply_coord ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k
        (koetheCoupledBilin x y) n
    have h2 : w n = p 0 x * (((n : ℝ) + 1) ^ (k + 1) * y n) :=
      congrArg (p 0 x * ·) (KoetheSpace.weightMap_apply_coord ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
        rapidlyDecreasingMatrix (k + 1) y n)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hx0 : |x 0| ≤ p 0 x := rapidSeqSpace_coord_abs_le x 0
    have hn0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ k := by positivity
    have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    calc |KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k
            (koetheCoupledBilin x y) n|
        = |((n : ℝ) + 1) ^ k * (-(n : ℝ) * x 0 * y n)| := congrArg abs h1
      _ = ((n : ℝ) + 1) ^ k * (n : ℝ) * |x 0| * |y n| := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hn0,
              abs_of_nonneg (Nat.cast_nonneg n)]
            ring
      _ ≤ ((n : ℝ) + 1) ^ k * ((n : ℝ) + 1) * p 0 x * |y n| := by gcongr
      _ = |p 0 x * (((n : ℝ) + 1) ^ (k + 1) * y n)| := by
            rw [pow_succ, abs_mul, abs_mul, abs_of_nonneg (apply_nonneg _ x),
              abs_of_nonneg (mul_nonneg hn0 (by positivity))]
            ring
      _ = |w n| := congrArg abs h2.symm
  obtain ⟨z, hz, hzn⟩ := IsSolidBanachSequenceSpace.solid (𝕜 := ℝ) w
    (fun n ↦ KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k
      (koetheCoupledBilin x y) n)
    hdom
  have hz_eq : z = KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k
      (koetheCoupledBilin x y) :=
    IsSolidBanachSequenceSpace.ext (𝕜 := ℝ) _ _ hz
  rw [hz_eq] at hzn
  calc p k (koetheCoupledBilin x y)
      = ‖KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k
          (koetheCoupledBilin x y)‖ := rfl
    _ ≤ ‖w‖ := hzn
    _ = p 0 x * p (k + 1) y := by
          dsimp only [w]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg _ x)]
          rfl

private lemma koetheCoupledBilin_continuous :
    Continuous (fun q : RapidSeqSpace × RapidSeqSpace ↦ koetheCoupledBilin q.1 q.2) := by
  let p := KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix
  have hp : WithSeminorms p := KoetheSpace.withSeminorms ℝ _ rapidlyDecreasingMatrix
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt,
    hp.tendsto_nhds (fun q : RapidSeqSpace × RapidSeqSpace ↦ koetheCoupledBilin q.1 q.2)
      (koetheCoupledBilin x₀ y₀)]
  intro k ε hε
  let δ₁ : ℝ := min 1 (ε / (3 * (p (k + 1) y₀ + 1)))
  let δ₂ : ℝ := min 1 (ε / (3 * (p 0 x₀ + 1)))
  have hδ₁ : 0 < δ₁ := by
    have hpy : 0 ≤ p (k + 1) y₀ := apply_nonneg (p (k + 1)) y₀
    exact lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) (by linarith)))
  have hδ₂ : 0 < δ₂ := by
    have hpx : 0 ≤ p 0 x₀ := apply_nonneg (p 0) x₀
    exact lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) (by linarith)))
  have hev₁ : ∀ᶠ q : RapidSeqSpace × RapidSeqSpace in 𝓝 (x₀, y₀), p 0 (q.1 - x₀) < δ₁ := by
    have hcont : Continuous (fun q : RapidSeqSpace × RapidSeqSpace ↦ p 0 (q.1 - x₀)) :=
      (hp.continuous_seminorm 0).comp (continuous_fst.sub continuous_const)
    have hpre : {q : RapidSeqSpace × RapidSeqSpace | p 0 (q.1 - x₀) < δ₁} ∈ 𝓝 (x₀, y₀) :=
      (isOpen_lt hcont continuous_const).mem_nhds (show p 0 (x₀ - x₀) < δ₁ by
        simpa only [sub_self, map_zero] using hδ₁)
    exact hpre
  have hev₂ : ∀ᶠ q : RapidSeqSpace × RapidSeqSpace in 𝓝 (x₀, y₀), p (k + 1) (q.2 - y₀) < δ₂ := by
    have hcont : Continuous (fun q : RapidSeqSpace × RapidSeqSpace ↦ p (k + 1) (q.2 - y₀)) :=
      (hp.continuous_seminorm (k + 1)).comp (continuous_snd.sub continuous_const)
    have hpre : {q : RapidSeqSpace × RapidSeqSpace | p (k + 1) (q.2 - y₀) < δ₂} ∈ 𝓝 (x₀, y₀) :=
      (isOpen_lt hcont continuous_const).mem_nhds (show p (k + 1) (y₀ - y₀) < δ₂ by
        simpa only [sub_self, map_zero] using hδ₂)
    exact hpre
  filter_upwards [hev₁, hev₂] with q hq₁ hq₂
  have hsplit : koetheCoupledBilin q.1 q.2 - koetheCoupledBilin x₀ y₀ =
      koetheCoupledBilin (q.1 - x₀) (q.2 - y₀) + koetheCoupledBilin (q.1 - x₀) y₀ +
        koetheCoupledBilin x₀ (q.2 - y₀) := by
    apply KoetheSpace.ext_of_forall
    intro n
    simp only [KoetheSpace.coe_sub, KoetheSpace.coe_add, koetheCoupledBilin_apply]
    ring
  have ht1 : p k (koetheCoupledBilin (q.1 - x₀) (q.2 - y₀)) < ε / 3 := by
    have hb := koetheCoupledBilin_seminorm_le k (q.1 - x₀) (q.2 - y₀)
    have h₁ : p 0 (q.1 - x₀) ≤ 1 := (hq₁.trans_le (min_le_left _ _)).le
    have h₂ : p (k + 1) (q.2 - y₀) < ε / 3 := by
      have hm : p (k + 1) (q.2 - y₀) < ε / (3 * (p 0 x₀ + 1)) :=
        hq₂.trans_le (min_le_right _ _)
      have hx0 : 0 ≤ p 0 x₀ := apply_nonneg (p 0) x₀
      have hdiv : ε / (3 * (p 0 x₀ + 1)) ≤ ε / 3 :=
        div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
      exact hm.trans_le hdiv
    calc p k (koetheCoupledBilin (q.1 - x₀) (q.2 - y₀))
        ≤ p 0 (q.1 - x₀) * p (k + 1) (q.2 - y₀) := hb
      _ ≤ 1 * p (k + 1) (q.2 - y₀) := mul_le_mul_of_nonneg_right h₁ (apply_nonneg _ _)
      _ = p (k + 1) (q.2 - y₀) := one_mul _
      _ < ε / 3 := h₂
  have ht2 : p k (koetheCoupledBilin (q.1 - x₀) y₀) ≤ ε / 3 := by
    have hb := koetheCoupledBilin_seminorm_le k (q.1 - x₀) y₀
    have h₁ : p 0 (q.1 - x₀) ≤ ε / (3 * (p (k + 1) y₀ + 1)) :=
      (hq₁.trans_le (min_le_right _ _)).le
    have hy0 : 0 ≤ p (k + 1) y₀ := apply_nonneg (p (k + 1)) y₀
    have hne : p (k + 1) y₀ + 1 ≠ 0 := by linarith
    have hle1 : p 0 (q.1 - x₀) * p (k + 1) y₀ ≤
        (ε / (3 * (p (k + 1) y₀ + 1))) * p (k + 1) y₀ :=
      mul_le_mul_of_nonneg_right h₁ hy0
    have hle2 : (ε / (3 * (p (k + 1) y₀ + 1))) * p (k + 1) y₀ ≤
        (ε / (3 * (p (k + 1) y₀ + 1))) * (p (k + 1) y₀ + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (div_nonneg hε.le (by positivity))
    have heq : (ε / (3 * (p (k + 1) y₀ + 1))) * (p (k + 1) y₀ + 1) = ε / 3 := by
      field_simp [hne]
    exact hb.trans ((hle1.trans hle2).trans_eq heq)
  have ht3 : p k (koetheCoupledBilin x₀ (q.2 - y₀)) ≤ ε / 3 := by
    have hb := koetheCoupledBilin_seminorm_le k x₀ (q.2 - y₀)
    have h₂ : p (k + 1) (q.2 - y₀) ≤ ε / (3 * (p 0 x₀ + 1)) :=
      (hq₂.trans_le (min_le_right _ _)).le
    have hx0 : 0 ≤ p 0 x₀ := apply_nonneg (p 0) x₀
    have hne : p 0 x₀ + 1 ≠ 0 := by linarith
    have hle1 : p 0 x₀ * p (k + 1) (q.2 - y₀) ≤ p 0 x₀ * (ε / (3 * (p 0 x₀ + 1))) :=
      mul_le_mul_of_nonneg_left h₂ hx0
    have hle2 : p 0 x₀ * (ε / (3 * (p 0 x₀ + 1))) ≤
        (p 0 x₀ + 1) * (ε / (3 * (p 0 x₀ + 1))) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (div_nonneg hε.le (by positivity))
    have heq : (p 0 x₀ + 1) * (ε / (3 * (p 0 x₀ + 1))) = ε / 3 := by
      field_simp [hne]
    exact hb.trans ((hle1.trans hle2).trans_eq heq)
  rw [hsplit]
  have hsum : p k (koetheCoupledBilin (q.1 - x₀) (q.2 - y₀) + koetheCoupledBilin (q.1 - x₀) y₀ +
        koetheCoupledBilin x₀ (q.2 - y₀)) ≤
      p k (koetheCoupledBilin (q.1 - x₀) (q.2 - y₀)) +
        p k (koetheCoupledBilin (q.1 - x₀) y₀) +
        p k (koetheCoupledBilin x₀ (q.2 - y₀)) :=
    (map_add_le_add (p k) (koetheCoupledBilin (q.1 - x₀) (q.2 - y₀) +
      koetheCoupledBilin (q.1 - x₀) y₀) (koetheCoupledBilin x₀ (q.2 - y₀))).trans
      (add_le_add_left (map_add_le_add (p k) (koetheCoupledBilin (q.1 - x₀) (q.2 - y₀))
        (koetheCoupledBilin (q.1 - x₀) y₀)) (p k (koetheCoupledBilin x₀ (q.2 - y₀))))
  have hlt_sum : p k (koetheCoupledBilin (q.1 - x₀) (q.2 - y₀)) +
        p k (koetheCoupledBilin (q.1 - x₀) y₀) +
        p k (koetheCoupledBilin x₀ (q.2 - y₀)) < ε / 3 + ε / 3 + ε / 3 :=
    add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le ht1 ht2) ht3
  have heps : ε / 3 + ε / 3 + ε / 3 = ε := by ring
  exact hsum.trans_lt (hlt_sum.trans_eq heps)

private lemma rapidlyDecreasing_single_norm (m j : ℕ) :
    KoetheSpace.seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix m
        (KoetheSpace.single ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix j) =
      ((j : ℝ) + 1) ^ m := by
  let S : lp (fun _ : ℕ ↦ ℝ) 1 := IsSolidBanachSequenceSpace.single ℝ (lp (fun _ : ℕ ↦ ℝ) 1) j
  have hnorm : ‖S‖ = 1 := by
    have hsum := lp.hasSum_norm_one S
    have hsingle : ∀ n ≠ j, ‖S n‖ = 0 := fun n hn ↦ by
      have h0 : S n = 0 :=
        IsSolidBanachSequenceSpace.single_apply_ne (𝕜 := ℝ) (L := lp (fun _ : ℕ ↦ ℝ) 1) hn
      rw [h0, norm_zero]
    have h1 : HasSum (fun n ↦ ‖S n‖) ‖S j‖ := hasSum_single j hsingle
    have heq := hsum.unique h1
    have hself : S j = 1 :=
      IsSolidBanachSequenceSpace.single_apply_self (𝕜 := ℝ) (L := lp (fun _ : ℕ ↦ ℝ) 1) j
    rw [hself, norm_one] at heq
    exact heq
  rw [KoetheSpace.seminorm_single, hnorm, mul_one, rapidlyDecreasingMatrix_apply,
    abs_of_nonneg (by positivity)]

/-- **Counterexample to single-point Nash--Moser invertibility**: on the tame Fréchet sequence
space `E := KoetheSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix` (rapidly decreasing
sequences `s(ℕ)` with graded norms `p k x = ∑' n, (n + 1)^k * |x n|`), the Bastiani `C^∞` map
`f x n := x n - (n : ℝ) * x 0 * x n` satisfies the genuine tame grading/smoothing axioms, the
degree-1 tame estimates for `f` and `Df`, and `Df(0) = id`, yet fails to be injective on every
neighborhood `U ∈ 𝓝 (0 : E)`. -/
theorem counterexample_pointwise_deriv_not_local_diffeo :
    let E := KoetheSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix
    let _ : IsFrechetSpace ℝ E :=
      KoetheSpace.isFrechetSpace ℝ _ isKoetheMatrix_rapidlyDecreasingMatrix
    let p : ℕ → Seminorm ℝ E := KoetheSpace.seminorm ℝ _ rapidlyDecreasingMatrix
    let S : ℕ → (E →L[ℝ] E) := fun m ↦
      KoetheSpace.restrict ℝ _ rapidlyDecreasingMatrix {n : ℕ | n ≤ m}
    (WithSeminorms p ∧ Monotone p ∧ (∀ k x, p k x = 0 → x = 0)) ∧
      (∀ (m j k : ℕ), j ≤ k → ∀ (x : E),
        p k (S m x) ≤ ((m : ℝ) + 1) ^ (k - j) * p j x ∧
          p j (x - S m x) ≤ (((m : ℝ) + 1) ^ (k - j))⁻¹ * p k x) ∧
      ∃ f : E → E,
        ContDiffBastianiSmoothOn f Set.univ ∧
          (∀ (k : ℕ) (x : E), p k (f x) ≤ (1 + p 0 x) * p (k + 1) x) ∧
          (∀ (k : ℕ) (x v : E),
            p k (directionalDeriv f x v) ≤ (1 + p 0 x) * p (k + 1) v + p (k + 1) x * p 0 v) ∧
          (∀ v : E, HasDirectionalDerivAt f v 0 v) ∧
          (∃ e : E ≃L[ℝ] E, ∀ v : E, directionalDeriv f 0 v = e v) ∧
          ¬ ∃ U ∈ 𝓝 (0 : E), Set.InjOn f U := by
  dsimp only
  let _ : T2Space RapidSeqSpace :=
    KoetheSpace.t2Space ℝ _ isKoetheMatrix_rapidlyDecreasingMatrix
  let p : ℕ → Seminorm ℝ RapidSeqSpace := KoetheSpace.seminorm ℝ _ rapidlyDecreasingMatrix
  let S : ℕ → (RapidSeqSpace →L[ℝ] RapidSeqSpace) := fun m ↦
    KoetheSpace.restrict ℝ _ rapidlyDecreasingMatrix {n : ℕ | n ≤ m}
  have hp : WithSeminorms p := KoetheSpace.withSeminorms ℝ _ rapidlyDecreasingMatrix
  have hp_mono : Monotone p :=
    KoetheSpace.monotone_seminorm ℝ _ isKoetheMatrix_rapidlyDecreasingMatrix
  have hp_norm : ∀ k x, p k x = 0 → x = 0 := fun k x hk ↦ by
    have hwk : KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k x = 0 :=
      norm_eq_zero.mp hk
    refine KoetheSpace.ext_of_forall fun n ↦ ?_
    have hn : ((n : ℝ) + 1) ^ k * x n = 0 :=
      (KoetheSpace.weightMap_apply_coord ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
        rapidlyDecreasingMatrix k x n).symm.trans
        (congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 1 ↦ z n) hwk)
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero k (by positivity))
  have hS : ∀ (m j k : ℕ) (hjk : j ≤ k) (x : RapidSeqSpace),
      p k (S m x) ≤ ((m : ℝ) + 1) ^ (k - j) * p j x ∧
        p j (x - S m x) ≤ (((m : ℝ) + 1) ^ (k - j))⁻¹ * p k x := by
    intro m j k hjk x
    constructor
    · let c : ℝ := ((m : ℝ) + 1) ^ (k - j)
      let w : lp (fun _ : ℕ ↦ ℝ) 1 :=
        c • KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix j x
      have hdom : ∀ n : ℕ,
          ‖KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k (S m x) n‖ ≤
            ‖w n‖ := fun n ↦ by
        have hl : KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k
            (S m x) n = ((n : ℝ) + 1) ^ k * S m x n :=
          KoetheSpace.weightMap_apply_coord ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
            rapidlyDecreasingMatrix k (S m x) n
        have hr : w n = c * (((n : ℝ) + 1) ^ j * x n) :=
          congrArg (c * ·) (KoetheSpace.weightMap_apply_coord ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
            rapidlyDecreasingMatrix j x n)
        have hs : S m x n = if n ≤ m then x n else 0 :=
          KoetheSpace.restrict_apply ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
            rapidlyDecreasingMatrix {n : ℕ | n ≤ m} x n
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        refine le_of_eq_of_le (congrArg abs (hl.trans (congrArg (((n : ℝ) + 1) ^ k * ·) hs))) ?_
        refine le_trans ?_ (le_of_eq (congrArg abs hr.symm))
        by_cases hnm : n ≤ m
        · rw [ite_eq_left hnm]
          have hpow : ((n : ℝ) + 1) ^ k = ((n : ℝ) + 1) ^ (k - j) * ((n : ℝ) + 1) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjk]
          have hle : ((n : ℝ) + 1) ^ (k - j) ≤ c := by
            dsimp only [c]
            gcongr
          have h1 : |((n : ℝ) + 1) ^ k * x n| =
              ((n : ℝ) + 1) ^ (k - j) * (((n : ℝ) + 1) ^ j * |x n|) := by
            rw [abs_mul, abs_of_nonneg (by positivity), hpow, mul_assoc]
          have h2 : |c * (((n : ℝ) + 1) ^ j * x n)| =
              c * (((n : ℝ) + 1) ^ j * |x n|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by dsimp only [c]; positivity),
              abs_of_nonneg (by positivity)]
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_right hle (by positivity)
        · rw [ite_eq_right hnm, mul_zero, abs_zero]
          exact abs_nonneg _
      obtain ⟨z, hz, hzn⟩ := IsSolidBanachSequenceSpace.solid (𝕜 := ℝ) w _ hdom
      have hzeq : z = KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k
          (S m x) :=
        IsSolidBanachSequenceSpace.ext (𝕜 := ℝ) _ _ hz
      rw [hzeq] at hzn
      calc p k (S m x) = ‖KoetheSpace.weightMap ℝ _ _ k (S m x)‖ := rfl
        _ ≤ ‖w‖ := hzn
        _ = c * p j x := by
            dsimp only [w]
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp only [c]; positivity)]
            rfl
    · let c : ℝ := (((m : ℝ) + 1) ^ (k - j))⁻¹
      let w : lp (fun _ : ℕ ↦ ℝ) 1 :=
        c • KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix k x
      have hdom : ∀ n : ℕ,
          ‖KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix j
              (x - S m x) n‖ ≤ ‖w n‖ := fun n ↦ by
        have hl : KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix j
            (x - S m x) n = ((n : ℝ) + 1) ^ j * (x n - S m x n) :=
          KoetheSpace.weightMap_apply_coord ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
            rapidlyDecreasingMatrix j (x - S m x) n
        have hr : w n = c * (((n : ℝ) + 1) ^ k * x n) :=
          congrArg (c * ·) (KoetheSpace.weightMap_apply_coord ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
            rapidlyDecreasingMatrix k x n)
        have hs : S m x n = if n ≤ m then x n else 0 :=
          KoetheSpace.restrict_apply ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
            rapidlyDecreasingMatrix {n : ℕ | n ≤ m} x n
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        refine le_of_eq_of_le
          (congrArg abs (hl.trans (congrArg (fun t ↦ ((n : ℝ) + 1) ^ j * (x n - t)) hs))) ?_
        refine le_trans ?_ (le_of_eq (congrArg abs hr.symm))
        by_cases hnm : n ≤ m
        · rw [ite_eq_left hnm, sub_self, mul_zero, abs_zero]
          exact abs_nonneg _
        · rw [ite_eq_right hnm, sub_zero]
          have hm1 : m ≤ n := by omega
          have hpow : ((n : ℝ) + 1) ^ k = ((n : ℝ) + 1) ^ (k - j) * ((n : ℝ) + 1) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjk]
          have hle : ((m : ℝ) + 1) ^ (k - j) ≤ ((n : ℝ) + 1) ^ (k - j) := by gcongr
          have hinv : 1 ≤ c * ((n : ℝ) + 1) ^ (k - j) := by
            dsimp only [c]
            rw [inv_mul_eq_div, one_le_div (by positivity)]
            exact hle
          have h1 : |((n : ℝ) + 1) ^ j * x n| = ((n : ℝ) + 1) ^ j * |x n| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          have h2 : |c * (((n : ℝ) + 1) ^ k * x n)| =
              (c * ((n : ℝ) + 1) ^ (k - j)) * (((n : ℝ) + 1) ^ j * |x n|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by dsimp only [c]; positivity),
              abs_of_nonneg (by positivity), hpow]
            ring
          rw [h1, h2]
          exact le_mul_of_one_le_left (by positivity) hinv
      obtain ⟨z, hz, hzn⟩ := IsSolidBanachSequenceSpace.solid (𝕜 := ℝ) w _ hdom
      have hzeq : z = KoetheSpace.weightMap ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix j
          (x - S m x) :=
        IsSolidBanachSequenceSpace.ext (𝕜 := ℝ) _ _ hz
      rw [hzeq] at hzn
      calc p j (x - S m x) = ‖KoetheSpace.weightMap ℝ _ _ j (x - S m x)‖ := rfl
        _ ≤ ‖w‖ := hzn
        _ = c * p k x := by
            dsimp only [w]
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp only [c]; positivity)]
            rfl
  refine ⟨⟨hp, hp_mono, hp_norm⟩, hS, ?_⟩
  let f : RapidSeqSpace → RapidSeqSpace := fun x ↦ x + koetheCoupledBilin x x
  have hf_smooth : ContDiffBastianiSmoothOn f Set.univ :=
    (contDiffBastianiSmoothOn_id Set.univ).add
      ((contDiffBastianiSmoothOn_id Set.univ).bilinear koetheCoupledBilin
        koetheCoupledBilin_continuous (contDiffBastianiSmoothOn_id Set.univ) isOpen_univ)
      isOpen_univ
  have hf_deriv : ∀ x v : RapidSeqSpace,
      HasDirectionalDerivAt f (v + koetheCoupledBilin x v + koetheCoupledBilin v x) x v := by
    intro x v
    have hB : HasDirectionalDerivAt (fun z : RapidSeqSpace ↦ koetheCoupledBilin z z)
        (koetheCoupledBilin x v + koetheCoupledBilin v x) x v :=
      (HasDirectionalDerivAt.bilinear koetheCoupledBilin (x, x) (v, v)).comp_clm_right
        (ContinuousLinearMap.id ℝ RapidSeqSpace |>.prod (ContinuousLinearMap.id ℝ RapidSeqSpace))
    have hadd := (hasDirectionalDerivAt_id x v).add hB
    simpa only [id_eq, add_assoc] using hadd
  have hf_deriv_eq : ∀ x v : RapidSeqSpace,
      directionalDeriv f x v = v + koetheCoupledBilin x v + koetheCoupledBilin v x :=
    fun x v ↦ (hf_deriv x v).directionalDeriv_eq
  have hf_tame : ∀ (k : ℕ) (x : RapidSeqSpace), p k (f x) ≤ (1 + p 0 x) * p (k + 1) x := by
    intro k x
    calc p k (x + koetheCoupledBilin x x)
        ≤ p k x + p k (koetheCoupledBilin x x) := map_add_le_add (p k) x _
      _ ≤ p (k + 1) x + p 0 x * p (k + 1) x :=
          add_le_add (hp_mono (Nat.le_succ k) x) (koetheCoupledBilin_seminorm_le k x x)
      _ = (1 + p 0 x) * p (k + 1) x := by ring
  have hdf_tame : ∀ (k : ℕ) (x v : RapidSeqSpace),
      p k (directionalDeriv f x v) ≤ (1 + p 0 x) * p (k + 1) v + p (k + 1) x * p 0 v := by
    intro k x v
    rw [hf_deriv_eq]
    calc p k (v + koetheCoupledBilin x v + koetheCoupledBilin v x)
        ≤ p k (v + koetheCoupledBilin x v) + p k (koetheCoupledBilin v x) :=
          map_add_le_add (p k) (v + koetheCoupledBilin x v) (koetheCoupledBilin v x)
      _ ≤ p k v + p k (koetheCoupledBilin x v) + p k (koetheCoupledBilin v x) :=
          add_le_add_left (map_add_le_add (p k) v (koetheCoupledBilin x v))
            (p k (koetheCoupledBilin v x))
      _ ≤ p (k + 1) v + p 0 x * p (k + 1) v + p 0 v * p (k + 1) x := by
          gcongr
          · exact hp_mono (Nat.le_succ k) v
          · exact koetheCoupledBilin_seminorm_le k x v
          · exact koetheCoupledBilin_seminorm_le k v x
      _ = (1 + p 0 x) * p (k + 1) v + p (k + 1) x * p 0 v := by ring
  have hf_zero : ∀ v : RapidSeqSpace, HasDirectionalDerivAt f v 0 v := fun v ↦ by
    have h0 := hf_deriv 0 v
    have hz : v + koetheCoupledBilin 0 v + koetheCoupledBilin v 0 = v := by
      rw [map_zero, LinearMap.zero_apply, map_zero, add_zero, add_zero]
    rwa [hz] at h0
  refine ⟨f, hf_smooth, hf_tame, hdf_tame, hf_zero,
    ⟨ContinuousLinearEquiv.refl ℝ RapidSeqSpace, fun v ↦ (hf_zero v).directionalDeriv_eq⟩, ?_⟩
  rintro ⟨U, hU, hInj⟩
  obtain ⟨s, r, hr, hball⟩ := (hp.mem_nhds_iff (0 : RapidSeqSpace) U).mp hU
  let k : ℕ := s.sup id
  have hk_bd : ∀ j ∈ s, ∀ z : RapidSeqSpace, p j z ≤ p k z := fun j hj z ↦
    hp_mono (Finset.le_sup (f := id) hj) z
  have hk_ball : ∀ z : RapidSeqSpace, p k z < r → z ∈ U := fun z hz ↦ by
    refine hball ?_
    rw [Seminorm.mem_ball_zero]
    exact Seminorm.finset_sup_apply_lt hr fun j hj ↦ (hk_bd j hj z).trans_lt hz
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
  have hN1 : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    subst hN0
    have : 2 / r < 0 := by simpa using hN
    linarith [div_pos zero_lt_two hr]
  have hN_inv : (N : ℝ)⁻¹ < r / 2 := by
    have hNpos : (0 : ℝ) < N := by positivity
    rw [inv_lt_comm₀ hNpos (half_pos hr)]
    calc (r / 2)⁻¹ = 2 / r := by rw [inv_div]
      _ < N := hN
  let e₀ : RapidSeqSpace := KoetheSpace.single ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0
  let eN : RapidSeqSpace := KoetheSpace.single ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix N
  let x : RapidSeqSpace := (N : ℝ)⁻¹ • e₀
  let δ : ℝ := r / (4 * ((N : ℝ) + 1) ^ k)
  have hδ_pos : 0 < δ := by positivity
  let y : RapidSeqSpace := x + δ • eN
  have hx_norm : p k x < r / 2 := by
    have hx_eq : p k x = (N : ℝ)⁻¹ := by
      dsimp only [x]
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
        rapidlyDecreasing_single_norm, Nat.cast_zero, zero_add, one_pow, mul_one]
    rw [hx_eq]
    exact hN_inv
  have hy_norm : p k y < r := by
    have hy_step : p k (δ • eN) = r / 4 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hδ_pos.le,
        rapidlyDecreasing_single_norm]
      dsimp only [δ]
      have hne : ((N : ℝ) + 1) ^ k ≠ 0 := pow_ne_zero k (by positivity)
      field_simp [hne]
    calc p k y ≤ p k x + p k (δ • eN) := map_add_le_add (p k) x (δ • eN)
      _ < r / 2 + r / 4 := add_lt_add_of_lt_of_le hx_norm hy_step.le
      _ < r := by linarith
  have hxU : x ∈ U := hk_ball x (hx_norm.trans (by linarith))
  have hyU : y ∈ U := hk_ball y hy_norm
  have hxy_ne : x ≠ y := fun heq ↦ by
    have hcoord := congrArg (fun z : RapidSeqSpace ↦ z N) heq
    have hN0 : N ≠ 0 := by omega
    have hs0 : e₀ N = 0 :=
      KoetheSpace.single_apply_ne ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix hN0
    have hsN : eN N = 1 :=
      KoetheSpace.single_apply_self ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix N
    have hL : x N = 0 := by
      dsimp only [x]
      rw [KoetheSpace.coe_smul, hs0, smul_eq_mul, mul_zero]
    have hR : y N = δ := by
      dsimp only [y]
      rw [KoetheSpace.coe_add, hL, zero_add, KoetheSpace.coe_smul, hsN, smul_eq_mul, mul_one]
    have hcoord' : x N = y N := hcoord
    rw [hL, hR] at hcoord'
    exact hδ_pos.ne hcoord'
  have hfeq : f x = f y := by
    refine KoetheSpace.ext_of_forall fun n ↦ ?_
    have hfx : f x n = x n - (n : ℝ) * x 0 * x n := by
      change (x + koetheCoupledBilin x x) n = _
      rw [KoetheSpace.coe_add, koetheCoupledBilin_apply]
      ring
    have hfy : f y n = y n - (n : ℝ) * y 0 * y n := by
      change (y + koetheCoupledBilin y y) n = _
      rw [KoetheSpace.coe_add, koetheCoupledBilin_apply]
      ring
    have hy0 : y 0 = (N : ℝ)⁻¹ := by
      have h0N : (0 : ℕ) ≠ N := by omega
      have hs00 : e₀ 0 = 1 :=
        KoetheSpace.single_apply_self ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0
      have hsN0 : eN 0 = 0 :=
        KoetheSpace.single_apply_ne ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix h0N
      dsimp only [y, x]
      rw [KoetheSpace.coe_add, KoetheSpace.coe_smul, KoetheSpace.coe_smul, hs00, hsN0,
        smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
    have hx0 : x 0 = (N : ℝ)⁻¹ := by
      have hs00 : e₀ 0 = 1 :=
        KoetheSpace.single_apply_self ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix 0
      dsimp only [x]
      rw [KoetheSpace.coe_smul, hs00, smul_eq_mul, mul_one]
    rw [hfx, hfy]
    by_cases hn : n = N
    · subst hn
      have hNne : (n : ℝ) ≠ 0 := by positivity
      have hxn : x n = 0 := by
        have hn0 : n ≠ 0 := by omega
        have hs0n : e₀ n = 0 :=
          KoetheSpace.single_apply_ne ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix hn0
        dsimp only [x]
        rw [KoetheSpace.coe_smul, hs0n, smul_eq_mul, mul_zero]
      rw [hx0, hy0, hxn]
      have hcancel : ∀ a : ℝ, a - (n : ℝ) * ((n : ℝ)⁻¹ * a) = 0 := fun a ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ hNne, one_mul, sub_self]
      have hL0 : 0 - (n : ℝ) * (n : ℝ)⁻¹ * 0 = 0 := by ring
      have hR0 : y n - (n : ℝ) * (n : ℝ)⁻¹ * y n = 0 := by
        rw [mul_assoc]
        exact hcancel (y n)
      exact hL0.trans hR0.symm
    · have hyn : y n = x n := by
        have hsNn : eN n = 0 :=
          KoetheSpace.single_apply_ne ℝ (lp (fun _ : ℕ ↦ ℝ) 1) rapidlyDecreasingMatrix hn
        have htail : (δ • eN) n = 0 := by
          rw [KoetheSpace.coe_smul, hsNn, smul_eq_mul, mul_zero]
        change (x + δ • eN) n = x n
        rw [KoetheSpace.coe_add, htail, add_zero]
      rw [hx0, hy0, hyn]
  exact hxy_ne (hInj hxU hyU hfeq)

/-- **Counterexample to a 3-dimensional residual codomain**: the 5-component residual target
`EuclideanSpace ℝ (Fin 5)` has dimension `5 ≠ 3` and is not linearly isomorphic to
`EuclideanSpace ℝ (Fin 3)`. -/
theorem counterexample_residual_codomain_dim_three :
    ¬ Nonempty (EuclideanSpace ℝ (Fin 5) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rintro ⟨e⟩
  have h := e.finrank_eq
  simp at h

/-- **Counterexample on non-dilation-invariant spacetime domains**: for `I = (1, 2)` and `L = 2`,
`ϕ_2(3/2, 0) = (3, 0) ∉ (1, 2) × ℝ³`. -/
theorem counterexample_noninvariant_domain_dilation :
    let I : Opens ℝ := ⟨Ioo 1 2, isOpen_Ioo⟩
    ¬ IsDilationInvariant I (⊤ : Opens Space3) := by
  intro I hInv
  have hp : ((3 / 2 : ℝ), (0 : Space3)) ∈ spacetimeDomain I (⊤ : Opens Space3) :=
    ⟨by norm_num [I], trivial⟩
  have h2 := hInv 2 (by norm_num) _ hp
  have ht : (2 : ℝ) * (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := h2.1
  norm_num at ht

private theorem field_const_eq {I : Opens ℝ} {Ω : Opens Space3}
    (F : ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ)
    (c : ConfigFiber →L[ℝ] ℝ)
    (hF : ∀ (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω), F u p = c (u p))
    (v : ConfigFiber) :
    F (SmoothMap.const v) = SmoothMap.const (c v) := by
  ext p
  simp [hF]

private theorem smoothMap_const_mul {U : Opens Spacetime} (a b : ℝ) :
    (SmoothMap.const a : SmoothMap U ℝ) * SmoothMap.const b = SmoothMap.const (a * b) := by
  ext p
  rfl

private theorem continuityResidual_const {I : Opens ℝ} {Ω : Opens Space3} (v : ConfigFiber) :
    continuityResidual (SmoothMap.const v : ConfigSpace I Ω) = 0 := by
  rw [continuityResidual_def, field_const_eq barrhoField barrhoFiber barrhoField_apply v,
    dtDeriv_const, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [field_const_eq (tiluField i) (tiluFiber i) (tiluField_apply i) v,
    smoothMap_const_mul, dxDeriv_const]

private theorem momentumResidual_const {I : Opens ℝ} {Ω : Opens Space3} (i : Fin 3)
    (v : ConfigFiber) :
    momentumResidual i (SmoothMap.const v : ConfigSpace I Ω) = 0 := by
  let u : ConfigSpace I Ω := SmoothMap.const v
  have hrho : barrhoField u = SmoothMap.const (barrhoFiber v) :=
    field_const_eq barrhoField barrhoFiber barrhoField_apply v
  have htilu : tiluField i u = SmoothMap.const (tiluFiber i v) :=
    field_const_eq (tiluField i) (tiluFiber i) (tiluField_apply i) v
  change momentumResidual i u = 0
  rw [momentumResidual_def, hrho, htilu, smoothMap_const_mul, dtDeriv_const, zero_add]
  have hs1 : ∑ j : Fin 3, dxDeriv j (SmoothMap.const (barrhoFiber v * tiluFiber i v) *
      tiluField j u + (if i = j then barpField u else 0) - bartauField i j u) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hconst : SmoothMap.const (barrhoFiber v * tiluFiber i v) * tiluField j u +
        (if i = j then barpField u else 0) - bartauField i j u =
        SmoothMap.const (barrhoFiber v * tiluFiber i v * tiluFiber j v +
          (if i = j then barpFiber v else 0) - bartauFiber i j v) := by
      ext p
      split_ifs <;> simp [sub_apply, add_apply, mul_apply, u, SmoothMap.const_apply]
    rw [hconst, dxDeriv_const]
  have hs2 : ∑ j : Fin 3, dxDeriv j (tauSgsField i j u) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [field_const_eq (tauSgsField i j) (tauSgsFiber i j) (tauSgsField_apply i j) v,
      dxDeriv_const]
  rw [hs1, hs2, add_zero]

private theorem energyDerivResidual_const {I : Opens ℝ} {Ω : Opens Space3} (v : ConfigFiber) :
    energyDerivResidual (SmoothMap.const v : ConfigSpace I Ω) = 0 := by
  let u : ConfigSpace I Ω := SmoothMap.const v
  have hrho : barrhoField u = SmoothMap.const (barrhoFiber v) :=
    field_const_eq barrhoField barrhoFiber barrhoField_apply v
  have hE : barEField u = SmoothMap.const (barEFiber v) :=
    field_const_eq barEField barEFiber barEField_apply v
  change energyDerivResidual u = 0
  rw [energyDerivResidual_def, hrho, hE, smoothMap_const_mul, dtDeriv_const, zero_add]
  have hs1 : ∑ i : Fin 3, dxDeriv i ((SmoothMap.const (barrhoFiber v * barEFiber v) +
      barpField u) * tiluField i u + barqField i u -
      ∑ j : Fin 3, tiluField j u * bartauField i j u) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hconst : (SmoothMap.const (barrhoFiber v * barEFiber v) + barpField u) * tiluField i u +
        barqField i u - ∑ j : Fin 3, tiluField j u * bartauField i j u =
        SmoothMap.const ((barrhoFiber v * barEFiber v + barpFiber v) * tiluFiber i v +
          barqFiber i v - ∑ j : Fin 3, tiluFiber j v * bartauFiber i j v) := by
      ext p
      simp [sub_apply, add_apply, mul_apply, u, SmoothMap.const_apply]
    rw [hconst, dxDeriv_const]
  have hs2 : ∑ i : Fin 3, dxDeriv i (hSgsField i u) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [field_const_eq (hSgsField i) (hSgsFiber i) (hSgsField_apply i) v, dxDeriv_const]
  have hs3 : ∑ i : Fin 3, ∑ j : Fin 3, dxDeriv i (sigmaSgsField i j u) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [field_const_eq (sigmaSgsField i j) (sigmaSgsFiber i j) (sigmaSgsField_apply i j) v,
      dxDeriv_const]
  rw [hs1, hs2, hs3, add_zero, add_zero]

/-- Counterexample configuration on `⊤ : Opens Spacetime`: constant density `ρ̄ = 1`, zero velocity,
constant pressure `p̄ = 1`, constant energy `Ē = 1`, zero viscous/subgrid fluxes, and constant
nonzero energy source `Q̇ω = 1`. -/
def counterexampleConfig : ConfigSpace ⊤ ⊤ :=
  SmoothMap.const (mkConfigFiber 1 0 1 1 0 0 0 0 0 1)

/-- **Counterexample to unaugmented equivariance for `L = 2 ≠ 1`**: for `counterexampleConfig`
with `Q̇ω = 1`, `R_4[Φ_2(u)] - 2 ϕ_2^*(R_4[u]) = -1 ≠ 0`. -/
theorem counterexample_unaugmented_equivariance_fails :
    energyResidual (configPullbackSelf ⊤ ⊤ isDilationInvariant_top 2 (by norm_num)
        counterexampleConfig) -
      (2 : ℝ) • pullbackField ⊤ ⊤ 2 (by norm_num) (energyResidual counterexampleConfig) ≠ 0 := by
  intro h
  have hu1 : configPullbackSelf ⊤ ⊤ isDilationInvariant_top 2 (by norm_num)
      counterexampleConfig = SmoothMap.const (mkConfigFiber 1 0 1 1 0 0 0 0 0 1) := by
    ext p
    rw [configPullbackSelf_apply]
    rfl
  have h1 : energyResidual (configPullbackSelf ⊤ ⊤ isDilationInvariant_top 2 (by norm_num)
      counterexampleConfig) = SmoothMap.const 1 := by
    rw [hu1, energyResidual_def, energyDerivResidual_const, zero_add]
    ext p
    simp [qDotField_apply]
  have h2 : pullbackField ⊤ ⊤ 2 (by norm_num) (energyResidual counterexampleConfig) =
      SmoothMap.const 1 := by
    have hu2 : (counterexampleConfig : ConfigSpace (dilatedTime ⊤ 2) (dilatedSpace ⊤ 2)) =
        (SmoothMap.const (mkConfigFiber 1 0 1 1 0 0 0 0 0 1) :
          ConfigSpace (dilatedTime ⊤ 2) (dilatedSpace ⊤ 2)) := by
      ext p
      rfl
    have he : energyResidual (I := dilatedTime ⊤ 2) (Ω := dilatedSpace ⊤ 2) counterexampleConfig =
        (SmoothMap.const 1 : SmoothMap (dilatedDomain ⊤ ⊤ 2) ℝ) := by
      rw [hu2, energyResidual_def, energyDerivResidual_const, zero_add]
      have hq : qDotField (SmoothMap.const (mkConfigFiber 1 0 1 1 0 0 0 0 0 1) :
          ConfigSpace (dilatedTime ⊤ 2) (dilatedSpace ⊤ 2)) = SmoothMap.const 1 := by
        ext p
        simp [qDotField_apply]
      exact hq
    rw [← pullbackField_const ⊤ ⊤ 2 (by norm_num) (1 : ℝ)]
    exact congrArg (pullbackField ⊤ ⊤ 2 (by norm_num)) he
  rw [h1, h2] at h
  have h0 := congrArg (fun f : SmoothMap (spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3)) ℝ ↦
    f ⟨0, ⟨trivial, trivial⟩⟩) h
  simp [sub_apply, smul_apply, SmoothMap.const_apply] at h0
  norm_num at h0

/-- Unsteady configuration `u(t, x)` with `ρ̄ = 1`, `Ē(t, x) = t`, `Q̇ω = -1`, and all other
fields zero on `⊤ : Opens Spacetime`. -/
def unsteadySourceConfig : ConfigSpace ⊤ ⊤ :=
  SmoothMap.ofContDiffOn
    (fun p : Spacetime ↦ mkConfigFiber 1 0 0 p.1 0 0 0 0 0 (-1))
    (by
      have hlin : ContDiff ℝ ∞ (fun p : Spacetime ↦
          p.1 • mkConfigFiber 0 0 0 1 0 0 0 0 0 0 +
            mkConfigFiber 1 0 0 0 0 0 0 0 0 (-1)) :=
        (contDiff_fst.smul contDiff_const).add contDiff_const
      refine hlin.contDiffOn.congr fun p _ ↦ ?_
      ext k
      fin_cases k <;> simp [mkConfigFiber_apply])

private theorem unsteadySourceConfig_apply
    (p : spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3)) :
    unsteadySourceConfig p = mkConfigFiber 1 0 0 p.1.1 0 0 0 0 0 (-1) := rfl

private theorem unsteady_residuals_of_eq (c : ℝ) (u : ConfigSpace ⊤ ⊤)
    (hu : ∀ p : spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3),
      u p = mkConfigFiber 1 0 0 (c * p.1.1) 0 0 0 0 0 (-1)) :
    continuityResidual u = 0 ∧
      (∀ i : Fin 3, momentumResidual i u = 0) ∧
      energyDerivResidual u = SmoothMap.const c ∧
      qDotField u = SmoothMap.const (-1) := by
  have hconst_field : ∀ (M : ConfigFiber →L[ℝ] ℝ) (v : ℝ),
      (∀ p : spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3), M (u p) = v) →
      postcompSmoothCLM M u = SmoothMap.const v := fun M v hv ↦ by
    ext p
    rw [postcompSmoothCLM_apply, hv p, SmoothMap.const_apply]
  have h_one_mul : ∀ f : SmoothMap (spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3)) ℝ,
      SmoothMap.const 1 * f = f := fun f ↦ by
    ext x
    simp [mul_apply, SmoothMap.const_apply]
  have hrho : barrhoField u = SmoothMap.const 1 :=
    hconst_field barrhoFiber 1 fun p ↦ by rw [hu p]; simp
  have hp : barpField u = SmoothMap.const 0 :=
    hconst_field barpFiber 0 fun p ↦ by rw [hu p]; simp
  have hvel : ∀ i : Fin 3, tiluField i u = SmoothMap.const 0 := fun i ↦
    hconst_field (tiluFiber i) 0 fun p ↦ by rw [hu p]; simp
  have htau : ∀ i j : Fin 3, bartauField i j u = SmoothMap.const 0 := fun i j ↦
    hconst_field (bartauFiber i j) 0 fun p ↦ by rw [hu p]; simp
  have hq : ∀ i : Fin 3, barqField i u = SmoothMap.const 0 := fun i ↦
    hconst_field (barqFiber i) 0 fun p ↦ by rw [hu p]; simp
  have hsgs : ∀ i j : Fin 3, tauSgsField i j u = SmoothMap.const 0 := fun i j ↦
    hconst_field (tauSgsFiber i j) 0 fun p ↦ by rw [hu p]; simp
  have hh : ∀ i : Fin 3, hSgsField i u = SmoothMap.const 0 := fun i ↦
    hconst_field (hSgsFiber i) 0 fun p ↦ by rw [hu p]; simp
  have hsig : ∀ i j : Fin 3, sigmaSgsField i j u = SmoothMap.const 0 := fun i j ↦
    hconst_field (sigmaSgsFiber i j) 0 fun p ↦ by rw [hu p]; simp
  have hqdot : qDotField u = SmoothMap.const (-1) :=
    hconst_field qDotFiber (-1) fun p ↦ by rw [hu p]; simp
  have hbarE : barEField u =
      SmoothMap.ofContDiffOn (Ω := spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3))
        (fun p : Spacetime ↦ c * p.1) (contDiff_const.mul contDiff_fst).contDiffOn := by
    ext p
    rw [barEField_apply, hu p]
    simp [SmoothMap.ofContDiffOn_apply]
  have hdtE : dtDeriv (barEField u) = SmoothMap.const c := by
    ext p
    rw [hbarE, dtDeriv_def, SmoothMap.lineDerivCLM_apply_eq_fderiv, SmoothMap.const_apply]
    have hcongr : (SmoothMap.ofContDiffOn
        (Ω := spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3))
        (fun x : Spacetime ↦ c * x.1) (contDiff_const.mul contDiff_fst).contDiffOn).extend
        =ᶠ[𝓝 p.1] (fun x : Spacetime ↦ c * x.1) := by
      filter_upwards [(spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3)).isOpen.mem_nhds p.2]
        with y hy
      rw [SmoothMap.extend_apply_of_mem _ hy, SmoothMap.ofContDiffOn_apply]
    rw [hcongr.fderiv_eq, (hasFDerivAt_fst.const_mul c).fderiv]
    simp [dtVec_fst]
  refine ⟨?_, fun i ↦ ?_, ?_, hqdot⟩
  · rw [continuityResidual_def, hrho, dtDeriv_const, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [h_one_mul, hvel i, dxDeriv_const]
  · rw [momentumResidual_def, hrho, h_one_mul, hvel i, dtDeriv_const, zero_add, hp]
    have hs1 : ∑ j : Fin 3, dxDeriv j (SmoothMap.const 0 * tiluField j u +
        (if i = j then SmoothMap.const 0 else 0) - bartauField i j u) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hzero : (SmoothMap.const 0 :
          SmoothMap (spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3)) ℝ) * tiluField j u +
          (if i = j then SmoothMap.const 0 else 0) - bartauField i j u = SmoothMap.const 0 := by
        ext x
        split_ifs <;> simp [sub_apply, mul_apply, hvel j, htau i j, SmoothMap.const_apply]
      rw [hzero, dxDeriv_const]
    have hs2 : ∑ j : Fin 3, dxDeriv j (tauSgsField i j u) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hsgs i j, dxDeriv_const]
    rw [hs1, hs2, add_zero]
  · rw [energyDerivResidual_def, hrho, h_one_mul, hdtE]
    have hs1 : ∑ i : Fin 3, dxDeriv i ((barEField u + barpField u) * tiluField i u +
        barqField i u - ∑ j : Fin 3, tiluField j u * bartauField i j u) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hzero : (barEField u + barpField u) * tiluField i u + barqField i u -
          ∑ j : Fin 3, tiluField j u * bartauField i j u = SmoothMap.const 0 := by
        ext x
        simp [sub_apply, add_apply, mul_apply, hvel, hq, htau, SmoothMap.const_apply]
      rw [hzero, dxDeriv_const]
    have hs2 : ∑ i : Fin 3, dxDeriv i (hSgsField i u) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hh i, dxDeriv_const]
    have hs3 : ∑ i : Fin 3, ∑ j : Fin 3, dxDeriv i (sigmaSgsField i j u) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hsig i j, dxDeriv_const]
    rw [hs1, hs2, hs3, add_zero, add_zero, add_zero]

/-- `unsteadySourceConfig` satisfies `lesResidualMap unsteadySourceConfig = 0`. -/
theorem unsteadySourceConfig_mem_lesSolutionSet :
    unsteadySourceConfig ∈ lesSolutionSet ⊤ ⊤ := by
  obtain ⟨hc, hm, he, hq⟩ := unsteady_residuals_of_eq 1 unsteadySourceConfig fun p ↦ by
    rw [unsteadySourceConfig_apply, one_mul]
  rw [mem_lesSolutionSet, lesResidualMap_eq_zero_iff]
  refine ⟨hc, hm, ?_⟩
  rw [energyResidual_def, he, hq]
  ext x
  simp [add_apply, SmoothMap.const_apply]

/-- **Counterexample to unaugmented solution-set preservation** (and non-constant unsteady
witness): `unsteadySourceConfig` satisfies `R[u] = 0` (`u ∈ lesSolutionSet ⊤ ⊤`) and gives
`(u, qDotField u) ∈ augmentedSolutionSet ⊤ ⊤` with non-zero source `Q̇ω = -1`, whereas its
unaugmented pullback `Φ_2(u)` has `R_4[Φ_2(u)] = ∂_t(2t) + (-1) = 1 ≠ 0`
(`Φ_2(u) ∉ lesSolutionSet ⊤ ⊤`). -/
theorem counterexample_unaugmented_solution_not_preserved :
    ∃ u : ConfigSpace ⊤ ⊤,
      u ∈ lesSolutionSet ⊤ ⊤ ∧
        configPullbackSelf ⊤ ⊤ isDilationInvariant_top 2 (by norm_num) u ∉
          lesSolutionSet ⊤ ⊤ := by
  refine ⟨unsteadySourceConfig, unsteadySourceConfig_mem_lesSolutionSet, ?_⟩
  let v : ConfigSpace ⊤ ⊤ :=
    configPullbackSelf ⊤ ⊤ isDilationInvariant_top 2 (by norm_num) unsteadySourceConfig
  intro hv_sol
  have hv_apply : ∀ p : spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3),
      v p = mkConfigFiber 1 0 0 (2 * p.1.1) 0 0 0 0 0 (-1) := fun p ↦ by
    change configPullbackSelf ⊤ ⊤ isDilationInvariant_top 2 (by norm_num)
      unsteadySourceConfig p = _
    rw [configPullbackSelf_apply, unsteadySourceConfig_apply]
    rfl
  obtain ⟨-, -, hv_e, hv_q⟩ := unsteady_residuals_of_eq 2 v hv_apply
  have hres : energyResidual v = 0 :=
    (lesResidualMap_eq_zero_iff v).mp (mem_lesSolutionSet.mp hv_sol) |>.2.2
  rw [energyResidual_def, hv_e, hv_q] at hres
  have hval := congrArg (fun f : SmoothMap (spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3)) ℝ ↦
    f ⟨0, ⟨trivial, trivial⟩⟩) hres
  simp [add_apply, SmoothMap.const_apply] at hval
  norm_num at hval

/-- **Counterexample to the `-R_4 - Q̇ω` sign in the energy Lie derivative**: at
`z₀ = (0, (1, 0, 1, 1, 0, 0, 0, 0, 0, 1), 0)`, `ℒ_{pr^(1) X_dil} R_4(z₀) = 0 = -R_4(z₀) + Q̇ω`,
whereas `-R_4(z₀) - Q̇ω = -2 ≠ 0`. -/
theorem counterexample_lieDeriv_energy_sign :
    let z₀ : Spacetime × FirstJetFiber := (0, (mkConfigFiber 1 0 1 1 0 0 0 0 0 1, 0))
    directionalDeriv (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w 4)
      z₀ (prolongedDilationGenerator z₀) = 0 ∧
      -jetResidualMap z₀ 4 - qDotFiber z₀.2.1 ≠ 0 := by
  intro z₀
  rw [lieDeriv_jetResidual_energy]
  have hr : jetResidualMap z₀ 4 = 1 := by
    dsimp only [z₀]
    rw [jetResidualMap_zero_deriv_energy]
    simp
  have hq : qDotFiber z₀.2.1 = 1 := by
    simp [z₀]
  rw [hr, hq]
  norm_num

/-- **Non-trivial compressible LES solution witness**: a uniform steady state on
`⊤ : Opens Spacetime` with non-zero density `ρ̄ = 2`, non-zero velocity `ũ = (3, -1, 2)`,
non-zero pressure `p̄ = 5`, non-zero energy `Ē = 7`, non-zero viscous stress `τ̄_{ij} = 4`,
non-zero heat flux `q̄ = (1, 2, -3)`, non-zero subgrid stress `τ^{sgs}_{ij} = 2`, non-zero subgrid
enthalpy flux `H^{sgs} = (-1, 1, 0)`, non-zero subgrid viscous work `σ^{sgs}_{ij} = 3`, and
`Q̇ω = 0`. -/
def nontrivialLesSolution : ConfigSpace ⊤ ⊤ :=
  SmoothMap.const (mkConfigFiber 2 ![3, -1, 2] 5 7 (fun _ _ ↦ 4) ![1, 2, -3]
    (fun _ _ ↦ 2) ![-1, 1, 0] (fun _ _ ↦ 3) 0)

private theorem nontrivialLesSolution_apply
    (p : spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3)) :
    nontrivialLesSolution p =
      mkConfigFiber 2 ![3, -1, 2] 5 7 (fun _ _ ↦ 4) ![1, 2, -3]
        (fun _ _ ↦ 2) ![-1, 1, 0] (fun _ _ ↦ 3) 0 :=
  rfl

/-- Both `nontrivialLesSolution` and its spacetime dilation pullback `Φ_L(nontrivialLesSolution)`
are non-zero members of `lesSolutionSet ⊤ ⊤` for every `L > 0`. -/
theorem nontrivialLesSolution_mem_solutionSet (L : ℝ) (hL : 0 < L) :
    nontrivialLesSolution ≠ 0 ∧
      nontrivialLesSolution ∈ lesSolutionSet ⊤ ⊤ ∧
      configPullbackSelf ⊤ ⊤ isDilationInvariant_top L hL nontrivialLesSolution ∈
        lesSolutionSet ⊤ ⊤ := by
  have hne : nontrivialLesSolution ≠ 0 := by
    intro h
    have h0 : barrhoField nontrivialLesSolution ⟨0, ⟨trivial, trivial⟩⟩ = 0 := by
      rw [h, map_zero, zero_apply]
    rw [barrhoField_apply, nontrivialLesSolution_apply] at h0
    simp at h0
  have hsol : nontrivialLesSolution ∈ lesSolutionSet ⊤ ⊤ := by
    rw [mem_lesSolutionSet, lesResidualMap_eq_zero_iff]
    dsimp only [nontrivialLesSolution]
    refine ⟨continuityResidual_const _, fun i ↦ momentumResidual_const i _, ?_⟩
    rw [energyResidual_def, energyDerivResidual_const, zero_add]
    ext p
    rw [qDotField_apply, SmoothMap.const_apply, zero_apply]
    simp
  have hpull : configPullbackSelf ⊤ ⊤ isDilationInvariant_top L hL nontrivialLesSolution =
      nontrivialLesSolution := by
    ext p
    rw [configPullbackSelf_apply]
    rfl
  exact ⟨hne, hsol, by rw [hpull]; exact hsol⟩

/-- **Non-constant unsteady augmented LES solution witness**: pairing `unsteadySourceConfig`
(with time-varying energy `Ē(t, x) = t`, `ρ̄ = 1`) with `𝒬 = -1` produces a non-constant
solution with non-zero source in `augmentedSolutionSet ⊤ ⊤` preserved by `Φ̃_L`. -/
theorem unsteadySourceConfig_mem_augmentedSolutionSet :
    let w : AugmentedConfigSpace ⊤ ⊤ := (unsteadySourceConfig, SmoothMap.const (-1))
    w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w ∈ augmentedSolutionSet ⊤ ⊤ := by
  intro w
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : barrhoField w.1 ⟨0, ⟨trivial, trivial⟩⟩ = 0 := by
      rw [h, map_zero, zero_apply]
    have h1 : barrhoField w.1 ⟨0, ⟨trivial, trivial⟩⟩ = 1 := by
      dsimp [w]
      rw [barrhoField_apply, unsteadySourceConfig_apply]
      simp
    rw [h0] at h1
    norm_num at h1
  · intro h
    have h0 := congrArg (fun f : SmoothMap (spacetimeDomain (⊤ : Opens ℝ) (⊤ : Opens Space3)) ℝ ↦
      f ⟨0, ⟨trivial, trivial⟩⟩) h
    simp [w, SmoothMap.const_apply] at h0
  · obtain ⟨hc, hm, he, -⟩ := unsteady_residuals_of_eq 1 unsteadySourceConfig fun p ↦ by
      rw [unsteadySourceConfig_apply, one_mul]
    rw [mem_augmentedSolutionSet, augmentedResidualMap_eq_zero_iff]
    refine ⟨hc, hm, ?_⟩
    dsimp [w]
    rw [he]
    ext x
    simp [add_apply, SmoothMap.const_apply]

end Papers.arxiv_2609_11566

end
