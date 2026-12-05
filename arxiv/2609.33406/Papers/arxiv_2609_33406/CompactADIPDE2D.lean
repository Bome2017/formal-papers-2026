module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.CompactADIConvergence2D
public import Papers.arxiv_2609_33406.TruncationErrorBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Papers.arxiv_2609_33406.SingularQuadrature

/-!
# Mesh-Independent 2D ADI and Compact ADI Convergence from PDE Regularity

Formalizes the PDE-regularity bridges and mesh-independent convergence theorems for the 2D
weighted SYM L1-ADI schemes of Dakang Cen, Caixia Ou, Seakweng Vong, and Zhibo Wang, *Some new
numerical schemes for delay sub-diffusion equations via the idea of symmetry*, `arXiv:2609.33406v1`
under standard Lean axioms:

1. `compactSymL1ADI_2D_convergence_of_pde` (Section 3.4 Remark, L871–873): fourth-order compact
   2D ADI convergence from `C^6` spatial regularity and piecewise-in-time `BlockReg` bounds.
2. `dirichletLaplacian2D_consistency_le` and `symL1ADI_2D_convergence_of_pde` (Section 3.3
   `Theorem thm-conv-ADI`, L824–825): second-order 2D spatial consistency and mesh-independent
   convergence of the standard 2D weighted SYM L1-ADI scheme from `C^4` spatial regularity and
   piecewise-in-time `BlockReg` bounds.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Kronecker Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Grid-Pointwise `BlockReg` and Discrete Gradient Transfers -/

section GridRegularityTransfers

private noncomputable def coordCLM {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)] (p : ι) :
    DiscreteL2Space ι w →L[ℝ] ℝ :=
  (LinearMap.proj p ∘ₗ DiscreteL2Space.toFunLinearEquiv.toLinearMap).toContinuousLinearMap

private lemma basis_repr_discreteL2 {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℝ}
    (f : ℝ → ι → ℝ) (r : ℝ) :
    (⟨fun p ↦ f r p⟩ : DiscreteL2Space ι w) =
      ∑ p : ι, f r p • (⟨fun q ↦ if q = p then 1 else 0⟩ : DiscreteL2Space ι w) := by
  ext q
  rw [DiscreteL2Space.coe_mk, ← DiscreteL2Space.toFunLinearEquiv_apply, map_sum, Finset.sum_apply]
  simp [DiscreteL2Space.toFunLinearEquiv_apply, DiscreteL2Space.mk_apply]

private lemma gridStep_pos_mem_Ioo {m : ℕ} {L h : ℝ} (hL : 0 < L)
    (hh : h = L / ((m : ℝ) + 1)) :
    0 < h ∧ (m : ℝ) * h ≤ L ∧ ∀ i : Fin m, ((i : ℝ) + 1) * h ∈ Ioo 0 L := by
  have hh_pos : 0 < h := by rw [hh]; positivity
  have hm_le : (m : ℝ) * h ≤ L := by
    rw [hh, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨hh_pos, hm_le, fun i ↦ ⟨by positivity, ?_⟩⟩
  have hi : (i : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  calc ((i : ℝ) + 1) * h < ((m : ℝ) + 1) * h := mul_lt_mul_of_pos_right hi hh_pos
    _ = L := by rw [hh]; field_simp

private lemma coordCLM_iteratedDeriv_two_eq {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {a b : ℝ} {wGrid : ℝ → DiscreteL2Space ι w} (hcd : ContDiffOn ℝ 2 wGrid (Ioo a b))
    (hcoord : ∀ p : ι, ∀ r ∈ Ioo a b, deriv wGrid r p = deriv (fun s ↦ wGrid s p) r) :
    ∀ r ∈ Ioo a b, ∀ p : ι,
      iteratedDeriv 2 wGrid r p = iteratedDeriv 2 (fun s ↦ wGrid s p) r := fun r hr p ↦ by
  have hev : (fun s ↦ coordCLM (w := w) p (deriv wGrid s)) =ᶠ[𝓝 r]
      deriv (fun z ↦ wGrid z p) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ hcoord p s hs
  have hd1 : HasDerivAt (fun s ↦ coordCLM (w := w) p (deriv wGrid s))
      (coordCLM (w := w) p (iteratedDeriv 2 wGrid r)) r :=
    (coordCLM p).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_of_contDiffOn_two hcd hr).2
  conv_rhs => rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← hev.deriv_eq, hd1.deriv]; rfl

private lemma norm_discreteL2_le_of_pointwise {m₁ m₂ : ℕ} {L₁ L₂ h₁ h₂ B : ℝ} [Fact (0 < h₁ * h₂)]
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh₁ : h₁ = L₁ / ((m₁ : ℝ) + 1))
    (hh₂ : h₂ = L₂ / ((m₂ : ℝ) + 1)) (hB : 0 ≤ B)
    (v : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (hpt : ∀ p, |v p| ≤ B) :
    ‖v‖ ≤ Real.sqrt (L₁ * L₂) * B := by
  obtain ⟨_, hm1_le, _⟩ := gridStep_pos_mem_Ioo hL₁ hh₁
  obtain ⟨_, hm2_le, _⟩ := gridStep_pos_mem_Ioo hL₂ hh₂
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (L₁ * L₂) * B) ^ 2 := by
    rw [DiscreteL2Space.norm_sq_eq_sum, mul_pow, Real.sq_sqrt (mul_pos hL₁ hL₂).le]
    calc (h₁ * h₂) * ∑ p : Fin m₁ × Fin m₂, v p ^ 2
        ≤ (h₁ * h₂) * ∑ _p : Fin m₁ × Fin m₂, B ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun p _ ↦ by
            rw [← sq_abs (v p)]; exact sq_le_sq' (by linarith [abs_nonneg (v p), hpt p]) (hpt p))
          (Fact.out : 0 < h₁ * h₂).le
      _ = ((m₁ : ℝ) * h₁) * ((m₂ : ℝ) * h₂) * B ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
      _ ≤ L₁ * L₂ * B ^ 2 := mul_le_mul_of_nonneg_right
          (mul_le_mul hm1_le hm2_le (by positivity) hL₁.le) (sq_nonneg B)
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

private lemma blockReg_discreteL2_of_pointwise {m₁ m₂ : ℕ} {L₁ L₂ h₁ h₂ C σ a b : ℝ}
    [Fact (0 < h₁ * h₂)] (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh₁ : h₁ = L₁ / ((m₁ : ℝ) + 1)) (hh₂ : h₂ = L₂ / ((m₂ : ℝ) + 1)) (hC : 0 ≤ C)
    (w : ℝ → ℝ → ℝ → ℝ)
    (hw : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, BlockReg C σ a b (fun s ↦ w x y s)) :
    let x₁ : Fin m₁ → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    let x₂ : Fin m₂ → ℝ := fun j ↦ ((j : ℝ) + 1) * h₂
    BlockReg (Real.sqrt (L₁ * L₂) * C) σ a b (fun s ↦
      (⟨fun p ↦ w (x₁ p.1) (x₂ p.2) s⟩ : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))) := by
  intro x₁ x₂
  obtain ⟨_, _, hx_mem⟩ := gridStep_pos_mem_Ioo hL₁ hh₁
  obtain ⟨_, _, hy_mem⟩ := gridStep_pos_mem_Ioo hL₂ hh₂
  let e : Fin m₁ × Fin m₂ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun p ↦ ⟨fun q ↦ if q = p then 1 else 0⟩
  let wGrid : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun s ↦ ⟨fun p ↦ w (x₁ p.1) (x₂ p.2) s⟩
  have heq : wGrid = fun s ↦ ∑ p : Fin m₁ × Fin m₂, w (x₁ p.1) (x₂ p.2) s • e p :=
    funext fun s ↦ basis_repr_discreteL2 (fun r (p : Fin m₁ × Fin m₂) ↦ w (x₁ p.1) (x₂ p.2) r) s
  have hcont : ContinuousOn wGrid (Icc a b) := by
    rw [heq]
    exact Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun p s hp ih ↦ by
      simp only [Finset.sum_insert hp]
      exact ((hw _ (hx_mem p.1) _ (hy_mem p.2)).1.smul continuousOn_const).add ih
  have hcd : ContDiffOn ℝ 2 wGrid (Ioo a b) := by
    rw [heq]; exact ContDiffOn.sum fun p _ ↦
      (hw _ (hx_mem p.1) _ (hy_mem p.2)).2.1.smul contDiffOn_const
  have hcoord_d1 : ∀ r ∈ Ioo a b, ∀ p : Fin m₁ × Fin m₂,
      deriv wGrid r p = deriv (fun s ↦ w (x₁ p.1) (x₂ p.2) s) r := fun r hr p ↦
    ((coordCLM p (w := h₁ * h₂)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_of_contDiffOn_two hcd hr).1).deriv.symm
  have hcoord_d2 := coordCLM_iteratedDeriv_two_eq hcd fun p r hr ↦ hcoord_d1 r hr p
  refine ⟨hcont, hcd, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hnn : 0 ≤ C * (1 + (r - a) ^ (σ - 1)) := by
      have : 0 ≤ (r - a) ^ (σ - 1) := Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      positivity
    refine (norm_discreteL2_le_of_pointwise hL₁ hL₂ hh₁ hh₂ hnn _ fun p ↦ ?_).trans_eq (by ring)
    rw [hcoord_d1 r hr p]; exact (hw _ (hx_mem p.1) _ (hy_mem p.2)).2.2.1 r hr
  · have hnn : 0 ≤ C * (1 + (r - a) ^ (σ - 2)) := by
      have : 0 ≤ (r - a) ^ (σ - 2) := Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      positivity
    refine (norm_discreteL2_le_of_pointwise hL₁ hL₂ hh₁ hh₂ hnn _ fun p ↦ ?_).trans_eq (by ring)
    rw [hcoord_d2 r hr p]; exact (hw _ (hx_mem p.1) _ (hy_mem p.2)).2.2.2 r hr

private lemma diffBidiag_mulVec_grid_eq (m : ℕ) {L h : ℝ} (hL : 0 < L)
    (hh : h = L / ((m : ℝ) + 1)) (g : ℝ → ℝ) (hg0 : g 0 = 0) (hgL : g L = 0)
    (j : Fin (m + 1)) :
    h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ (fun i : Fin m ↦ g (((i : ℝ) + 1) * h))) j =
      (g (((j : ℝ) + 1) * h) - g ((j : ℝ) * h)) / h := by
  have hsum : ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ (fun i : Fin m ↦ g (((i : ℝ) + 1) * h))) j =
      (if hj : j.1 < m then g (((j.1 : ℝ) + 1) * h) else 0) -
        (if h0 : 0 < j.1 then g ((((j.1 - 1 : ℕ) : ℝ) + 1) * h) else 0) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, Matrix.diffBidiagMatrix_apply]
    have hterm : ∀ i : Fin m, (if i.1 = j.1 then (1 : ℝ) else if i.1 + 1 = j.1 then -1 else 0) *
          g (((i : ℝ) + 1) * h) =
        (if i.1 = j.1 then g (((j.1 : ℝ) + 1) * h) else 0) -
          (if i.1 + 1 = j.1 then g ((((j.1 - 1 : ℕ) : ℝ) + 1) * h) else 0) := fun i ↦ by
      by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.1 + 1 = j.1
      · omega
      · rw [ite_eq_left h1, one_mul, ite_eq_left h1, ite_eq_right h2, sub_zero, h1]
      · have hi : i.1 = j.1 - 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, hi]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, zero_mul, ite_eq_right h1, ite_eq_right h2,
          sub_self]
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    · split_ifs with hj
      · have hcon : (∑ i : Fin m, if i.1 = j.1 then g (((j.1 : ℝ) + 1) * h) else 0) =
            ∑ i : Fin m, if i = ⟨j.1, hj⟩ then g (((j.1 : ℝ) + 1) * h) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases h : i = ⟨j.1, hj⟩
            · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right (fun heq ↦ h (Fin.ext heq)), ite_eq_right h]
        rw [hcon]; simp
      · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ i.isLt) hj
    · split_ifs with h0
      · have hjm : j.1 - 1 < m := by omega
        have hcon : (∑ i : Fin m, if i.1 + 1 = j.1 then g ((((j.1 - 1 : ℕ) : ℝ) + 1) * h) else 0) =
            ∑ i : Fin m, if i = ⟨j.1 - 1, hjm⟩ then g ((((j.1 - 1 : ℕ) : ℝ) + 1) * h) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases h : i = ⟨j.1 - 1, hjm⟩
            · subst h; rw [ite_eq_left (by dsimp; omega), ite_eq_left rfl]
            · rw [ite_eq_right (fun heq ↦ h (Fin.ext (by dsimp; omega))), ite_eq_right h]
        rw [hcon]; simp
      · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hsum, div_eq_inv_mul]
  congr 1; congr 1
  · split_ifs with hj
    · rfl
    · have hjm : j.1 = m := by omega
      rw [hjm, show ((m : ℝ) + 1) * h = L by rw [hh]; field_simp, hgL]
  · split_ifs with h0
    · rw [Nat.cast_sub h0, Nat.cast_one]; ring_nf
    · have hj0 : j.1 = 0 := by omega
      rw [hj0]; simp [hg0]

private lemma norm_discreteGrad2DCLM_grid_le_of_deriv {m₁ m₂ : ℕ} {L₁ L₂ h₁ h₂ M : ℝ}
    [Fact (0 < h₁ * h₂)] (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh₁ : h₁ = L₁ / ((m₁ : ℝ) + 1))
    (hh₂ : h₂ = L₂ / ((m₂ : ℝ) + 1)) (hM : 0 ≤ M) (g : ℝ → ℝ → ℝ)
    (hgx_bd : ∀ y ∈ Ioo 0 L₂, g 0 y = 0 ∧ g L₁ y = 0)
    (hgy_bd : ∀ x ∈ Ioo 0 L₁, g x 0 = 0 ∧ g x L₂ = 0)
    (hgx_cd : ∀ y ∈ Ioo 0 L₂, ContinuousOn (fun x ↦ g x y) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ g x y) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ g z y) x| ≤ M)
    (hgy_cd : ∀ x ∈ Ioo 0 L₁, ContinuousOn (fun y ↦ g x y) (Icc 0 L₂) ∧
      DifferentiableOn ℝ (fun y ↦ g x y) (Ioo 0 L₂) ∧
      ∀ y ∈ Ioo 0 L₂, |deriv (fun z ↦ g x z) y| ≤ M) :
    let x₁ : Fin m₁ → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    let x₂ : Fin m₂ → ℝ := fun j ↦ ((j : ℝ) + 1) * h₂
    ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ ⟨fun p ↦ g (x₁ p.1) (x₂ p.2)⟩‖ ≤
      Real.sqrt (2 * L₁ * L₂) * M := by
  intro x₁ x₂
  obtain ⟨hh₁_pos, hm1_le, hx_mem⟩ := gridStep_pos_mem_Ioo hL₁ hh₁
  obtain ⟨hh₂_pos, hm2_le, hy_mem⟩ := gridStep_pos_mem_Ioo hL₂ hh₂
  have hmvt : ∀ {L : ℝ} {f : ℝ → ℝ} (hf_c : ContinuousOn f (Icc 0 L))
      (hf_d : DifferentiableOn ℝ f (Ioo 0 L)) (hf_m : ∀ z ∈ Ioo 0 L, |deriv f z| ≤ M)
      {a b : ℝ}, 0 ≤ a → a < b → b ≤ L → |(f b - f a) / (b - a)| ≤ M := by
    intro L f hf_c hf_d hf_m a b ha hab hb
    have hsub_cc : Icc a b ⊆ Icc 0 L := Icc_subset_Icc ha hb
    have hsub_oo : Ioo a b ⊆ Ioo 0 L := Ioo_subset_Ioo ha hb
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab (hf_c.mono hsub_cc)
      fun z hz ↦ ((hf_d z (hsub_oo hz)).differentiableAt
        (Ioo_mem_nhds (hsub_oo hz).1 (hsub_oo hz).2)).hasDerivAt
    rw [← hslope]; exact hf_m ξ (hsub_oo hξ)
  let G := discreteGrad2DCLM m₁ m₂ h₁ h₂ ⟨fun p ↦ g (x₁ p.1) (x₂ p.2)⟩
  have hinl : ∀ q : Fin (m₁ + 1) × Fin m₂, |G (Sum.inl q)| ≤ M := fun q ↦ by
    dsimp [G, x₁]
    have h1 := hgx_bd (x₂ q.2) (hy_mem q.2)
    have h2 := hgx_cd (x₂ q.2) (hy_mem q.2)
    rw [diffBidiag_mulVec_grid_eq m₁ hL₁ hh₁ (fun x ↦ g x (x₂ q.2)) h1.1 h1.2 q.1]
    have hb_le : ((q.1 : ℝ) + 1) * h₁ ≤ L₁ := by
      calc ((q.1 : ℝ) + 1) * h₁ ≤ ((m₁ : ℝ) + 1) * h₁ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp q.1.isLt)) hh₁_pos.le
        _ = L₁ := by rw [hh₁]; field_simp
    have hsub : ((q.1 : ℝ) + 1) * h₁ - (q.1 : ℝ) * h₁ = h₁ := by ring
    have hbd := hmvt (L := L₁) h2.1 h2.2.1 h2.2.2 (a := (q.1 : ℝ) * h₁) (b := ((q.1 : ℝ) + 1) * h₁)
      (by positivity) (by linarith [hh₁_pos]) hb_le
    rwa [hsub] at hbd
  have hinr : ∀ q : Fin m₁ × Fin (m₂ + 1), |G (Sum.inr q)| ≤ M := fun q ↦ by
    dsimp [G, x₂]
    have h1 := hgy_bd (x₁ q.1) (hx_mem q.1)
    have h2 := hgy_cd (x₁ q.1) (hx_mem q.1)
    rw [diffBidiag_mulVec_grid_eq m₂ hL₂ hh₂ (fun y ↦ g (x₁ q.1) y) h1.1 h1.2 q.2]
    have hb_le : ((q.2 : ℝ) + 1) * h₂ ≤ L₂ := by
      calc ((q.2 : ℝ) + 1) * h₂ ≤ ((m₂ : ℝ) + 1) * h₂ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp q.2.isLt)) hh₂_pos.le
        _ = L₂ := by rw [hh₂]; field_simp
    have hsub : ((q.2 : ℝ) + 1) * h₂ - (q.2 : ℝ) * h₂ = h₂ := by ring
    have hbd := hmvt (L := L₂) h2.1 h2.2.1 h2.2.2 (a := (q.2 : ℝ) * h₂) (b := ((q.2 : ℝ) + 1) * h₂)
      (by positivity) (by linarith [hh₂_pos]) hb_le
    rwa [hsub] at hbd
  have hL1_eq : ((m₁ : ℝ) + 1) * h₁ = L₁ := by rw [hh₁]; field_simp
  have hL2_eq : ((m₂ : ℝ) + 1) * h₂ = L₂ := by rw [hh₂]; field_simp
  have hsq : ‖G‖ ^ 2 ≤ (Real.sqrt (2 * L₁ * L₂) * M) ^ 2 := by
    rw [DiscreteL2Space.norm_sq_eq_sum, Fintype.sum_sum_type, mul_pow,
      Real.sq_sqrt (by positivity)]
    have hs1 : ∑ q : Fin (m₁ + 1) × Fin m₂, G (Sum.inl q) ^ 2 ≤
        ∑ _q : Fin (m₁ + 1) × Fin m₂, M ^ 2 := Finset.sum_le_sum fun q _ ↦ by
      rw [← sq_abs (G (Sum.inl q))]
      exact sq_le_sq' (by linarith [abs_nonneg (G (Sum.inl q)), hinl q]) (hinl q)
    have hs2 : ∑ q : Fin m₁ × Fin (m₂ + 1), G (Sum.inr q) ^ 2 ≤
        ∑ _q : Fin m₁ × Fin (m₂ + 1), M ^ 2 := Finset.sum_le_sum fun q _ ↦ by
      rw [← sq_abs (G (Sum.inr q))]
      exact sq_le_sq' (by linarith [abs_nonneg (G (Sum.inr q)), hinr q]) (hinr q)
    have hc1 : (∑ _q : Fin (m₁ + 1) × Fin m₂, M ^ 2) = ((m₁ : ℝ) + 1) * (m₂ : ℝ) * M ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hc2 : (∑ _q : Fin m₁ × Fin (m₂ + 1), M ^ 2) = (m₁ : ℝ) * ((m₂ : ℝ) + 1) * M ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hmul : (h₁ * h₂) * (((m₁ : ℝ) + 1) * (m₂ : ℝ) * M ^ 2 +
        (m₁ : ℝ) * ((m₂ : ℝ) + 1) * M ^ 2) ≤ 2 * L₁ * L₂ * M ^ 2 := by
      have ht1 : (((m₁ : ℝ) + 1) * h₁) * ((m₂ : ℝ) * h₂) ≤ L₁ * L₂ := by
        rw [hL1_eq]; exact mul_le_mul_of_nonneg_left hm2_le hL₁.le
      have ht2 : ((m₁ : ℝ) * h₁) * (((m₂ : ℝ) + 1) * h₂) ≤ L₁ * L₂ := by
        rw [hL2_eq]; exact mul_le_mul_of_nonneg_right hm1_le hL₂.le
      calc (h₁ * h₂) * (((m₁ : ℝ) + 1) * (m₂ : ℝ) * M ^ 2 + (m₁ : ℝ) * ((m₂ : ℝ) + 1) * M ^ 2)
          = ((((m₁ : ℝ) + 1) * h₁) * ((m₂ : ℝ) * h₂) +
              ((m₁ : ℝ) * h₁) * (((m₂ : ℝ) + 1) * h₂)) * M ^ 2 := by ring
        _ ≤ (L₁ * L₂ + L₁ * L₂) * M ^ 2 := mul_le_mul_of_nonneg_right (add_le_add ht1 ht2)
            (sq_nonneg M)
        _ = 2 * L₁ * L₂ * M ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (Fact.out : 0 < h₁ * h₂).le).trans
      (by rw [hc1, hc2]; exact hmul)
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

private lemma blockReg_gradLike2D_of_pointwise {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m₁ m₂ : ℕ} {L₁ L₂ h₁ h₂ τ C α cD : ℝ} {K l : ℕ} [Fact (0 < h₁ * h₂)]
    (D : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ] E) (hcD : 0 ≤ cD)
    (hD : ∀ v, ‖D v‖ ≤ cD * ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ v‖)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hτ : 0 < τ)
    (hh₁ : h₁ = L₁ / ((m₁ : ℝ) + 1)) (hh₂ : h₂ = L₂ / ((m₂ : ℝ) + 1)) (hC : 0 ≤ C)
    (hl1 : 1 ≤ l) (hlK : l ≤ K) (u : ℝ → ℝ → ℝ → ℝ)
    (hu_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ),
      (∀ y ∈ Ioo 0 L₂, u 0 y s = 0 ∧ u L₁ y s = 0) ∧
      (∀ x ∈ Ioo 0 L₁, u x 0 s = 0 ∧ u x L₂ s = 0))
    (hu_reg : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂,
      BlockReg C ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x y s))
    (hu_grad1 : ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      (∀ y ∈ Ioo 0 L₂, ContinuousOn (fun x ↦ deriv (fun r ↦ u x y r) s) (Icc 0 L₁) ∧
        DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x y r) s) (Ioo 0 L₁) ∧
        ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z y r) s) x| ≤
          C * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1))) ∧
      (∀ x ∈ Ioo 0 L₁, ContinuousOn (fun y ↦ deriv (fun r ↦ u x y r) s) (Icc 0 L₂) ∧
        DifferentiableOn ℝ (fun y ↦ deriv (fun r ↦ u x y r) s) (Ioo 0 L₂) ∧
        ∀ y ∈ Ioo 0 L₂, |deriv (fun z ↦ deriv (fun r ↦ u x z r) s) y| ≤
          C * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1))))
    (hu_grad2 : ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      (∀ y ∈ Ioo 0 L₂, ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Icc 0 L₁) ∧
        DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Ioo 0 L₁) ∧
        ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z y r) s) x| ≤
          C * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))) ∧
      (∀ x ∈ Ioo 0 L₁, ContinuousOn (fun y ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Icc 0 L₂) ∧
        DifferentiableOn ℝ (fun y ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Ioo 0 L₂) ∧
        ∀ y ∈ Ioo 0 L₂, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u x z r) s) y| ≤
          C * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2)))) :
    let x₁ : Fin m₁ → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    let x₂ : Fin m₂ → ℝ := fun j ↦ ((j : ℝ) + 1) * h₂
    let uGrid : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
      fun s ↦ ⟨fun p ↦ u (x₁ p.1) (x₂ p.2) s⟩
    BlockReg (cD * Real.sqrt (2 * L₁ * L₂) * C) ((l : ℝ) * α)
      (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ D (uGrid s)) := by
  intro x₁ x₂ uGrid
  have hw_u := blockReg_discreteL2_of_pointwise hL₁ hL₂ hh₁ hh₂ hC u hu_reg
  have hw_c := hw_u.comp_clm D
  let a := ((l : ℝ) - 1) * τ; let b := (l : ℝ) * τ
  have ha0 : 0 ≤ a := mul_nonneg (by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    linarith) hτ.le
  have hbK : b ≤ (K : ℝ) * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hlK) hτ.le
  have hsub_ab : Ioo a b ⊆ Icc 0 ((K : ℝ) * τ) := fun s hs ↦ ⟨ha0.trans hs.1.le, hs.2.le.trans hbK⟩
  have hcd_u := hw_u.2.1
  have hcoord_d1 : ∀ r ∈ Ioo a b, ∀ p : Fin m₁ × Fin m₂,
      deriv uGrid r p = deriv (fun s ↦ u (x₁ p.1) (x₂ p.2) s) r := fun r hr p ↦
    ((coordCLM p (w := h₁ * h₂)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_of_contDiffOn_two hcd_u hr).1).deriv.symm
  have hcoord_d2 := coordCLM_iteratedDeriv_two_eq hcd_u fun p r hr ↦ hcoord_d1 r hr p
  have hbd0 : ∀ s ∈ Ioo a b,
      (∀ y ∈ Ioo 0 L₂, deriv (fun r ↦ u 0 y r) s = 0 ∧ deriv (fun r ↦ u L₁ y r) s = 0 ∧
        iteratedDeriv 2 (fun r ↦ u 0 y r) s = 0 ∧
        iteratedDeriv 2 (fun r ↦ u L₁ y r) s = 0) ∧
      (∀ x ∈ Ioo 0 L₁, deriv (fun r ↦ u x 0 r) s = 0 ∧ deriv (fun r ↦ u x L₂ r) s = 0 ∧
        iteratedDeriv 2 (fun r ↦ u x 0 r) s = 0 ∧
        iteratedDeriv 2 (fun r ↦ u x L₂ r) s = 0) := fun s hs ↦ by
    have hnh : Ioo a b ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
    refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · have h0 : (fun r ↦ u 0 y r) =ᶠ[𝓝 s] 0 :=
        Filter.eventuallyEq_of_mem hnh fun r hr ↦ ((hu_bd r (hsub_ab hr)).1 y hy).1
      have hL : (fun r ↦ u L₁ y r) =ᶠ[𝓝 s] 0 :=
        Filter.eventuallyEq_of_mem hnh fun r hr ↦ ((hu_bd r (hsub_ab hr)).1 y hy).2
      exact ⟨by simp [h0.deriv_eq], by simp [hL.deriv_eq],
        by simp [h0.iteratedDeriv_eq 2], by simp [hL.iteratedDeriv_eq 2]⟩
    · have h0 : (fun r ↦ u x 0 r) =ᶠ[𝓝 s] 0 :=
        Filter.eventuallyEq_of_mem hnh fun r hr ↦ ((hu_bd r (hsub_ab hr)).2 x hx).1
      have hL : (fun r ↦ u x L₂ r) =ᶠ[𝓝 s] 0 :=
        Filter.eventuallyEq_of_mem hnh fun r hr ↦ ((hu_bd r (hsub_ab hr)).2 x hx).2
      exact ⟨by simp [h0.deriv_eq], by simp [hL.deriv_eq],
        by simp [h0.iteratedDeriv_eq 2], by simp [hL.iteratedDeriv_eq 2]⟩
  refine ⟨hw_c.1, hw_c.2.1, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hd_eq : deriv (fun s ↦ D (uGrid s)) r = D (deriv uGrid r) :=
      (D.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_of_contDiffOn_two hcd_u hr).1).deriv
    have hgu_eq : deriv uGrid r = ⟨fun p ↦ deriv (fun s ↦ u (x₁ p.1) (x₂ p.2) s) r⟩ := by
      ext p; exact hcoord_d1 r hr p
    have hnn : 0 ≤ C * (1 + (r - a) ^ ((l : ℝ) * α - 1)) := by
      have : 0 ≤ (r - a) ^ ((l : ℝ) * α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      positivity
    have hfd := norm_discreteGrad2DCLM_grid_le_of_deriv hL₁ hL₂ hh₁ hh₂ hnn
      (fun x y ↦ deriv (fun s ↦ u x y s) r)
      (fun y hy ↦ ⟨((hbd0 r hr).1 y hy).1, ((hbd0 r hr).1 y hy).2.1⟩)
      (fun x hx ↦ ⟨((hbd0 r hr).2 x hx).1, ((hbd0 r hr).2 x hx).2.1⟩)
      (hu_grad1 r hr).1 (hu_grad1 r hr).2
    rw [hd_eq, hgu_eq]
    exact (hD _).trans ((mul_le_mul_of_nonneg_left hfd hcD).trans_eq (by ring))
  · have hev : (fun s ↦ deriv (fun z ↦ D (uGrid z)) s) =ᶠ[𝓝 r] fun s ↦ D (deriv uGrid s) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦
        (D.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_of_contDiffOn_two hcd_u hs).1).deriv
    have hd2_has : HasDerivAt (fun s ↦ D (deriv uGrid s)) (D (iteratedDeriv 2 uGrid r)) r :=
      D.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_of_contDiffOn_two hcd_u hr).2
    have hd2_eq : iteratedDeriv 2 (fun s ↦ D (uGrid s)) r = D (iteratedDeriv 2 uGrid r) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd2_has.deriv]
    have hgu2_eq : iteratedDeriv 2 uGrid r =
        ⟨fun p ↦ iteratedDeriv 2 (fun s ↦ u (x₁ p.1) (x₂ p.2) s) r⟩ := by
      ext p; exact hcoord_d2 r hr p
    have hnn : 0 ≤ C * (1 + (r - a) ^ ((l : ℝ) * α - 2)) := by
      have : 0 ≤ (r - a) ^ ((l : ℝ) * α - 2) := Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      positivity
    have hfd := norm_discreteGrad2DCLM_grid_le_of_deriv hL₁ hL₂ hh₁ hh₂ hnn
      (fun x y ↦ iteratedDeriv 2 (fun s ↦ u x y s) r)
      (fun y hy ↦ ⟨((hbd0 r hr).1 y hy).2.2.1, ((hbd0 r hr).1 y hy).2.2.2⟩)
      (fun x hx ↦ ⟨((hbd0 r hr).2 x hx).2.2.1, ((hbd0 r hr).2 x hx).2.2.2⟩)
      (hu_grad2 r hr).1 (hu_grad2 r hr).2
    rw [hd2_eq, hgu2_eq]
    exact (hD _).trans ((mul_le_mul_of_nonneg_left hfd hcD).trans_eq (by ring))

end GridRegularityTransfers

/-! ### 2. Mesh-Independent 2D Compact ADI Convergence Theorem -/

section PDEConvergence2D

private lemma compactSymL1ConvConst2D_pos {L₁ L₂ τ γ α β C_u_sum C_v_sum C_s C_mix' : ℝ}
    {K : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hβ : β = α / 2) (hK : 1 ≤ K) (hCu : 0 < C_u_sum) (hCv : 0 < C_v_sum)
    (hCmix' : 0 ≤ C_mix') :
    0 < compactSymL1ConvConst2D τ γ α K L₁ L₂ C_u_sum C_v_sum C_s C_mix' := by
  have hM_nn : 0 ≤ ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β) :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.Gamma_pos_of_pos (by linarith)).le
  have hterm_nn : 0 ≤ (((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)) *
      (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3 * C_mix' :=
    mul_nonneg (mul_nonneg hM_nn
      (pow_nonneg (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (by positivity)).le 3)) hCmix'
  have hA_pos : 0 < 4 * max (C_v_sum + C_u_sum + (((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)) *
      (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3 * C_mix')
      ((((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)) * C_s) := by
    have hsum_pos : 0 < C_v_sum + C_u_sum + (((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)) *
        (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3 * C_mix' := by linarith
    exact mul_pos (by norm_num) (lt_of_lt_of_le hsum_pos (le_max_left _ _))
  have hq_nn : 0 ≤ 2 * min L₁ L₂ * (((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)) :=
    mul_nonneg (mul_nonneg two_pos.le (lt_min hL₁ hL₂).le) hM_nn
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [compactSymL1ConvConst2D_def, ← hβ, Function.iterate_succ_apply']
  let step : ℝ → ℝ := fun x ↦ 4 * max (C_v_sum + C_u_sum + ((((K' + 1 : ℕ) : ℝ) * τ) ^ β /
      Real.Gamma (1 + β)) * (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3 * C_mix')
      (((((K' + 1 : ℕ) : ℝ) * τ) ^ β / Real.Gamma (1 + β)) * C_s) +
      (2 * min L₁ L₂ * ((((K' + 1 : ℕ) : ℝ) * τ) ^ β / Real.Gamma (1 + β))) * x
  have hiter : ∀ n : ℕ, 0 ≤ step^[n] 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']; dsimp [step]
      exact add_nonneg hA_pos.le (mul_nonneg hq_nn ih)
  change 0 < step (step^[K'] 0)
  have hit := hiter K'; dsimp [step]
  nlinarith [mul_nonneg hq_nn hit]

private lemma pde_grid_equations_2D {m₁ m₂ N K : ℕ} {L₁ L₂ h₁ h₂ τ γ α β C_u C_v : ℝ}
    [Fact (0 < h₁ * h₂)] (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hτ : 0 < τ) (hγ : 0 < γ) (hα0 : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hh₁ : h₁ = L₁ / ((m₁ : ℝ) + 1)) (hh₂ : h₂ = L₂ / ((m₂ : ℝ) + 1))
    (hN : 1 ≤ N) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v) (u v a₀ f : ℝ → ℝ → ℝ → ℝ)
    (hv0 : ∀ x y, v x y 0 = 0)
    (hu_hist : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Icc (-τ) 0, u x y s = a₀ x y s)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      v x y s = caputoDeriv β 0 (fun r ↦ u x y r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      caputoDeriv β 0 (fun r ↦ v x y r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' y s) (Icc 0 L₁) x +
          -iteratedDerivWithin 2 (fun y' ↦ u x y' s) (Icc 0 L₂) y) +
        u x y (s - τ) = f x y s)
    (hv_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂,
      BlockReg C_v ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ v x y s))
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x y s)) :
    let t := symGradedNode τ γ N
    let x₁ : Fin m₁ → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    let x₂ : Fin m₂ → ℝ := fun j ↦ ((j : ℝ) + 1) * h₂
    let uGrid : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
      fun s ↦ ⟨fun p ↦ u (x₁ p.1) (x₂ p.2) s⟩
    let vGrid : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
      fun s ↦ ⟨fun p ↦ v (x₁ p.1) (x₂ p.2) s⟩
    let negDeltaU : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun k ↦
      ⟨fun p ↦ -iteratedDerivWithin 2 (fun x' ↦ u x' (x₂ p.2) (t k)) (Icc 0 L₁) (x₁ p.1) +
        -iteratedDerivWithin 2 (fun y' ↦ u (x₁ p.1) y' (t k)) (Icc 0 L₂) (x₂ p.2)⟩
    vGrid 0 = 0 ∧
    (∀ k ∈ Finset.Icc 1 (2 * N), uGrid (t k) = ⟨fun p ↦ a₀ (x₁ p.1) (x₂ p.2) (t k)⟩) ∧
    (∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      vGrid (t k) = caputoDeriv β 0 uGrid (t k)) ∧
    (∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      caputoDeriv β 0 vGrid (t k) + negDeltaU k + uGrid (t k - τ) =
        ⟨fun p ↦ f (x₁ p.1) (x₂ p.2) (t k)⟩) := by
  intro t x₁ x₂ uGrid vGrid negDeltaU
  obtain ⟨_, _, hx_mem⟩ := gridStep_pos_mem_Ioo hL₁ hh₁
  obtain ⟨_, _, hy_mem⟩ := gridStep_pos_mem_Ioo hL₂ hh₂
  have ht_mono : StrictMono t := strictMono_symGradedNode hτ hγ hN
  have ht_Ioc : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), t k ∈ Ioc 0 ((K : ℝ) * τ) :=
    fun k hk ↦ by
      have hkm := Finset.mem_Icc.mp hk
      have ht0 : t (2 * N) = 0 := symGradedNode_two_mul τ hN hγ.ne'
      have htK : t (2 * (K + 1) * N) = (K : ℝ) * τ := by
        simpa using symGradedNode_two_mul_mul τ hN hγ.ne' (K + 1)
      exact ⟨ht0 ▸ ht_mono (by omega), htK ▸ ht_mono.monotone hkm.2⟩
  have hu_reg_l2 : ∀ l ∈ Finset.Icc 1 K,
      BlockReg (Real.sqrt (L₁ * L₂) * C_u) ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ)
        uGrid := fun l hl ↦
    blockReg_discreteL2_of_pointwise (m₁ := m₁) (m₂ := m₂) hL₁ hL₂ hh₁ hh₂ hCu u (hu_reg l hl)
  have hv_reg_l2 : ∀ l ∈ Finset.Icc 1 K,
      BlockReg (Real.sqrt (L₁ * L₂) * C_v) ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ)
        vGrid := fun l hl ↦
    blockReg_discreteL2_of_pointwise (m₁ := m₁) (m₂ := m₂) hL₁ hL₂ hh₁ hh₂ hCv v (hv_reg l hl)
  have hσ_v : ∀ l ∈ Finset.Icc 1 K, 0 < (l : ℝ) * β := fun l hl ↦
    mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hl).1) hβ0
  have hσ_u : ∀ l ∈ Finset.Icc 1 K, 0 < (l : ℝ) * α := fun l hl ↦
    mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hl).1) hα0
  refine ⟨by ext p; exact hv0 (x₁ p.1) (x₂ p.2), fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hkm := Finset.mem_Icc.mp hk
    have htk_mem : t k ∈ Icc (-τ) 0 :=
      ⟨symGradedNode_zero τ γ N ▸ ht_mono.monotone (Nat.zero_le k),
        symGradedNode_two_mul τ hN hγ.ne' ▸ ht_mono.monotone hkm.2⟩
    ext p; exact hu_hist (x₁ p.1) (hx_mem p.1) (x₂ p.2) (hy_mem p.2) (t k) htk_mem
  · have hkm := Finset.mem_Icc.mp hk
    ext p
    have hc := clm_caputoDeriv_eq_of_blockReg (coordCLM (w := h₁ * h₂) p) hτ hγ hβ1
      (by positivity) hN (by omega) hkm.2 hσ_u hu_reg_l2
    rw [coordCLM] at hc; dsimp at hc
    rw [hc]; exact hv_eq (x₁ p.1) (hx_mem p.1) (x₂ p.2) (hy_mem p.2) (t k) (ht_Ioc k hk)
  · have hkm := Finset.mem_Icc.mp hk
    ext p
    have hc := clm_caputoDeriv_eq_of_blockReg (coordCLM (w := h₁ * h₂) p) hτ hγ hβ1
      (by positivity) hN (by omega) hkm.2 hσ_v hv_reg_l2
    rw [coordCLM] at hc; dsimp at hc
    rw [DiscreteL2Space.add_apply, DiscreteL2Space.add_apply, hc]
    exact hpde (x₁ p.1) (hx_mem p.1) (x₂ p.2) (hy_mem p.2) (t k) (ht_Ioc k hk)

private lemma pde_hRu_2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m₁ m₂ N K : ℕ} {L₁ L₂ h₁ h₂ τ γ α β C_u C_u_sum cD : ℝ} [Fact (0 < h₁ * h₂)]
    (D : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ] E) (hcD : 0 ≤ cD)
    (hD : ∀ v, ‖D v‖ ≤ cD * ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ v‖)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α)
    (hβ1 : β < 1) (hh₁ : h₁ = L₁ / ((m₁ : ℝ) + 1)) (hh₂ : h₂ = L₂ / ((m₂ : ℝ) + 1))
    (hN : 1 ≤ N) (hCu : 0 ≤ C_u) (u : ℝ → ℝ → ℝ → ℝ)
    (hu_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ),
      (∀ y ∈ Ioo 0 L₂, u 0 y s = 0 ∧ u L₁ y s = 0) ∧
      (∀ x ∈ Ioo 0 L₁, u x 0 s = 0 ∧ u x L₂ s = 0))
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x y s))
    (hu_grad1 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      (∀ y ∈ Ioo 0 L₂, ContinuousOn (fun x ↦ deriv (fun r ↦ u x y r) s) (Icc 0 L₁) ∧
        DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x y r) s) (Ioo 0 L₁) ∧
        ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z y r) s) x| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1))) ∧
      (∀ x ∈ Ioo 0 L₁, ContinuousOn (fun y ↦ deriv (fun r ↦ u x y r) s) (Icc 0 L₂) ∧
        DifferentiableOn ℝ (fun y ↦ deriv (fun r ↦ u x y r) s) (Ioo 0 L₂) ∧
        ∀ y ∈ Ioo 0 L₂, |deriv (fun z ↦ deriv (fun r ↦ u x z r) s) y| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1))))
    (hu_grad2 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      (∀ y ∈ Ioo 0 L₂, ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Icc 0 L₁) ∧
        DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Ioo 0 L₁) ∧
        ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z y r) s) x| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))) ∧
      (∀ x ∈ Ioo 0 L₁, ContinuousOn (fun y ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Icc 0 L₂) ∧
        DifferentiableOn ℝ (fun y ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Ioo 0 L₂) ∧
        ∀ y ∈ Ioo 0 L₂, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u x z r) s) y| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))))
    (hu_sum : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      (∀ l ∈ Finset.Icc 1 K,
        BlockReg (cD * Real.sqrt (2 * L₁ * L₂) * C_u) ((l : ℝ) * α)
          (((l : ℝ) - 1) * τ) ((l : ℝ) * τ)
          (fun r ↦ D (⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) r⟩ :
              DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)))) →
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
          ‖l1CaputoError τ γ β N j (fun r ↦ D
            (⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) r⟩ :
              DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)))‖ ≤
        C_u_sum * (N : ℝ) ^ (-min (γ * α) (2 - β))) :
    ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
        ‖D (l1CaputoError τ γ β N j (fun r ↦
          (⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) r⟩ :
            DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))))‖ ≤
        C_u_sum * (N : ℝ) ^ (-min (γ * α) (2 - β)) := fun k hk ↦ by
  have hγ0 : 0 < γ := by linarith
  have hkm := Finset.mem_Icc.mp hk
  have hu_reg_l2 : ∀ l ∈ Finset.Icc 1 K,
      BlockReg (Real.sqrt (L₁ * L₂) * C_u) ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ)
        (fun r ↦ (⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) r⟩ :
          DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))) := fun l hl ↦
    blockReg_discreteL2_of_pointwise (m₁ := m₁) (m₂ := m₂) hL₁ hL₂ hh₁ hh₂ hCu u (hu_reg l hl)
  have hσ_u : ∀ l ∈ Finset.Icc 1 K, 0 < (l : ℝ) * α := fun l hl ↦
    mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hl).1) hα0
  have hcongr : ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
      ‖D (l1CaputoError τ γ β N j (fun r ↦
        (⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) r⟩ :
          DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))))‖ =
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
        ‖l1CaputoError τ γ β N j (fun r ↦ D
          (⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) r⟩ :
            DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)))‖ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm := Finset.mem_Icc.mp hj
    rw [clm_l1CaputoError_eq D hτ hγ0 hβ1
      (by positivity) hN (by omega) (hjm.2.trans hkm.2) hσ_u hu_reg_l2]
  rw [hcongr]
  exact hu_sum k hk fun l hl ↦ by
    have hlm := Finset.mem_Icc.mp hl
    exact blockReg_gradLike2D_of_pointwise D hcD hD hL₁ hL₂ hτ hh₁ hh₂ hCu hlm.1 hlm.2 u
      hu_bd (hu_reg l hl) (hu_grad1 l hl) (hu_grad2 l hl)

private lemma symGradedNode_mem_Icc_zero {τ γ : ℝ} {K N j : ℕ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hN : 1 ≤ N) (hj : j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    symGradedNode τ γ N j ∈ Icc 0 ((K : ℝ) * τ) := by
  have ht_mono := strictMono_symGradedNode hτ hγ hN
  have hkm := Finset.mem_Icc.mp hj
  have ht0 : symGradedNode τ γ N (2 * N) = 0 := symGradedNode_two_mul τ hN hγ.ne'
  have htK : symGradedNode τ γ N (2 * (K + 1) * N) = (K : ℝ) * τ := by
    simpa using symGradedNode_two_mul_mul τ hN hγ.ne' (K + 1)
  exact ⟨show 0 ≤ symGradedNode τ γ N j by rw [← ht0]; exact (ht_mono (by omega)).le,
    htK ▸ ht_mono.monotone hkm.2⟩

private lemma pde_hMix_2D {m₁ m₂ N K : ℕ} {h₁ h₂ τ γ C_mix : ℝ} [Fact (0 < h₁ * h₂)]
    (hτ : 0 < τ) (hγ : 0 < γ) (hN : 1 ≤ N) (t : ℕ → ℝ) (ht_eq : t = symGradedNode τ γ N)
    (uGrid : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))
    (hMix : ∀ s ∈ Icc (0 : ℝ) ((K : ℝ) * τ),
      ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (uGrid s))‖ ≤ C_mix) :
    ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖compactGrad2DCLM m₁ m₂ h₁ h₂
        (compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (uGrid (t j))))‖ ≤
        (9 / 4 : ℝ) * Real.sqrt (3 / 2) * C_mix := fun j hj ↦ by
  subst ht_eq
  calc ‖compactGrad2DCLM m₁ m₂ h₁ h₂
          (compactOpInvCLM m₁ m₂ h₁ h₂
            (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (uGrid (symGradedNode τ γ N j))))‖
      ≤ (9 / 4 : ℝ) * ‖compactGrad2DCLM m₁ m₂ h₁ h₂
          (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (uGrid (symGradedNode τ γ N j)))‖ :=
        norm_compactGrad2DCLM_compactOpInvCLM_le m₁ m₂ h₁ h₂ _
    _ ≤ (9 / 4 : ℝ) * (Real.sqrt (3 / 2) * ‖discreteGrad2DCLM m₁ m₂ h₁ h₂
          (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (uGrid (symGradedNode τ γ N j)))‖) :=
        mul_le_mul_of_nonneg_left (norm_compactGrad2DCLM_le m₁ m₂ h₁ h₂ _) (by norm_num)
    _ ≤ (9 / 4 : ℝ) * (Real.sqrt (3 / 2) * C_mix) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hMix _ (symGradedNode_mem_Icc_zero hτ hγ hN hj))
            (Real.sqrt_nonneg _)) (by norm_num)
    _ = (9 / 4 : ℝ) * Real.sqrt (3 / 2) * C_mix := by ring

/-- **Mesh-independent unconditional convergence of the 2D compact SYM L1-ADI scheme**
(`Remark`, L871–873): given a smooth-in-space (`C^6` with Dirichlet boundary conditions on `u`,
`u_xx`, `u_yy`) and piecewise-regular-in-time PDE solution `(u, v)`, produces a constant `C > 0`
independent of `m₁, m₂, h₁, h₂, N` bounding `‖v_h^n - V_h^n‖ + ‖∇_h (u_h^n - U_h^n)‖` and
`‖v_h^n - V_h^n‖ + ‖compactGrad2DCLM (u_h^n - U_h^n)‖` by
`C * (N ^ (-min (γ * β) (3 * α / 2)) + h₁ ^ 4 + h₂ ^ 4)`. -/
theorem compactSymL1ADI_2D_convergence_of_pde {L₁ L₂ τ γ α β C_u C_v C_mix M₆ : ℝ} {K : ℕ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : β = α / 2) (hK : 1 ≤ K) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v) (hCmix : 0 ≤ C_mix)
    (hM₆ : 0 ≤ M₆) (u v a₀ f : ℝ → ℝ → ℝ → ℝ)
    (hv0 : ∀ x y, v x y 0 = 0)
    (hu_hist : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Icc (-τ) 0, u x y s = a₀ x y s)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      v x y s = caputoDeriv β 0 (fun r ↦ u x y r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      caputoDeriv β 0 (fun r ↦ v x y r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' y s) (Icc 0 L₁) x +
          -iteratedDerivWithin 2 (fun y' ↦ u x y' s) (Icc 0 L₂) y) +
        u x y (s - τ) = f x y s)
    (hu_x_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), ∀ y ∈ Ioo 0 L₂,
      u 0 y s = 0 ∧ u L₁ y s = 0 ∧
        iteratedDerivWithin 2 (fun x ↦ u x y s) (Icc 0 L₁) 0 = 0 ∧
        iteratedDerivWithin 2 (fun x ↦ u x y s) (Icc 0 L₁) L₁ = 0)
    (hu_x_cd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), ∀ y ∈ Ioo 0 L₂,
      ContDiffOn ℝ 6 (fun x ↦ u x y s) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 6 (fun x ↦ u x y s) (Icc 0 L₁) x| ≤ M₆)
    (hu_y_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), ∀ x ∈ Ioo 0 L₁,
      u x 0 s = 0 ∧ u x L₂ s = 0 ∧
        iteratedDerivWithin 2 (fun y ↦ u x y s) (Icc 0 L₂) 0 = 0 ∧
        iteratedDerivWithin 2 (fun y ↦ u x y s) (Icc 0 L₂) L₂ = 0)
    (hu_y_cd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), ∀ x ∈ Ioo 0 L₁,
      ContDiffOn ℝ 6 (fun y ↦ u x y s) (Icc 0 L₂) ∧
        ∀ y ∈ Icc 0 L₂, |iteratedDerivWithin 6 (fun y ↦ u x y s) (Icc 0 L₂) y| ≤ M₆)
    (hv_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂,
      BlockReg C_v ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ v x y s))
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x y s))
    (hu_grad1 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      (∀ y ∈ Ioo 0 L₂, ContinuousOn (fun x ↦ deriv (fun r ↦ u x y r) s) (Icc 0 L₁) ∧
        DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x y r) s) (Ioo 0 L₁) ∧
        ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z y r) s) x| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1))) ∧
      (∀ x ∈ Ioo 0 L₁, ContinuousOn (fun y ↦ deriv (fun r ↦ u x y r) s) (Icc 0 L₂) ∧
        DifferentiableOn ℝ (fun y ↦ deriv (fun r ↦ u x y r) s) (Ioo 0 L₂) ∧
        ∀ y ∈ Ioo 0 L₂, |deriv (fun z ↦ deriv (fun r ↦ u x z r) s) y| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1))))
    (hu_grad2 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      (∀ y ∈ Ioo 0 L₂, ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Icc 0 L₁) ∧
        DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Ioo 0 L₁) ∧
        ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z y r) s) x| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))) ∧
      (∀ x ∈ Ioo 0 L₁, ContinuousOn (fun y ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Icc 0 L₂) ∧
        DifferentiableOn ℝ (fun y ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Ioo 0 L₂) ∧
        ∀ y ∈ Ioo 0 L₂, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u x z r) s) y| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))))
    (hMix : ∀ {m₁ m₂ : ℕ} {h₁ h₂ : ℝ} [Fact (0 < h₁ * h₂)],
      h₁ = L₁ / ((m₁ : ℝ) + 1) → h₂ = L₂ / ((m₂ : ℝ) + 1) →
      ∀ s ∈ Icc (0 : ℝ) ((K : ℝ) * τ),
        ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂
          (⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) s⟩ :
            DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)))‖ ≤ C_mix) :
    ∃ C > 0, ∀ {m₁ m₂ N : ℕ} {h₁ h₂ : ℝ} [Fact (0 < h₁ * h₂)],
      h₁ = L₁ / ((m₁ : ℝ) + 1) → h₂ = L₂ / ((m₂ : ℝ) + 1) → 1 ≤ N →
      ∀ {U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)},
      let t := symGradedNode τ γ N
      let a₀_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
        fun n ↦ ⟨fun p ↦ a₀ (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) (t n)⟩
      let f_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
        fun n ↦ ⟨fun p ↦ f (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) (t n)⟩
      IsCompactSymL1ADIScheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀_h f_h U V →
      ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
        let u_h := (⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) (t n)⟩ :
          DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))
        let v_h := (⟨fun p ↦ v (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) (t n)⟩ :
          DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))
        ‖v_h - V n‖ + ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (u_h - U n)‖ ≤
          C * ((N : ℝ) ^ (-min (γ * β) ((3 / 2 : ℝ) * α)) + h₁ ^ 4 + h₂ ^ 4) ∧
        ‖v_h - V n‖ + ‖compactGrad2DCLM m₁ m₂ h₁ h₂ (u_h - U n)‖ ≤
          C * ((N : ℝ) ^ (-min (γ * β) ((3 / 2 : ℝ) * α)) + h₁ ^ 4 + h₂ ^ 4) := by
  have hγ0 : 0 < γ := by linarith
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβ1 : β < 1 := by rw [hβ]; linarith
  have hCv_l2_nn : 0 ≤ Real.sqrt (L₁ * L₂) * C_v := by positivity
  have hCu_cg_nn : 0 ≤ Real.sqrt (3 / 2) * Real.sqrt (2 * L₁ * L₂) * C_u := by positivity
  have hCs_nn : 0 ≤ (7 / 480 : ℝ) * Real.sqrt (L₁ * L₂) * M₆ := by positivity
  have hCmix'_nn : 0 ≤ (9 / 4 : ℝ) * Real.sqrt (3 / 2) * C_mix := by positivity
  obtain ⟨C_v_sum, hCv_sum_pos, hv_sum⟩ := sum_l1CompKernelP_mul_l1CaputoError_le_of_pos_hilbert
    (σ_blk := fun l ↦ (l : ℝ) * β) hτ hγ hβ0 hβ1 hCv_l2_nn hK hβ0
    (fun l hl ↦ le_mul_of_one_le_left hβ0.le (by exact_mod_cast (Finset.mem_Icc.mp hl).1))
  obtain ⟨C_u_sum, hCu_sum_pos, hu_sum⟩ := sum_l1CompKernelP_mul_l1CaputoError_le_of_pos_hilbert
    (σ_blk := fun l ↦ (l : ℝ) * α) hτ hγ hβ0 hβ1 hCu_cg_nn hK hα0
    (fun l hl ↦ le_mul_of_one_le_left hα0.le (by exact_mod_cast (Finset.mem_Icc.mp hl).1))
  refine ⟨compactSymL1ConvConst2D τ γ α K L₁ L₂ C_u_sum C_v_sum
      ((7 / 480 : ℝ) * Real.sqrt (L₁ * L₂) * M₆) ((9 / 4 : ℝ) * Real.sqrt (3 / 2) * C_mix),
    compactSymL1ConvConst2D_pos hL₁ hL₂ hτ hγ0 hβ0 hβ1 hβ hK hCu_sum_pos hCv_sum_pos
      hCmix'_nn,
    fun {m₁ m₂ N h₁ h₂ _} hh₁ hh₂ hN {U V} hsch n hn ↦ ?_⟩
  obtain ⟨hh₁_pos, _, hx_mem⟩ := gridStep_pos_mem_Ioo hL₁ hh₁
  obtain ⟨hh₂_pos, _, hy_mem⟩ := gridStep_pos_mem_Ioo hL₂ hh₂
  let x₁ : Fin m₁ → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
  let x₂ : Fin m₂ → ℝ := fun j ↦ ((j : ℝ) + 1) * h₂
  let t : ℕ → ℝ := symGradedNode τ γ N
  let uGrid : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun s ↦ ⟨fun p ↦ u (x₁ p.1) (x₂ p.2) s⟩
  let vGrid : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun s ↦ ⟨fun p ↦ v (x₁ p.1) (x₂ p.2) s⟩
  let R_v : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun k ↦ l1CaputoError τ γ β N k vGrid
  let R_u : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun k ↦ l1CaputoError τ γ β N k uGrid
  let R_s : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun k ↦
    compactLaplacianCLM m₁ m₂ h₁ h₂ (uGrid (t k)) -
      ⟨fun p ↦ -iteratedDerivWithin 2 (fun x' ↦ u x' (x₂ p.2) (t k)) (Icc 0 L₁) (x₁ p.1) +
        -iteratedDerivWithin 2 (fun y' ↦ u (x₁ p.1) y' (t k)) (Icc 0 L₂) (x₂ p.2)⟩
  let u_h_seq : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun k ↦ uGrid (t k)
  let eU : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun k ↦ uGrid (t k) - U k
  let eV : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun k ↦ vGrid (t k) - V k
  obtain ⟨hv_grid0, hu_grid_hist, hv_grid_eq, hpde_grid⟩ :=
    pde_grid_equations_2D hL₁ hL₂ hτ hγ0 hα0 hβ0 hβ1 hh₁ hh₂ hN hCu hCv
      u v a₀ f hv0 hu_hist hv_eq hpde hv_reg hu_reg
  have herr : IsCompactSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N (fun k ↦ -R_v k + R_s k)
      (fun k ↦ R_u k - (adiMu t β k ^ 3) •
        compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h_seq k))) eU eV :=
    compactSymL1ADI_2D_error_system_of_scheme hγ0.ne' hN hv_grid0 hu_grid_hist
      hv_grid_eq hpde_grid hsch
  have hRu : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j *
        ‖compactGrad2DCLM m₁ m₂ h₁ h₂ (R_u j)‖ ≤ C_u_sum * (N : ℝ) ^ (-min (γ * α) (2 - β)) :=
    pde_hRu_2D (compactGrad2DCLM m₁ m₂ h₁ h₂) (Real.sqrt_nonneg _)
      (norm_compactGrad2DCLM_le m₁ m₂ h₁ h₂) hL₁ hL₂ hτ hγ hα0 hβ1 hh₁ hh₂ hN hCu u
      (fun s hs ↦ ⟨fun y hy ↦ ⟨(hu_x_bd s hs y hy).1, (hu_x_bd s hs y hy).2.1⟩,
        fun x hx ↦ ⟨(hu_y_bd s hs x hx).1, (hu_y_bd s hs x hx).2.1⟩⟩)
      hu_reg hu_grad1 hu_grad2 fun k hk hw ↦
        hu_sum hN (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hw
  have hRv : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j *
        ‖R_v j‖ ≤ C_v_sum * (N : ℝ) ^ (-min (γ * β) (2 - β)) := fun k hk ↦
    hv_sum hN (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 fun l hl ↦
      blockReg_discreteL2_of_pointwise (m₁ := m₁) (m₂ := m₂) hL₁ hL₂ hh₁ hh₂ hCv v (hv_reg l hl)
  have hRs : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖R_s j‖ ≤ ((7 / 480 : ℝ) * Real.sqrt (L₁ * L₂) * M₆) * (h₁ ^ 4 + h₂ ^ 4) := fun j hj ↦
    compactLaplacian2D_consistency_le hL₁ hL₂ hh₁ hh₂ hM₆ (fun x y ↦ u x y (t j))
      (fun q ↦ hu_x_bd (t j) (symGradedNode_mem_Icc_zero hτ hγ0 hN hj) (x₂ q) (hy_mem q))
      (fun q ↦ hu_x_cd (t j) (symGradedNode_mem_Icc_zero hτ hγ0 hN hj) (x₂ q) (hy_mem q))
      (fun p ↦ hu_y_bd (t j) (symGradedNode_mem_Icc_zero hτ hγ0 hN hj) (x₁ p) (hx_mem p))
      (fun p ↦ hu_y_cd (t j) (symGradedNode_mem_Icc_zero hτ hγ0 hN hj) (x₁ p) (hx_mem p))
  have hMix' : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖compactGrad2DCLM m₁ m₂ h₁ h₂
        (compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h_seq j)))‖ ≤
        (9 / 4 : ℝ) * Real.sqrt (3 / 2) * C_mix :=
    pde_hMix_2D hτ hγ0 hN t rfl uGrid (hMix hh₁ hh₂)
  have hconv := compactSymL1ADI_2D_unconditional_convergence (R_u := R_u) (R_v := R_v)
    (R_s := R_s) (u_h := u_h_seq) (eU := eU) (eV := eV) hL₁ hL₂ hh₁_pos hh₂_pos
    (le_of_eq (by rw [hh₁]; field_simp)) (le_of_eq (by rw [hh₂]; field_simp))
    hτ hγ hα0 hα1 hβ hN hCs_nn herr hRu hRv hRs hMix' n hn
  exact ⟨(add_le_add le_rfl
    (norm_discreteGrad2DCLM_le_compactGrad2DCLM m₁ m₂ h₁ h₂ (eU n))).trans hconv, hconv⟩

end PDEConvergence2D

/-! ### 3. Second-Order 2D Spatial Consistency and Standard 2D ADI Convergence -/

section StandardADI2DPDE

private lemma centeredSecondDiff_within_error_le_2D {f : ℝ → ℝ} {x h M₄ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 4 f (Icc (x - h) (x + h)))
    (hM : ∀ t ∈ Icc (x - h) (x + h), |iteratedDerivWithin 4 f (Icc (x - h) (x + h)) t| ≤ M₄) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 -
        iteratedDerivWithin 2 f (Icc (x - h) (x + h)) x| ≤ (M₄ / 12) * h ^ 2 := by
  let s := Icc (x - h) (x + h)
  have hs_ud : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hfx : ContDiffAt ℝ 4 f x := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have htay : ∀ y : ℝ, x ≠ y → taylorWithinEval f 3 (uIcc x y) x y =
      f x + iteratedDeriv 1 f x * (y - x) + (1 / 2 : ℝ) * iteratedDeriv 2 f x * (y - x) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 f x * (y - x) ^ 3 := fun y hxy ↦ by
    have hid : ∀ k ≤ 3, iteratedDerivWithin k f (uIcc x y) x = iteratedDeriv k f x := fun k hk ↦ by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hxy)
          (hfx.of_le (by exact_mod_cast Nat.le_succ_of_le hk)) left_mem_uIcc]
    rw [taylor_within_apply]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      smul_eq_mul, pow_zero, pow_one, mul_one, hid 0 (by omega), hid 1 (by omega),
      hid 2 (by omega), hid 3 (by omega), iteratedDeriv_zero]
    norm_num [Nat.factorial]; ring
  have hsub_p : uIcc x (x + h) ⊆ s := by
    rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : uIcc x (x - h) ⊆ s := by
    rw [uIcc_of_ge (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)
  obtain ⟨ξ₁, hξ₁m, hξ₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) (by linarith : x ≠ x + h) (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂m, hξ₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) (by linarith : x ≠ x - h) (hf.mono hsub_m)
  rw [htay (x + h) (by linarith)] at hξ₁; rw [htay (x - h) (by linarith)] at hξ₂
  have hξ₁_oo : ξ₁ ∈ Ioo (x - h) (x + h) := by
    rw [uIoo_of_le (by linarith)] at hξ₁m; exact ⟨by linarith [hξ₁m.1], hξ₁m.2⟩
  have hξ₂_oo : ξ₂ ∈ Ioo (x - h) (x + h) := by
    rw [uIoo_of_ge (by linarith)] at hξ₂m; exact ⟨hξ₂m.1, by linarith [hξ₂m.2]⟩
  have hid4 : ∀ t ∈ Ioo (x - h) (x + h), iteratedDeriv 4 f t = iteratedDerivWithin 4 f s t :=
    fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv hs_ud
      (hf.contDiffAt (Icc_mem_nhds ht.1 ht.2)) ⟨ht.1.le, ht.2.le⟩).symm
  have hid2_x : iteratedDerivWithin 2 f s x = iteratedDeriv 2 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hs_ud (hfx.of_le (by norm_num))
      ⟨by linarith, by linarith⟩
  rw [hid2_x]; rw [hid4 ξ₁ hξ₁_oo] at hξ₁; rw [hid4 ξ₂ hξ₂_oo] at hξ₂
  rw [show ((3 + 1 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial]] at hξ₁ hξ₂
  rw [add_sub_cancel_left] at hξ₁; rw [show (x - h) - x = -h by ring] at hξ₂
  have hsum : f (x + h) - 2 * f x + f (x - h) - iteratedDeriv 2 f x * h ^ 2 =
      (iteratedDerivWithin 4 f s ξ₁ + iteratedDerivWithin 4 f s ξ₂) * h ^ 4 / 24 := by
    have : h ^ (3 + 1) = h ^ 4 := by ring
    have : (-h) ^ 2 = h ^ 2 := by ring
    have : (-h) ^ 3 = -(h ^ 3) := by ring
    have : (-h) ^ (3 + 1) = h ^ 4 := by ring
    linarith
  have hdiff : (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDeriv 2 f x =
      (iteratedDerivWithin 4 f s ξ₁ + iteratedDerivWithin 4 f s ξ₂) * h ^ 2 / 24 := by
    field_simp [hh.ne']; linarith
  rw [hdiff, abs_div, abs_mul, abs_pow, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have b1 := hM ξ₁ (Ioo_subset_Icc_self hξ₁_oo)
  have b2 := hM ξ₂ (Ioo_subset_Icc_self hξ₂_oo)
  calc |iteratedDerivWithin 4 f s ξ₁ + iteratedDerivWithin 4 f s ξ₂| * h ^ 2 / 24
      ≤ (|iteratedDerivWithin 4 f s ξ₁| + |iteratedDerivWithin 4 f s ξ₂|) * h ^ 2 / 24 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (M₄ + M₄) * h ^ 2 / 24 := by gcongr
    _ = (M₄ / 12) * h ^ 2 := by ring

private lemma poissonTridiag_mulVec_apply_2D (m : ℕ) (u : Fin m → ℝ) (i : Fin m) :
    (Matrix.poissonTridiag m *ᵥ u) i = 2 * u i -
      (if 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0) -
      (if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ else 0) := by
  have hs : ∀ (k : Fin m) (P : Fin m → Prop) [DecidablePred P], P k → (∀ j, P j → j = k) →
      (∑ j : Fin m, if P j then u j else 0) = u k := fun k P _ hk hu ↦
    (Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hu j h) hj)
      (fun hm ↦ (hm (Finset.mem_univ k)).elim)).trans (ite_eq_left_iff.mpr fun h ↦ absurd hk h)
  have hpt : ∀ j : Fin m, Matrix.poissonTridiag m i j * u j = (if i = j then 2 * u j else 0) -
      (if j.1 + 1 = i.1 then u j else 0) - (if i.1 + 1 = j.1 then u j else 0) := fun j ↦ by
    rw [Matrix.poissonTridiag_apply]
    by_cases h1 : i.1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1 <;> by_cases h3 : i.1 + 1 = j.1
    all_goals (try exact False.elim (by omega))
    all_goals simp [Fin.ext_iff, h1, h2, h3]
  rw [Matrix.mulVec, dotProduct]; simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]; congr 1
  · congr 1; split_ifs with hi
    · exact hs ⟨i.1 - 1, by omega⟩ _ (by dsimp; omega) (fun _ hj ↦ Fin.ext (by dsimp; omega))
    · exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  · split_ifs with hi
    · exact hs ⟨i.1 + 1, hi⟩ _ rfl (fun _ hj ↦ Fin.ext (by dsimp; omega))
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.isLt) hi

private lemma box_secondDiff_1d_error (m : ℕ) {L h M₄ : ℝ} (hL : 0 < L)
    (hh : h = L / ((m : ℝ) + 1)) {f : ℝ → ℝ} (hf0 : f 0 = 0) (hfL : f L = 0)
    (hf : ContDiffOn ℝ 4 f (Icc 0 L))
    (hM : ∀ t ∈ Icc 0 L, |iteratedDerivWithin 4 f (Icc 0 L) t| ≤ M₄) (i : Fin m) :
    let x : Fin m → ℝ := fun j ↦ ((j : ℝ) + 1) * h
    |(Matrix.dirichletLaplacian1D m h *ᵥ (fun j ↦ f (x j))) i -
        (-iteratedDerivWithin 2 f (Icc 0 L) (x i))| ≤ (M₄ / 12) * h ^ 2 := by
  intro x
  have hh_pos : 0 < h := by rw [hh]; positivity
  have hx_lo : 0 ≤ x i - h := by dsimp [x]; nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
  have hx_hi : x i + h ≤ L := by
    have : (i : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : i.1 + 2 ≤ m + 1)
    calc x i + h = ((i : ℝ) + 2) * h := by dsimp [x]; ring
      _ ≤ ((m : ℝ) + 1) * h := mul_le_mul_of_nonneg_right this hh_pos.le
      _ = L := by rw [hh]; field_simp
  have hsub : Icc (x i - h) (x i + h) ⊆ Icc 0 L := Icc_subset_Icc hx_lo hx_hi
  have hs_ud := uniqueDiffOn_Icc hL
  have hsub_ud := uniqueDiffOn_Icc (by linarith : x i - h < x i + h)
  have hwithin_sub : ∀ k ≤ 4, ∀ t ∈ Icc (x i - h) (x i + h),
      iteratedDerivWithin k f (Icc (x i - h) (x i + h)) t =
        iteratedDerivWithin k f (Icc 0 L) t := fun k hk t ht ↦ by
    by_cases ht_int : t ∈ Ioo 0 L
    · have hft := (hf.contDiffAt (Icc_mem_nhds ht_int.1 ht_int.2)).of_le
        (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ 4)
      rw [iteratedDerivWithin_eq_iteratedDeriv hsub_ud hft ht,
        iteratedDerivWithin_eq_iteratedDeriv hs_ud hft (hsub ht)]
    · have ht0L := hsub ht; simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rcases eq_or_lt_of_le ht0L.1 with rfl | hgt
      · have hinter : Icc (x i - h) (x i + h) ∩ Iio (x i + h) = Icc 0 L ∩ Iio (x i + h) := by
          ext z
          exact ⟨fun ⟨hza, hz⟩ ↦ ⟨⟨hx_lo.trans hza.1, hz.le.trans hx_hi⟩, hz⟩,
            fun ⟨hzm, hz⟩ ↦ ⟨⟨ht.1.trans hzm.1, hz.le⟩, hz⟩⟩
        rw [← iteratedFDerivWithin_inter_open isOpen_Iio (by change (0 : ℝ) < x i + h; linarith),
          hinter, iteratedFDerivWithin_inter_open isOpen_Iio
            (by change (0 : ℝ) < x i + h; linarith)]
      · have htL : t = L := le_antisymm ht0L.2 (not_lt.mp fun hlt ↦ ht_int ⟨hgt, hlt⟩)
        have hinter : Icc (x i - h) (x i + h) ∩ Ioi (x i - h) = Icc 0 L ∩ Ioi (x i - h) := by
          ext z
          exact ⟨fun ⟨hza, hz⟩ ↦ ⟨⟨hx_lo.trans hz.le, hza.2.trans hx_hi⟩, hz⟩,
            fun ⟨hzm, hz⟩ ↦ ⟨⟨hz.le, by linarith [ht.2, hzm.2, htL]⟩, hz⟩⟩
        rw [← iteratedFDerivWithin_inter_open isOpen_Ioi (by change x i - h < t; linarith),
          hinter, iteratedFDerivWithin_inter_open isOpen_Ioi (by change x i - h < t; linarith)]
  have huL : (if 0 < i.1 then f (x ⟨i.1 - 1, by omega⟩) else 0) = f (x i - h) := by
    split_ifs with hi
    · dsimp [x]; rw [Nat.cast_sub hi, Nat.cast_one]; ring_nf
    · have hi0 : i.1 = 0 := by omega
      rw [show x i - h = 0 by dsimp [x]; rw [hi0]; simp, hf0]
  have huR : (if hlt : i.1 + 1 < m then f (x ⟨i.1 + 1, hlt⟩) else 0) = f (x i + h) := by
    split_ifs with hlt
    · dsimp [x]; push_cast; ring_nf
    · have him : i.1 + 1 = m := by omega
      rw [show x i + h = L by
        dsimp [x]; rw [show (i : ℝ) + 1 = m by exact_mod_cast him, hh]; field_simp, hfL]
  have heq : (Matrix.dirichletLaplacian1D m h *ᵥ (fun j ↦ f (x j))) i -
      (-iteratedDerivWithin 2 f (Icc 0 L) (x i)) =
      -((f (x i + h) - 2 * f (x i) + f (x i - h)) / h ^ 2 -
        iteratedDerivWithin 2 f (Icc (x i - h) (x i + h)) (x i)) := by
    rw [Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      poissonTridiag_mulVec_apply_2D, huL, huR,
      hwithin_sub 2 (by omega) (x i) ⟨by linarith, by linarith⟩]; ring
  rw [heq, abs_neg]
  exact centeredSecondDiff_within_error_le_2D hh_pos (hf.mono hsub)
    fun t ht ↦ (hwithin_sub 4 le_rfl t ht) ▸ hM t (hsub ht)

/-- **2D second-order finite-difference spatial consistency (`O(h₁² + h₂²)`)** on
`[0, L₁] × [0, L₂]` under homogeneous Dirichlet boundary conditions and `C⁴` spatial regularity
in each coordinate. -/
theorem dirichletLaplacian2D_consistency_le {m₁ m₂ : ℕ} {L₁ L₂ h₁ h₂ M₄ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh₁ : h₁ = L₁ / ((m₁ : ℝ) + 1)) (hh₂ : h₂ = L₂ / ((m₂ : ℝ) + 1))
    [Fact (0 < h₁ * h₂)] (hM₄ : 0 ≤ M₄)
    (u : ℝ → ℝ → ℝ)
    (hu_x_bd : ∀ j : Fin m₂, let y := ((j : ℝ) + 1) * h₂
      u 0 y = 0 ∧ u L₁ y = 0)
    (hu_x_cd : ∀ j : Fin m₂, let y := ((j : ℝ) + 1) * h₂
      ContDiffOn ℝ 4 (fun x ↦ u x y) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x y) (Icc 0 L₁) x| ≤ M₄)
    (hu_y_bd : ∀ i : Fin m₁, let x := ((i : ℝ) + 1) * h₁
      u x 0 = 0 ∧ u x L₂ = 0)
    (hu_y_cd : ∀ i : Fin m₁, let x := ((i : ℝ) + 1) * h₁
      ContDiffOn ℝ 4 (fun y ↦ u x y) (Icc 0 L₂) ∧
        ∀ y ∈ Icc 0 L₂, |iteratedDerivWithin 4 (fun y ↦ u x y) (Icc 0 L₂) y| ≤ M₄) :
    let x₁ : Fin m₁ → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    let x₂ : Fin m₂ → ℝ := fun j ↦ ((j : ℝ) + 1) * h₂
    let uGrid : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := ⟨fun p ↦ u (x₁ p.1) (x₂ p.2)⟩
    let negUxxGrid : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
      ⟨fun p ↦ -iteratedDerivWithin 2 (fun x ↦ u x (x₂ p.2)) (Icc 0 L₁) (x₁ p.1)⟩
    let negUyyGrid : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
      ⟨fun p ↦ -iteratedDerivWithin 2 (fun y ↦ u (x₁ p.1) y) (Icc 0 L₂) (x₂ p.2)⟩
    ‖dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ uGrid - (negUxxGrid + negUyyGrid)‖ ≤
      ((M₄ / 12) * Real.sqrt (L₁ * L₂)) * (h₁ ^ 2 + h₂ ^ 2) := by
  intro x₁ x₂ uGrid negUxxGrid negUyyGrid
  have hresX : ‖negSecondDiffXCLM m₁ m₂ h₁ h₂ uGrid - negUxxGrid‖ ≤
      Real.sqrt (L₁ * L₂) * ((M₄ / 12) * h₁ ^ 2) :=
    norm_discreteL2_le_of_pointwise hL₁ hL₂ hh₁ hh₂ (by positivity) _ fun p ↦ by
      obtain ⟨hb1, hb2⟩ := hu_x_bd p.2; obtain ⟨hc1, hc2⟩ := hu_x_cd p.2
      have hkron : ((Matrix.dirichletLaplacian1D m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ
          ⇑uGrid) p = (Matrix.dirichletLaplacian1D m₁ h₁ *ᵥ fun i' ↦ uGrid (i', p.2)) p.1 := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
      rw [DiscreteL2Space.sub_apply, negSecondDiffXCLM_apply, negSecondDiffXMatrix_def, hkron]
      simpa only [DiscreteL2Space.coe_mk, uGrid, negUxxGrid, x₁, x₂] using
        box_secondDiff_1d_error m₁ hL₁ hh₁ hb1 hb2 hc1 hc2 p.1
  have hresY : ‖negSecondDiffYCLM m₁ m₂ h₁ h₂ uGrid - negUyyGrid‖ ≤
      Real.sqrt (L₁ * L₂) * ((M₄ / 12) * h₂ ^ 2) :=
    norm_discreteL2_le_of_pointwise hL₁ hL₂ hh₁ hh₂ (by positivity) _ fun p ↦ by
      obtain ⟨hb1, hb2⟩ := hu_y_bd p.1; obtain ⟨hc1, hc2⟩ := hu_y_cd p.1
      have hkron : (((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ Matrix.dirichletLaplacian1D m₂ h₂) *ᵥ
          ⇑uGrid) p = (Matrix.dirichletLaplacian1D m₂ h₂ *ᵥ fun j' ↦ uGrid (p.1, j')) p.2 := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
      rw [DiscreteL2Space.sub_apply, negSecondDiffYCLM_apply, negSecondDiffYMatrix_def, hkron]
      simpa only [DiscreteL2Space.coe_mk, uGrid, negUyyGrid, x₁, x₂] using
        box_secondDiff_1d_error m₂ hL₂ hh₂ hb1 hb2 hc1 hc2 p.2
  rw [show dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ uGrid - (negUxxGrid + negUyyGrid) =
      (negSecondDiffXCLM m₁ m₂ h₁ h₂ uGrid - negUxxGrid) +
        (negSecondDiffYCLM m₁ m₂ h₁ h₂ uGrid - negUyyGrid) by
      rw [← negSecondDiffXCLM_add_negSecondDiffYCLM]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hresX hresY).trans_eq (by ring))

/-- **Mesh-independent unconditional convergence of the standard 2D weighted SYM L1-ADI scheme**
(`Theorem thm-conv-ADI`, L824–825): given a `C⁴`-in-space (with homogeneous Dirichlet boundary
conditions on `u`) and piecewise-regular-in-time PDE solution `(u, v)`, produces a constant
`C > 0` independent of `m₁, m₂, h₁, h₂, N` bounding `‖v_h^n - V_h^n‖ + ‖∇_h (u_h^n - U_h^n)‖`
by `C * (N ^ (-min (γ * β) (3 * α / 2)) + h₁ ^ 2 + h₂ ^ 2)`. -/
theorem symL1ADI_2D_convergence_of_pde {L₁ L₂ τ γ α β C_u C_v C_mix M₄ : ℝ} {K : ℕ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : β = α / 2) (hK : 1 ≤ K) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v) (hCmix : 0 ≤ C_mix)
    (hM₄ : 0 ≤ M₄) (u v a₀ f : ℝ → ℝ → ℝ → ℝ)
    (hv0 : ∀ x y, v x y 0 = 0)
    (hu_hist : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Icc (-τ) 0, u x y s = a₀ x y s)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      v x y s = caputoDeriv β 0 (fun r ↦ u x y r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      caputoDeriv β 0 (fun r ↦ v x y r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' y s) (Icc 0 L₁) x +
          -iteratedDerivWithin 2 (fun y' ↦ u x y' s) (Icc 0 L₂) y) +
        u x y (s - τ) = f x y s)
    (hu_x_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), ∀ y ∈ Ioo 0 L₂, u 0 y s = 0 ∧ u L₁ y s = 0)
    (hu_x_cd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), ∀ y ∈ Ioo 0 L₂,
      ContDiffOn ℝ 4 (fun x ↦ u x y s) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x y s) (Icc 0 L₁) x| ≤ M₄)
    (hu_y_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), ∀ x ∈ Ioo 0 L₁, u x 0 s = 0 ∧ u x L₂ s = 0)
    (hu_y_cd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), ∀ x ∈ Ioo 0 L₁,
      ContDiffOn ℝ 4 (fun y ↦ u x y s) (Icc 0 L₂) ∧
        ∀ y ∈ Icc 0 L₂, |iteratedDerivWithin 4 (fun y ↦ u x y s) (Icc 0 L₂) y| ≤ M₄)
    (hv_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂,
      BlockReg C_v ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ v x y s))
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x y s))
    (hu_grad1 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      (∀ y ∈ Ioo 0 L₂, ContinuousOn (fun x ↦ deriv (fun r ↦ u x y r) s) (Icc 0 L₁) ∧
        DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x y r) s) (Ioo 0 L₁) ∧
        ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z y r) s) x| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1))) ∧
      (∀ x ∈ Ioo 0 L₁, ContinuousOn (fun y ↦ deriv (fun r ↦ u x y r) s) (Icc 0 L₂) ∧
        DifferentiableOn ℝ (fun y ↦ deriv (fun r ↦ u x y r) s) (Ioo 0 L₂) ∧
        ∀ y ∈ Ioo 0 L₂, |deriv (fun z ↦ deriv (fun r ↦ u x z r) s) y| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1))))
    (hu_grad2 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      (∀ y ∈ Ioo 0 L₂, ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Icc 0 L₁) ∧
        DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Ioo 0 L₁) ∧
        ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z y r) s) x| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))) ∧
      (∀ x ∈ Ioo 0 L₁, ContinuousOn (fun y ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Icc 0 L₂) ∧
        DifferentiableOn ℝ (fun y ↦ iteratedDeriv 2 (fun r ↦ u x y r) s) (Ioo 0 L₂) ∧
        ∀ y ∈ Ioo 0 L₂, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u x z r) s) y| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))))
    (hMix : ∀ {m₁ m₂ : ℕ} {h₁ h₂ : ℝ} [Fact (0 < h₁ * h₂)],
      h₁ = L₁ / ((m₁ : ℝ) + 1) → h₂ = L₂ / ((m₂ : ℝ) + 1) →
      ∀ s ∈ Icc (0 : ℝ) ((K : ℝ) * τ),
        ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂
          (⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) s⟩ :
            DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)))‖ ≤ C_mix) :
    ∃ C > 0, ∀ {m₁ m₂ N : ℕ} {h₁ h₂ : ℝ} [Fact (0 < h₁ * h₂)],
      h₁ = L₁ / ((m₁ : ℝ) + 1) → h₂ = L₂ / ((m₂ : ℝ) + 1) → 1 ≤ N →
      ∀ {U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)},
      let t := symGradedNode τ γ N
      let a₀_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
        fun n ↦ ⟨fun p ↦ a₀ (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) (t n)⟩
      let f_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
        fun n ↦ ⟨fun p ↦ f (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) (t n)⟩
      IsSymL1ADIScheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀_h f_h U V →
      ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
        let u_h := (⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) (t n)⟩ :
          DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))
        let v_h := (⟨fun p ↦ v (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂) (t n)⟩ :
          DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))
        ‖v_h - V n‖ + ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (u_h - U n)‖ ≤
          C * ((N : ℝ) ^ (-min (γ * β) ((3 / 2 : ℝ) * α)) + h₁ ^ 2 + h₂ ^ 2) := by
  have hγ0 : 0 < γ := by linarith
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβ1 : β < 1 := by rw [hβ]; linarith
  have hCv_l2_nn : 0 ≤ Real.sqrt (L₁ * L₂) * C_v := by positivity
  have hCu_dg_nn : 0 ≤ (1 : ℝ) * Real.sqrt (2 * L₁ * L₂) * C_u := by positivity
  have hCs_nn : 0 ≤ (M₄ / 12) * Real.sqrt (L₁ * L₂) := by positivity
  obtain ⟨C_v_sum, hCv_sum_pos, hv_sum⟩ := sum_l1CompKernelP_mul_l1CaputoError_le_of_pos_hilbert
    (σ_blk := fun l ↦ (l : ℝ) * β) hτ hγ hβ0 hβ1 hCv_l2_nn hK hβ0
    (fun l hl ↦ le_mul_of_one_le_left hβ0.le (by exact_mod_cast (Finset.mem_Icc.mp hl).1))
  obtain ⟨C_u_sum, hCu_sum_pos, hu_sum⟩ := sum_l1CompKernelP_mul_l1CaputoError_le_of_pos_hilbert
    (σ_blk := fun l ↦ (l : ℝ) * α) hτ hγ hβ0 hβ1 hCu_dg_nn hK hα0
    (fun l hl ↦ le_mul_of_one_le_left hα0.le (by exact_mod_cast (Finset.mem_Icc.mp hl).1))
  have hC_pos : 0 < symL1ConvConst2D τ γ α K L₁ L₂ C_u_sum C_v_sum
      ((M₄ / 12) * Real.sqrt (L₁ * L₂)) C_mix := by
    rw [symL1ConvConst2D_def, ← compactSymL1ConvConst2D_def]
    exact compactSymL1ConvConst2D_pos hL₁ hL₂ hτ hγ0 hβ0 hβ1 hβ hK hCu_sum_pos hCv_sum_pos hCmix
  refine ⟨symL1ConvConst2D τ γ α K L₁ L₂ C_u_sum C_v_sum ((M₄ / 12) * Real.sqrt (L₁ * L₂)) C_mix,
    hC_pos, fun {m₁ m₂ N h₁ h₂ _} hh₁ hh₂ hN {U V} hsch n hn ↦ ?_⟩
  obtain ⟨hh₁_pos, _, hx_mem⟩ := gridStep_pos_mem_Ioo hL₁ hh₁
  obtain ⟨hh₂_pos, _, hy_mem⟩ := gridStep_pos_mem_Ioo hL₂ hh₂
  let x₁ : Fin m₁ → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
  let x₂ : Fin m₂ → ℝ := fun j ↦ ((j : ℝ) + 1) * h₂
  let t : ℕ → ℝ := symGradedNode τ γ N
  let uGrid : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun s ↦ ⟨fun p ↦ u (x₁ p.1) (x₂ p.2) s⟩
  let vGrid : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun s ↦ ⟨fun p ↦ v (x₁ p.1) (x₂ p.2) s⟩
  let negDeltaU : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun k ↦
    ⟨fun p ↦ -iteratedDerivWithin 2 (fun x' ↦ u x' (x₂ p.2) (t k)) (Icc 0 L₁) (x₁ p.1) +
      -iteratedDerivWithin 2 (fun y' ↦ u (x₁ p.1) y' (t k)) (Icc 0 L₂) (x₂ p.2)⟩
  let R_v : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun k ↦ l1CaputoError τ γ β N k vGrid
  let R_u : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun k ↦ l1CaputoError τ γ β N k uGrid
  let R_s : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    fun k ↦ dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (uGrid (t k)) - negDeltaU k
  let u_h_seq : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun k ↦ uGrid (t k)
  let eU : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun k ↦ uGrid (t k) - U k
  let eV : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun k ↦ vGrid (t k) - V k
  obtain ⟨hv_grid0, hu_grid_hist, hv_grid_eq, hpde_grid⟩ :=
    pde_grid_equations_2D hL₁ hL₂ hτ hγ0 hα0 hβ0 hβ1 hh₁ hh₂ hN hCu hCv
      u v a₀ f hv0 hu_hist hv_eq hpde hv_reg hu_reg
  have hpde_disc : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      caputoDeriv β 0 vGrid (t k) + dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (uGrid (t k)) +
        uGrid (t k - τ) =
        (⟨fun p ↦ f (x₁ p.1) (x₂ p.2) (t k)⟩ : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) +
          R_s k := fun k hk ↦ by
    have h1 := hpde_grid k hk; dsimp only [R_s]; rw [← h1]; abel
  have herr : IsSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N (fun k ↦ -R_v k + R_s k)
      (fun k ↦ R_u k - (adiMu t β k ^ 3) •
        mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h_seq k)) eU eV :=
    symL1ADI_2D_error_system_of_scheme hγ0.ne' hN hv_grid0 hu_grid_hist hv_grid_eq hpde_disc hsch
  have hRu : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j *
        ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (R_u j)‖ ≤ C_u_sum * (N : ℝ) ^ (-min (γ * α) (2 - β)) :=
    pde_hRu_2D (discreteGrad2DCLM m₁ m₂ h₁ h₂) zero_le_one (fun v ↦ by rw [one_mul])
      hL₁ hL₂ hτ hγ hα0 hβ1 hh₁ hh₂ hN hCu u (fun s hs ↦ ⟨hu_x_bd s hs, hu_y_bd s hs⟩)
      hu_reg hu_grad1 hu_grad2 fun k hk hw ↦
        hu_sum hN (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hw
  have hRv : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j *
        ‖R_v j‖ ≤ C_v_sum * (N : ℝ) ^ (-min (γ * β) (2 - β)) := fun k hk ↦
    hv_sum hN (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 fun l hl ↦
      blockReg_discreteL2_of_pointwise (m₁ := m₁) (m₂ := m₂) hL₁ hL₂ hh₁ hh₂ hCv v (hv_reg l hl)
  have hRs : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖R_s j‖ ≤ ((M₄ / 12) * Real.sqrt (L₁ * L₂)) * (h₁ ^ 2 + h₂ ^ 2) := fun j hj ↦
    dirichletLaplacian2D_consistency_le hL₁ hL₂ hh₁ hh₂ hM₄ (fun x y ↦ u x y (t j))
      (fun q ↦ hu_x_bd (t j) (symGradedNode_mem_Icc_zero hτ hγ0 hN hj) (x₂ q) (hy_mem q))
      (fun q ↦ hu_x_cd (t j) (symGradedNode_mem_Icc_zero hτ hγ0 hN hj) (x₂ q) (hy_mem q))
      (fun p ↦ hu_y_bd (t j) (symGradedNode_mem_Icc_zero hτ hγ0 hN hj) (x₁ p) (hx_mem p))
      (fun p ↦ hu_y_cd (t j) (symGradedNode_mem_Icc_zero hτ hγ0 hN hj) (x₁ p) (hx_mem p))
  have hMix' : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h_seq j))‖ ≤ C_mix :=
    fun j hj ↦ hMix hh₁ hh₂ (t j) (symGradedNode_mem_Icc_zero hτ hγ0 hN hj)
  exact symL1ADI_2D_unconditional_convergence (R_u := R_u) (R_v := R_v)
    (R_s := R_s) (u_h := u_h_seq) (eU := eU) (eV := eV) hL₁ hL₂ hh₁_pos hh₂_pos
    (le_of_eq (by rw [hh₁]; field_simp)) (le_of_eq (by rw [hh₂]; field_simp))
    hτ hγ hα0 hα1 hβ hN hCs_nn herr hRu hRv hRs hMix' n hn

end StandardADI2DPDE

end Papers.arxiv_2609_33406
