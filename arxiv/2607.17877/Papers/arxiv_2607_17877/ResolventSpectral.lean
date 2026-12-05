module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.ResolventStieltjes
import PaperLib.Analysis.Matrix.Wirtinger
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Spectral Measure Identities and Almost-Sure ESD Convergence

Spectral-measure log-determinant identities, Remark 2 almost-sure weak convergence of the
empirical spectral distribution to the deterministic-equivalent Stieltjes measure (whose existence
is proved in `ResolventStieltjes.lean`), and a non-degenerate `K = 2` joint-hypothesis witness
for Hongru Li et al., *Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems*,
`arXiv:2607.17877v1`, formalized with standard Lean axioms.

## Main declarations

- `log_det_one_add_eq_sum_eigenvalues`,
  `log_det_one_add_eq_card_mul_integral_spectralMeasure`
- `tendsto_stieltjes_empiricalSpectralMeasure_ae_of_Fbar`
- `tendsto_stieltjes_empiricalSpectralMeasure_ae`
- `exists_nondegenerate_resolventSpectral_witness`
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
  Polynomial Topology

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instResSpectralMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Log-Determinant Spectral-Measure Identities -/

private lemma re_trace_le_card_mul_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : B.trace.re ≤ (Fintype.card ι : ℝ) * ‖B‖ :=
  (Complex.re_le_norm B.trace).trans (Matrix.norm_trace_le_card_mul_l2_opNorm B)

private lemma hermitian_spectral_unitary_eq {N_r : ℕ} {G : Matrix (Fin N_r) (Fin N_r) ℂ}
    (hG : G.IsHermitian) :
    G = (hG.eigenvectorUnitary : Matrix (Fin N_r) (Fin N_r) ℂ) *
      Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ)) *
      (hG.eigenvectorUnitary : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ := by
  have h := hG.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, Function.comp_def] at h
  exact h

/-- Eigenvalue log-sum representation of `log Re det(I + x⁻¹ G)` for PSD `G` and `x > 0`. -/
theorem log_det_one_add_eq_sum_eigenvalues {N_r : ℕ} {G : Matrix (Fin N_r) (Fin N_r) ℂ}
    (hG : G.PosSemidef) {x : ℝ} (hx : 0 < x) :
    Real.log (1 + (x : ℂ)⁻¹ • G).det.re =
      ∑ i : Fin N_r, Real.log (1 + hG.isHermitian.eigenvalues i / x) := by
  let U : Matrix (Fin N_r) (Fin N_r) ℂ := hG.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.2
  let d : Fin N_r → ℝ := fun i ↦ 1 + hG.isHermitian.eigenvalues i / x
  have hmat : (1 : Matrix (Fin N_r) (Fin N_r) ℂ) + (x : ℂ)⁻¹ • G =
      U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hermitian_spectral_unitary_eq hG.isHermitian]
    have h1 : (1 : Matrix (Fin N_r) (Fin N_r) ℂ) =
        U * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    have hdiag : Matrix.diagonal (fun _ ↦ (1 : ℂ)) +
        (x : ℂ)⁻¹ • Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, d, div_eq_inv_mul]
    rw [h1, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add, hdiag]
  have hdet : (1 + (x : ℂ)⁻¹ • G).det = ((∏ i : Fin N_r, d i : ℝ) : ℂ) := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      show U.det * (∏ i, (d i : ℂ)) * Uᴴ.det = (U.det * Uᴴ.det) * ∏ i, (d i : ℂ) by ring,
      ← Matrix.det_mul, hUU, Matrix.det_one, one_mul, Complex.ofReal_prod]
  rw [hdet, Complex.ofReal_re, Real.log_prod]
  intro i _
  exact (show 0 < d i by
    dsimp only [d]; have := hG.eigenvalues_nonneg i; positivity).ne'

/-- Spectral-measure integral representation of `log Re det(I + x⁻¹ G)` for PSD `G` and `x > 0`. -/
theorem log_det_one_add_eq_card_mul_integral_spectralMeasure {N_r : ℕ} [NeZero N_r]
    {G : Matrix (Fin N_r) (Fin N_r) ℂ} (hG : G.PosSemidef) {x : ℝ} (hx : 0 < x) :
    Real.log (1 + (x : ℂ)⁻¹ • G).det.re = (N_r : ℝ) *
      ∫ t, Real.log (1 + t / x) ∂((G.spectralMeasure hG.isHermitian : Measure ℝ)) := by
  rw [Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N_r)), one_mul,
    log_det_one_add_eq_sum_eigenvalues hG hx]

/-! ### 2. Compactification, Partial Fractions, and Stone–Weierstrass Helpers for Remark 2 -/

private def resolventRatFun (q : ℚ) (hq : q < 0) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun u := (u : ℝ) / (1 - (1 + (q : ℝ)) * (u : ℝ))
  continuous_toFun := by
    have hden : Continuous fun u : Set.Icc (0 : ℝ) 1 ↦ 1 - (1 + (q : ℝ)) * (u : ℝ) :=
      continuous_const.sub (continuous_const.mul continuous_subtype_val)
    refine continuous_subtype_val.div hden ?_
    intro u
    have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
    have hpos : 0 < 1 - (1 + (q : ℝ)) * (u : ℝ) := by
      have : 1 - (1 + (q : ℝ)) * (u : ℝ) = (1 - (u : ℝ)) + (-(q : ℝ)) * (u : ℝ) := by ring
      rw [this]
      rcases u.2.1.eq_or_lt with h0 | hpos_u
      · rw [← h0]; norm_num
      · linarith [u.2.2, mul_pos (neg_pos.mpr hq') hpos_u]
    exact hpos.ne'

private lemma resolventRatFun_denom_ge (q : ℚ) (_hq : q < 0) (u : Set.Icc (0 : ℝ) 1) :
    min 1 (-(q : ℝ)) ≤ 1 - (1 + (q : ℝ)) * (u : ℝ) := by
  have h1 : min 1 (-(q : ℝ)) ≤ 1 := min_le_left _ _
  have h2 : min 1 (-(q : ℝ)) ≤ -(q : ℝ) := min_le_right _ _
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.2.2
  nlinarith

private lemma resolventRatFun_mul_eq {q₁ q₂ : ℚ} (hq₁ : q₁ < 0) (hq₂ : q₂ < 0) (hne : q₁ ≠ q₂) :
    resolventRatFun q₁ hq₁ * resolventRatFun q₂ hq₂ =
      (((q₁ : ℝ) - (q₂ : ℝ))⁻¹) • (resolventRatFun q₁ hq₁ - resolventRatFun q₂ hq₂) := by
  ext u
  have hne' : (q₁ : ℝ) - (q₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hd1 : 1 - (1 + (q₁ : ℝ)) * (u : ℝ) ≠ 0 := by
    have hq₁' : (q₁ : ℝ) < 0 := by exact_mod_cast hq₁
    linarith [resolventRatFun_denom_ge q₁ hq₁ u, lt_min zero_lt_one (neg_pos.mpr hq₁')]
  have hd2 : 1 - (1 + (q₂ : ℝ)) * (u : ℝ) ≠ 0 := by
    have hq₂' : (q₂ : ℝ) < 0 := by exact_mod_cast hq₂
    linarith [resolventRatFun_denom_ge q₂ hq₂ u, lt_min zero_lt_one (neg_pos.mpr hq₂')]
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    smul_eq_mul, resolventRatFun, ContinuousMap.coe_mk]
  rw [div_mul_div_comm, div_sub_div _ _ hd1 hd2, inv_mul_eq_div, div_div,
    div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero (mul_ne_zero hd1 hd2) hne')]
  ring

private lemma span_resolventRatFun_dense :
    let S : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
      {1} ∪ Set.range fun q : {q : ℚ // q < 0} ↦ resolventRatFun q.1 q.2
    (Submodule.span ℝ S).topologicalClosure = ⊤ := by
  intro S
  let V := (Submodule.span ℝ S).topologicalClosure
  have hS_sub : S ⊆ (V : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    Submodule.subset_span.trans (Submodule.le_topologicalClosure (Submodule.span ℝ S))
  have hV_closed : IsClosed (V : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    Submodule.isClosed_topologicalClosure (Submodule.span ℝ S)
  have hS_mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ V := by
    rintro a (rfl | ⟨⟨q₁, hq₁⟩, rfl⟩) b (rfl | ⟨⟨q₂, hq₂⟩, rfl⟩)
    · simpa using hS_sub (Or.inl rfl)
    · simpa using hS_sub (Or.inr ⟨⟨q₂, hq₂⟩, rfl⟩)
    · simpa using hS_sub (Or.inr ⟨⟨q₁, hq₁⟩, rfl⟩)
    · by_cases hne : q₁ ≠ q₂
      · rw [resolventRatFun_mul_eq hq₁ hq₂ hne]
        exact V.smul_mem _ (V.sub_mem (hS_sub (Or.inr ⟨⟨q₁, hq₁⟩, rfl⟩))
          (hS_sub (Or.inr ⟨⟨q₂, hq₂⟩, rfl⟩)))
      · push Not at hne; subst hne
        let r : ℕ → ℚ := fun k ↦ q₁ - ((k + 1 : ℕ) : ℚ)⁻¹
        have hr_lt : ∀ k, r k < 0 := fun k ↦ by
          have : (0 : ℚ) < ((k + 1 : ℕ) : ℚ)⁻¹ := by positivity
          linarith
        have hr_ne : ∀ k, q₁ ≠ r k := fun k ↦ by
          have : (0 : ℚ) < ((k + 1 : ℕ) : ℚ)⁻¹ := by positivity
          dsimp only [r]; linarith
        have hmem_k : ∀ k, resolventRatFun q₁ hq₁ * resolventRatFun (r k) (hr_lt k) ∈ V :=
          fun k ↦ by
            rw [resolventRatFun_mul_eq hq₁ (hr_lt k) (hr_ne k)]
            exact V.smul_mem _ (V.sub_mem (hS_sub (Or.inr ⟨⟨q₁, hq₁⟩, rfl⟩))
              (hS_sub (Or.inr ⟨⟨r k, hr_lt k⟩, rfl⟩)))
        have htend : Tendsto (fun k ↦ resolventRatFun (r k) (hr_lt k)) atTop
            (𝓝 (resolventRatFun q₁ hq₁)) := by
          have hq₁' : (q₁ : ℝ) < 0 := by exact_mod_cast hq₁
          let m : ℝ := min 1 (-(q₁ : ℝ))
          have hm : 0 < m := lt_min zero_lt_one (neg_pos.mpr hq₁')
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε * m ^ 2))
          refine ⟨N, fun k hk ↦ ?_⟩
          refine lt_of_le_of_lt
            ((ContinuousMap.dist_le (C := ((k + 1 : ℕ) : ℝ)⁻¹ / m ^ 2) (by positivity)).mpr
              fun u ↦ ?_) ?_
          · have hdiff : (r k : ℝ) - (q₁ : ℝ) = -((k + 1 : ℕ) : ℝ)⁻¹ := by
              dsimp only [r]; push_cast; ring
            have hd1 : m ≤ 1 - (1 + (q₁ : ℝ)) * (u : ℝ) := resolventRatFun_denom_ge q₁ hq₁ u
            have hd2 : m ≤ 1 - (1 + (r k : ℝ)) * (u : ℝ) := by
              have hle : m ≤ min 1 (-(r k : ℝ)) := by
                refine min_le_min_left 1 ?_
                dsimp only [r]; push_cast
                have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
                linarith
              exact hle.trans (resolventRatFun_denom_ge (r k) (hr_lt k) u)
            rw [Real.dist_eq]
            simp only [resolventRatFun, ContinuousMap.coe_mk]
            have hsub : (u : ℝ) / (1 - (1 + (r k : ℝ)) * (u : ℝ)) -
                  (u : ℝ) / (1 - (1 + (q₁ : ℝ)) * (u : ℝ)) =
                ((r k : ℝ) - (q₁ : ℝ)) * (u : ℝ) ^ 2 /
                  ((1 - (1 + (r k : ℝ)) * (u : ℝ)) * (1 - (1 + (q₁ : ℝ)) * (u : ℝ))) := by
              rw [div_sub_div _ _ (hm.trans_le hd2).ne' (hm.trans_le hd1).ne']
              congr 1; ring
            rw [hsub, hdiff, abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity),
              abs_of_nonneg (sq_nonneg _), abs_of_pos (mul_pos (hm.trans_le hd2) (hm.trans_le hd1))]
            have hu2 : (u : ℝ) ^ 2 ≤ 1 := by nlinarith [u.2.1, u.2.2]
            calc ((k + 1 : ℕ) : ℝ)⁻¹ * (u : ℝ) ^ 2 /
                  ((1 - (1 + (r k : ℝ)) * (u : ℝ)) * (1 - (1 + (q₁ : ℝ)) * (u : ℝ)))
                ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * 1 / (m * m) :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_left hu2 (by positivity))
                    (mul_pos hm hm) (mul_le_mul hd2 hd1 hm.le (hm.trans_le hd2).le)
              _ = ((k + 1 : ℕ) : ℝ)⁻¹ / m ^ 2 := by rw [mul_one, sq]
          · have hk' : 1 / (ε * m ^ 2) < ((k + 1 : ℕ) : ℝ) := by
              have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              push_cast; linarith
            rw [div_lt_iff₀ (sq_pos_of_pos hm), inv_eq_one_div,
              div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
            have := (div_lt_iff₀ (mul_pos hε (sq_pos_of_pos hm))).mp hk'
            linarith
        exact hV_closed.mem_of_tendsto (tendsto_const_nhds.mul htend) (Eventually.of_forall hmem_k)
  have hmul_S_V : ∀ a ∈ S, ∀ y ∈ V, a * y ∈ V := fun a ha y hy ↦ by
    let W : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
      { carrier := {y | a * y ∈ V}
        add_mem' := fun hx hy ↦ by simpa [mul_add] using V.add_mem hx hy
        zero_mem' := by simp
        smul_mem' := fun c x hx ↦ by simpa [mul_smul_comm] using V.smul_mem c hx }
    have hW_closed : IsClosed (W : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
      hV_closed.preimage (continuous_const.mul continuous_id)
    have hS_W : S ⊆ (W : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := fun b hb ↦ hS_mul a ha b hb
    exact (Submodule.span ℝ S).topologicalClosure_minimal (Submodule.span_le.mpr hS_W) hW_closed hy
  have hV_mul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := fun x hx y hy ↦ by
    let W : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
      { carrier := {x | x * y ∈ V}
        add_mem' := fun hx₁ hx₂ ↦ by simpa [add_mul] using V.add_mem hx₁ hx₂
        zero_mem' := by simp
        smul_mem' := fun c x₁ hx₁ ↦ by simpa [smul_mul_assoc] using V.smul_mem c hx₁ }
    have hW_closed : IsClosed (W : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
      hV_closed.preimage (continuous_id.mul continuous_const)
    have hS_W : S ⊆ (W : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := fun a ha ↦ hmul_S_V a ha y hy
    exact (Submodule.span ℝ S).topologicalClosure_minimal (Submodule.span_le.mpr hS_W) hW_closed hx
  let A : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
    { carrier := V
      add_mem' := V.add_mem'
      zero_mem' := V.zero_mem'
      one_mem' := hS_sub (Or.inl rfl)
      mul_mem' := fun hx hy ↦ hV_mul _ hx _ hy
      algebraMap_mem' := fun r ↦ by
        simpa [Algebra.algebraMap_eq_smul_one] using V.smul_mem r (hS_sub (Or.inl rfl)) }
  have hsep : A.SeparatesPoints := fun u v huv ↦ by
    refine ⟨resolventRatFun (-1) (by norm_num),
      ⟨resolventRatFun (-1) (by norm_num), hS_sub (Or.inr ⟨⟨-1, by norm_num⟩, rfl⟩), rfl⟩, ?_⟩
    simp only [resolventRatFun, ContinuousMap.coe_mk, Rat.cast_neg, Rat.cast_one, add_neg_cancel,
      zero_mul, sub_zero, div_one]
    exact Subtype.coe_ne_coe.mpr huv
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  ext f
  simp only [Submodule.mem_top, iff_true]
  have hf : f ∈ A.topologicalClosure := htop ▸ Algebra.mem_top
  have hcl : (A.topologicalClosure : Set C(Set.Icc (0 : ℝ) 1, ℝ)) = (V : Set _) :=
    hV_closed.closure_eq
  exact SetLike.mem_coe.mp (hcl ▸ (SetLike.mem_coe.mpr hf))

private lemma eventually_ofReal_lt_of_pos_liminf' {u : ℕ → ℝ≥0∞}
    (hu : 0 < liminf u atTop) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ENNReal.ofReal c < u n := by
  let a : ℝ≥0∞ := min (liminf u atTop) 1
  have ha_pos : 0 < a := lt_min hu zero_lt_one
  have ha_top : a ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  refine ⟨a.toReal / 2, half_pos (ENNReal.toReal_pos ha_pos.ne' ha_top), ?_⟩
  have hlt : ENNReal.ofReal (a.toReal / 2) < liminf u atTop := by
    refine lt_of_lt_of_le (b := a) ?_ (min_le_left (liminf u atTop) 1)
    conv_rhs => rw [← ENNReal.ofReal_toReal ha_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos ha_pos.ne' ha_top)).mpr
      (half_lt_self (ENNReal.toReal_pos ha_pos.ne' ha_top))
  exact Filter.eventually_lt_of_lt_liminf hlt

private lemma eventually_lt_ofReal_of_limsup_lt_top' {u : ℕ → ℝ≥0∞}
    (hu : limsup u atTop < ⊤) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, u n < ENNReal.ofReal C := by
  refine ⟨(limsup u atTop).toReal + 1, by positivity, ?_⟩
  have hlt : limsup u atTop < ENNReal.ofReal ((limsup u atTop).toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hu.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  exact Filter.eventually_lt_of_limsup_lt hlt

private lemma asymptoticRegime_eventual_bounds' {K : ℕ} [NeZero K] {N_r N_t : ℕ → ℕ}
    {L M : ℕ → Fin K → ℕ} {A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ}
    {Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ}
    (hreg : IsResolventAsymptoticRegime N_r N_t L M A Atilde) :
    ∃ c_dim c_rt C_op c_tr : ℝ, 0 < c_dim ∧ 0 < c_rt ∧ 0 < C_op ∧ 0 < c_tr ∧
      ∀ᶠ n in atTop, 0 < N_r n ∧ 0 < N_t n ∧ (∀ k, 0 < M n k) ∧
        (∀ k, c_dim * (N_r n : ℝ) ≤ (M n k : ℝ)) ∧
        (N_t n : ℝ) ≤ c_rt⁻¹ * (N_r n : ℝ) ∧
        (∀ k, ‖A n k * (A n k)ᴴ‖ ≤ C_op) ∧
        (∀ k, ‖(Atilde n k)ᴴ * Atilde n k‖ ≤ C_op) ∧
        (∀ k, c_tr * (N_r n : ℝ) ≤ (A n k * (A n k)ᴴ).trace.re) ∧
        (∀ k, c_tr * (N_t n : ℝ) ≤ ((Atilde n k)ᴴ * Atilde n k).trace.re) := by
  rw [isResolventAsymptoticRegime_iff] at hreg
  rcases hreg with ⟨hNr, hdim_lo, _, hrt_lo, _, hop_hi, htr_lo⟩
  obtain ⟨c_dim, hc_dim, hEv_dim⟩ := eventually_ofReal_lt_of_pos_liminf' hdim_lo
  obtain ⟨c_rt, hc_rt, hEv_rt⟩ := eventually_ofReal_lt_of_pos_liminf' hrt_lo
  obtain ⟨C_op, hC_op, hEv_op⟩ := eventually_lt_ofReal_of_limsup_lt_top' hop_hi
  obtain ⟨c_tr, hc_tr, hEv_tr⟩ := eventually_ofReal_lt_of_pos_liminf' htr_lo
  have hEv_Nr : ∀ᶠ n in atTop, 0 < N_r n := hNr.eventually (eventually_gt_atTop 0)
  refine ⟨c_dim, c_rt, C_op, c_tr, hc_dim, hc_rt, hC_op, hc_tr, ?_⟩
  filter_upwards [hEv_Nr, hEv_dim, hEv_rt, hEv_op, hEv_tr] with n hNr_pos hdim hrt hop htr
  have hNr_r : (0 : ℝ) < N_r n := Nat.cast_pos.mpr hNr_pos
  have hrt_real : c_rt < (N_r n : ℝ) / (N_t n : ℝ) :=
    lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hrt
  have hNt_pos : 0 < N_t n := by
    by_contra h0
    have h0' : N_t n = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.cast_zero, div_zero] at hrt_real
    linarith
  have hNt_r : (0 : ℝ) < N_t n := Nat.cast_pos.mpr hNt_pos
  have hM_lo : ∀ k, c_dim * (N_r n : ℝ) ≤ (M n k : ℝ) := fun k ↦ by
    have hk : ENNReal.ofReal c_dim < ENNReal.ofReal ((M n k : ℝ) / (N_r n : ℝ)) :=
      hdim.trans_le ((Finset.inf'_le _ (Finset.mem_univ k)).trans (min_le_right _ _))
    have hk' : c_dim < (M n k : ℝ) / (N_r n : ℝ) :=
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hk
    exact (le_div_iff₀ hNr_r).mp hk'.le
  have hM_pos : ∀ k, 0 < M n k := fun k ↦ by
    have hpos : (0 : ℝ) < (M n k : ℝ) := (mul_pos hc_dim hNr_r).trans_le (hM_lo k)
    exact Nat.cast_pos.mp hpos
  have hNt_le : (N_t n : ℝ) ≤ c_rt⁻¹ * (N_r n : ℝ) := by
    have h1 : c_rt * (N_t n : ℝ) ≤ (N_r n : ℝ) := (le_div_iff₀ hNt_r).mp hrt_real.le
    rw [inv_mul_eq_div, le_div_iff₀' hc_rt]; exact h1
  have hOp_A : ∀ k, ‖A n k * (A n k)ᴴ‖ ≤ C_op := fun k ↦ by
    have hk : ENNReal.ofReal ‖A n k * (A n k)ᴴ‖ < ENNReal.ofReal C_op :=
      ((le_max_left (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
        (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)).trans
        (Finset.le_sup' (fun k ↦ max (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
          (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)) (Finset.mem_univ k))).trans_lt hop
    exact ((ENNReal.ofReal_lt_ofReal_iff hC_op).mp hk).le
  have hOp_At : ∀ k, ‖(Atilde n k)ᴴ * Atilde n k‖ ≤ C_op := fun k ↦ by
    have hk : ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖ < ENNReal.ofReal C_op :=
      ((le_max_right (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
        (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)).trans
        (Finset.le_sup' (fun k ↦ max (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
          (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)) (Finset.mem_univ k))).trans_lt hop
    exact ((ENNReal.ofReal_lt_ofReal_iff hC_op).mp hk).le
  have hTr_A : ∀ k, c_tr * (N_r n : ℝ) ≤ (A n k * (A n k)ᴴ).trace.re := fun k ↦ by
    have hk : ENNReal.ofReal c_tr <
        ENNReal.ofReal ((A n k * (A n k)ᴴ).trace.re / (N_r n : ℝ)) :=
      htr.trans_le ((Finset.inf'_le _ (Finset.mem_univ k)).trans (min_le_left _ _))
    have hk' : c_tr < (A n k * (A n k)ᴴ).trace.re / (N_r n : ℝ) :=
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hk
    exact (le_div_iff₀ hNr_r).mp hk'.le
  have hTr_At : ∀ k, c_tr * (N_t n : ℝ) ≤ ((Atilde n k)ᴴ * Atilde n k).trace.re := fun k ↦ by
    have hk : ENNReal.ofReal c_tr <
        ENNReal.ofReal (((Atilde n k)ᴴ * Atilde n k).trace.re / (N_t n : ℝ)) :=
      htr.trans_le ((Finset.inf'_le _ (Finset.mem_univ k)).trans (min_le_right _ _))
    have hk' : c_tr < ((Atilde n k)ᴴ * Atilde n k).trace.re / (N_t n : ℝ) :=
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hk
    exact (le_div_iff₀ hNt_r).mp hk'.le
  exact ⟨hNr_pos, hNt_pos, hM_pos, hM_lo, hNt_le, hOp_A, hOp_At, hTr_A, hTr_At⟩

private def empiricalSpectralNu {K : ℕ} {N_r N_t : ℕ → ℕ} [∀ n, NeZero (N_r n)]
    {L M : ℕ → Fin K → ℕ}
    (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ)
    (n : ℕ) (X : ∀ k, Matrix (Fin (L n k)) (Fin (M n k)) ℂ) : ProbabilityMeasure ℝ :=
  (sumFactorMatrix (A n) X (Atilde n) *
    (sumFactorMatrix (A n) X (Atilde n))ᴴ).spectralMeasure
    (Matrix.posSemidef_self_mul_conjTranspose
      (sumFactorMatrix (A n) X (Atilde n))).isHermitian

private lemma empiricalSpectralNu_ae_nonneg {K : ℕ} {N_r N_t : ℕ → ℕ} [∀ n, NeZero (N_r n)]
    {L M : ℕ → Fin K → ℕ}
    (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ)
    (n : ℕ) (X : ∀ k, Matrix (Fin (L n k)) (Fin (M n k)) ℂ) :
    ∀ᵐ x ∂(empiricalSpectralNu A Atilde n X : Measure ℝ), 0 ≤ x :=
  (Matrix.posSemidef_self_mul_conjTranspose
    (sumFactorMatrix (A n) X (Atilde n))).ae_mem_Ici_spectralMeasure

private lemma empiricalSpectralNu_stieltjes {K : ℕ} {N_r N_t : ℕ → ℕ} [∀ n, NeZero (N_r n)]
    {L M : ℕ → Fin K → ℕ} (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ)
    (n : ℕ) (X : ∀ k, Matrix (Fin (L n k)) (Fin (M n k)) ℂ) {z : ℝ} (hz : z < 0) :
    ∫ x, (x - z)⁻¹ ∂(empiricalSpectralNu A Atilde n X : Measure ℝ) =
      (N_r n : ℝ)⁻¹ * (resolventMat (sumFactorMatrix (A n) X (Atilde n)) z).trace.re := by
  have h := re_trace_resolventMat_eq_card_mul_integral_spectralMeasure
    (sumFactorMatrix (A n) X (Atilde n)) hz
  have hNr : (N_r n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N_r n))
  rw [empiricalSpectralNu, h, ← mul_assoc, inv_mul_cancel₀ hNr, one_mul]

private lemma empiricalSpectral_stieltjes_mean_tendsto {K : ℕ}
    (N_r N_t : ℕ → ℕ) (L M : ℕ → Fin K → ℕ)
    (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ)
    (hsum : Summable fun n ↦ ((N_r n : ℝ)⁻¹) ^ 2)
    (Fbar : ℕ → ProbabilityMeasure ℝ)
    (hFbar_st : ∀ n, ∀ z < 0,
      (N_r n : ℝ)⁻¹ * (thetaReceive (fun k ↦ A n k * (A n k)ᴴ) z
        (resolventDeltaTilde (fun k ↦ A n k * (A n k)ᴴ)
          (fun k ↦ (Atilde n k)ᴴ * Atilde n k) (M n) z)).trace.re =
        ∫ x, (x - z)⁻¹ ∂(Fbar n : Measure ℝ))
    {P : Polynomial ℝ}
    (hunif : ∀ z₀ < 0, ∀ᶠ n in atTop, ∀ z ≤ z₀,
      ‖((1 : Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ) *
        ((∫ X, resolventMat (sumFactorMatrix (A n) X (Atilde n)) z
            ∂stochGaussianMeasure (L n) (M n)) -
          thetaReceive (fun k ↦ A n k * (A n k)ᴴ) z
            (resolventDeltaTilde (fun k ↦ A n k * (A n k)ᴴ)
              (fun k ↦ (Atilde n k)ᴴ * Atilde n k) (M n) z))).trace‖ ≤
        P.eval (-z)⁻¹ / ((N_r n : ℝ) * |z| ^ 4))
    (q : ℚ) (hq : q < 0) :
    Tendsto (fun n ↦
      (∫ X, (N_r n : ℝ)⁻¹ *
        (resolventMat (sumFactorMatrix (A n) X (Atilde n)) (q : ℝ)).trace.re
        ∂stochGaussianMeasure (L n) (M n)) -
      (∫ x, (x - (q : ℝ))⁻¹ ∂(Fbar n : Measure ℝ))) atTop (𝓝 0) := by
  have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
  have hNr_inv : Tendsto (fun n ↦ ((N_r n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hzero : Tendsto (fun n ↦ (P.eval (-(q : ℝ))⁻¹ / |(q : ℝ)| ^ 4) *
      ((N_r n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hNr_inv.const_mul (P.eval (-(q : ℝ))⁻¹ / |(q : ℝ)| ^ 4)
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [hunif (q : ℝ) hq'] with n hn
  have hbd := hn (q : ℝ) le_rfl
  rw [Matrix.one_mul] at hbd
  have hint_Q : Integrable (fun X ↦ resolventMat (sumFactorMatrix (A n) X (Atilde n)) (q : ℝ))
      (stochGaussianMeasure (L n) (M n)) :=
    Integrable.of_bound
      ((contDiff_resolventMat_sumFactorMatrix (A n)
        (Atilde n) hq').continuous.aestronglyMeasurable)
      (-(q : ℝ))⁻¹ (Eventually.of_forall fun X ↦ l2_opNorm_resolventMat_le _ hq')
  have hcomm : (∫ X, (N_r n : ℝ)⁻¹ *
      (resolventMat (sumFactorMatrix (A n) X (Atilde n)) (q : ℝ)).trace.re
      ∂stochGaussianMeasure (L n) (M n)) = (N_r n : ℝ)⁻¹ *
      ((∫ X, resolventMat (sumFactorMatrix (A n) X (Atilde n)) (q : ℝ)
        ∂stochGaussianMeasure (L n) (M n)).trace).re := by
    rw [integral_const_mul]
    congr 1
    have h1 := (Complex.reCLM.comp (Matrix.traceCLM (Fin (N_r n)))).integral_comp_comm hint_Q
    simpa using h1
  rw [hcomm, ← hFbar_st n (q : ℝ) hq', ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Complex.sub_re,
    ← Matrix.trace_sub]
  calc (N_r n : ℝ)⁻¹ * |((∫ X, resolventMat (sumFactorMatrix (A n) X (Atilde n)) (q : ℝ)
          ∂stochGaussianMeasure (L n) (M n)) - thetaReceive (fun k ↦ A n k * (A n k)ᴴ) (q : ℝ)
          (resolventDeltaTilde (fun k ↦ A n k * (A n k)ᴴ)
            (fun k ↦ (Atilde n k)ᴴ * Atilde n k) (M n) (q : ℝ))).trace.re|
      ≤ (N_r n : ℝ)⁻¹ * ‖((∫ X, resolventMat (sumFactorMatrix (A n) X (Atilde n)) (q : ℝ)
          ∂stochGaussianMeasure (L n) (M n)) - thetaReceive (fun k ↦ A n k * (A n k)ᴴ) (q : ℝ)
          (resolventDeltaTilde (fun k ↦ A n k * (A n k)ᴴ)
            (fun k ↦ (Atilde n k)ᴴ * Atilde n k) (M n) (q : ℝ))).trace‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (N_r n : ℝ)⁻¹ * (P.eval (-(q : ℝ))⁻¹ / ((N_r n : ℝ) * |(q : ℝ)| ^ 4)) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = P.eval (-(q : ℝ))⁻¹ / |(q : ℝ)| ^ 4 * ((N_r n : ℝ)⁻¹) ^ 2 := by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

private def compactifyReal : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦
  ⟨(max x 0 + 1)⁻¹, inv_nonneg.mpr (by linarith [le_max_right x 0]),
    inv_le_one_of_one_le₀ (by linarith [le_max_right x 0])⟩

private lemma continuous_compactifyReal : Continuous compactifyReal :=
  ((continuous_id.max continuous_const).add continuous_const).inv₀
    (fun x ↦ by dsimp only [Pi.add_apply, id_eq]; linarith [le_max_right x 0]) |>.subtype_mk _

private lemma compactifyReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (compactifyReal x : ℝ) = (x + 1)⁻¹ := by
  simp [compactifyReal, max_eq_left hx]

private lemma resolventRatFun_compactifyReal (q : {q : ℚ // q < 0}) {x : ℝ} (hx : 0 ≤ x) :
    resolventRatFun q.1 q.2 (compactifyReal x) = (x - (q.1 : ℝ))⁻¹ := by
  have hq' : (q.1 : ℝ) < 0 := by exact_mod_cast q.2
  simp only [resolventRatFun, ContinuousMap.coe_mk, compactifyReal_of_nonneg hx]
  have hx1 : x + 1 ≠ 0 := by linarith
  have hden : (1 - (1 + (q.1 : ℝ)) * (x + 1)⁻¹) * (x + 1) = x - (q.1 : ℝ) := by
    rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hx1, mul_one]; ring
  rw [← mul_div_mul_right ((x + 1)⁻¹) (1 - (1 + (q.1 : ℝ)) * (x + 1)⁻¹) hx1,
    inv_mul_cancel₀ hx1, hden, one_div]

private lemma empiricalSpectral_compact_tendsto {K : ℕ}
    (N_r N_t : ℕ → ℕ) [∀ n, NeZero (N_r n)] (L M : ℕ → Fin K → ℕ)
    (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ)
    (Fbar : ℕ → ProbabilityMeasure ℝ)
    (hFbar_supp : ∀ n, ∀ᵐ x ∂(Fbar n : Measure ℝ), 0 ≤ x)
    (ω : ∀ n, ∀ k, Matrix (Fin (L n k)) (Fin (M n k)) ℂ)
    (hω : ∀ q : {q : ℚ // q < 0},
      Tendsto (fun n ↦
        (∫ x, (x - (q.1 : ℝ))⁻¹ ∂(empiricalSpectralNu A Atilde n (ω n) : Measure ℝ)) -
        (∫ x, (x - (q.1 : ℝ))⁻¹ ∂(Fbar n : Measure ℝ))) atTop (𝓝 0))
    (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Tendsto (fun n ↦
      (∫ x, h (compactifyReal x) ∂(empiricalSpectralNu A Atilde n (ω n) : Measure ℝ)) -
      (∫ x, h (compactifyReal x) ∂(Fbar n : Measure ℝ))) atTop (𝓝 0) := by
  let ν := empiricalSpectralNu A Atilde
  let S : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
    {1} ∪ Set.range fun q : {q : ℚ // q < 0} ↦ resolventRatFun q.1 q.2
  have hspan : ∀ p ∈ Submodule.span ℝ S,
      Tendsto (fun n ↦ (∫ x, p (compactifyReal x) ∂(ν n (ω n) : Measure ℝ)) -
        (∫ x, p (compactifyReal x) ∂(Fbar n : Measure ℝ))) atTop (𝓝 0) := fun p hp ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro p (rfl | ⟨q, rfl⟩)
      · simp [probReal_univ]
      · refine (hω q).congr fun n ↦ ?_
        have h1 : ∫ x, (x - (q.1 : ℝ))⁻¹ ∂(ν n (ω n) : Measure ℝ) =
            ∫ x, resolventRatFun q.1 q.2 (compactifyReal x) ∂(ν n (ω n) : Measure ℝ) :=
          integral_congr_ae <| by
            filter_upwards [empiricalSpectralNu_ae_nonneg A Atilde n (ω n)] with x hx
            exact (resolventRatFun_compactifyReal q hx).symm
        have h2 : ∫ x, (x - (q.1 : ℝ))⁻¹ ∂(Fbar n : Measure ℝ) =
            ∫ x, resolventRatFun q.1 q.2 (compactifyReal x) ∂(Fbar n : Measure ℝ) :=
          integral_congr_ae <| by
            filter_upwards [hFbar_supp n] with x hx
            exact (resolventRatFun_compactifyReal q hx).symm
        rw [h1, h2]
    · simp
    · intro p₁ p₂ _ _ hp₁ hp₂
      have hint : ∀ (μ : ProbabilityMeasure ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)),
          Integrable (fun x ↦ u (compactifyReal x)) (μ : Measure ℝ) := fun μ u ↦
        Integrable.of_bound (u.continuous.comp continuous_compactifyReal).aestronglyMeasurable ‖u‖
          (Eventually.of_forall fun x ↦ u.norm_coe_le_norm (compactifyReal x))
      simpa [add_sub_add_comm, integral_add (hint _ p₁) (hint _ p₂)] using hp₁.add hp₂
    · intro c p _ hp
      simpa [integral_const_mul, mul_sub] using hp.const_mul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : h ∈ (Submodule.span ℝ S).topologicalClosure := span_resolventRatFun_dense ▸ trivial
  obtain ⟨p, hp_mem, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hspan p hp_mem)) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff_le : ∀ (μ : ProbabilityMeasure ℝ),
      |∫ x, h (compactifyReal x) ∂(μ : Measure ℝ) -
        ∫ x, p (compactifyReal x) ∂(μ : Measure ℝ)| ≤ ε / 3 := fun μ ↦ by
    have hint_h : Integrable (fun x ↦ h (compactifyReal x)) (μ : Measure ℝ) :=
      Integrable.of_bound (h.continuous.comp continuous_compactifyReal).aestronglyMeasurable ‖h‖
        (Eventually.of_forall fun x ↦ h.norm_coe_le_norm (compactifyReal x))
    have hint_p : Integrable (fun x ↦ p (compactifyReal x)) (μ : Measure ℝ) :=
      Integrable.of_bound (p.continuous.comp continuous_compactifyReal).aestronglyMeasurable ‖p‖
        (Eventually.of_forall fun x ↦ p.norm_coe_le_norm (compactifyReal x))
    rw [← integral_sub hint_h hint_p]
    calc |∫ x, (h (compactifyReal x) - p (compactifyReal x)) ∂(μ : Measure ℝ)|
        ≤ ∫ x, |h (compactifyReal x) - p (compactifyReal x)| ∂(μ : Measure ℝ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, ε / 3 ∂(μ : Measure ℝ) := by
          refine integral_mono (hint_h.sub hint_p).abs (integrable_const _) fun x ↦ ?_
          exact ((ContinuousMap.dist_apply_le_dist (compactifyReal x)).trans hdist.le)
      _ = ε / 3 := by simp [probReal_univ]
  have hp_n := hN n hn
  rw [Real.dist_eq, sub_zero] at hp_n ⊢
  set a := ∫ x, h (compactifyReal x) ∂(ν n (ω n) : Measure ℝ)
  set b := ∫ x, p (compactifyReal x) ∂(ν n (ω n) : Measure ℝ)
  set c := ∫ x, p (compactifyReal x) ∂(Fbar n : Measure ℝ)
  set d := ∫ x, h (compactifyReal x) ∂(Fbar n : Measure ℝ)
  have h1 : |a - b| ≤ ε / 3 := hdiff_le (ν n (ω n))
  have h2 : |d - c| ≤ ε / 3 := hdiff_le (Fbar n)
  calc |a - d| = |(a - b) + (b - c) - (d - c)| := by congr 1; ring
    _ ≤ |(a - b) + (b - c)| + |d - c| := abs_sub _ _
    _ ≤ |a - b| + |b - c| + |d - c| := by gcongr; exact abs_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h1 hp_n) h2
    _ = ε := by ring

private lemma empiricalSpectral_cr_le {K N_r N_t : ℕ} {L_dim M : Fin K → ℕ}
    {A : ∀ k, Matrix (Fin N_r) (Fin (L_dim k)) ℂ}
    {Atilde : ∀ k, Matrix (Fin (M k)) (Fin N_t) ℂ}
    {c_dim c_rt C_op : ℝ} (hc_dim : 0 < c_dim) (hc_rt : 0 < c_rt) (hC_op : 0 < C_op)
    (hNr_pos : 0 < N_r)
    (hM_lo : ∀ k, c_dim * (N_r : ℝ) ≤ (M k : ℝ))
    (hNt_le : (N_t : ℝ) ≤ c_rt⁻¹ * (N_r : ℝ))
    (hOp_A : ∀ k, ‖A k * (A k)ᴴ‖ ≤ C_op)
    (hOp_At : ∀ k, ‖(Atilde k)ᴴ * Atilde k‖ ≤ C_op) :
    ∑ l : Fin K, ‖A l * (A l)ᴴ‖ * (M l : ℝ)⁻¹ * ((Atilde l)ᴴ * Atilde l).trace.re ≤
      (K : ℝ) * C_op ^ 2 * c_rt⁻¹ * c_dim⁻¹ := by
  have hNr_r : (0 : ℝ) < N_r := Nat.cast_pos.mpr hNr_pos
  have hMinv : ∀ k, (M k : ℝ)⁻¹ ≤ c_dim⁻¹ * (N_r : ℝ)⁻¹ := fun k ↦ by
    rw [← mul_inv]; exact inv_anti₀ (mul_pos hc_dim hNr_r) (hM_lo k)
  have hNt_div_M : ∀ k, (N_t : ℝ) / (M k : ℝ) ≤ c_rt⁻¹ * c_dim⁻¹ := fun k ↦ by
    rw [div_eq_mul_inv]
    calc (N_t : ℝ) * (M k : ℝ)⁻¹
        ≤ (c_rt⁻¹ * (N_r : ℝ)) * (c_dim⁻¹ * (N_r : ℝ)⁻¹) :=
          mul_le_mul hNt_le (hMinv k) (by positivity) (by positivity)
      _ = c_rt⁻¹ * c_dim⁻¹ := by
          rw [mul_assoc, mul_left_comm (N_r : ℝ), mul_inv_cancel₀ hNr_r.ne', mul_one]
  calc _ ≤ ∑ _l : Fin K, C_op * (c_rt⁻¹ * c_dim⁻¹) * C_op :=
        Finset.sum_le_sum fun l _ ↦ by
          have htr_le : ((Atilde l)ᴴ * Atilde l).trace.re ≤ (N_t : ℝ) * C_op := by
            have := re_trace_le_card_mul_l2_opNorm ((Atilde l)ᴴ * Atilde l)
            rw [Fintype.card_fin] at this
            exact this.trans (mul_le_mul_of_nonneg_left (hOp_At l) (Nat.cast_nonneg _))
          have htr_nn : 0 ≤ ((Atilde l)ᴴ * Atilde l).trace.re :=
            (Complex.nonneg_iff.mp
              (Matrix.posSemidef_conjTranspose_mul_self (Atilde l)).trace_nonneg).1
          calc ‖A l * (A l)ᴴ‖ * (M l : ℝ)⁻¹ * ((Atilde l)ᴴ * Atilde l).trace.re
              ≤ C_op * (M l : ℝ)⁻¹ * ((N_t : ℝ) * C_op) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hOp_A l) (by positivity)) htr_le
                  htr_nn (by positivity)
            _ = C_op * ((N_t : ℝ) / (M l : ℝ)) * C_op := by rw [div_eq_mul_inv]; ring
            _ ≤ C_op * (c_rt⁻¹ * c_dim⁻¹) * C_op :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hNt_div_M l) hC_op.le)
                  hC_op.le
    _ = (K : ℝ) * C_op ^ 2 * c_rt⁻¹ * c_dim⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma empiricalSpectral_tail_err (f : BoundedContinuousFunction ℝ ℝ) (M_val : ℝ)
    (hMv : 0 < M_val) (μ : ProbabilityMeasure ℝ) (hμ_supp : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) :
    let ψ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun u ↦ (max (u : ℝ) (M_val + 1)⁻¹)⁻¹ - 1,
        ((continuous_subtype_val.max continuous_const).inv₀
          (fun u ↦ ((inv_pos.mpr (by linarith : 0 < M_val + 1)).trans_le
            (le_max_right _ _)).ne')).sub continuous_const⟩
    |∫ x, f x ∂(μ : Measure ℝ) - ∫ x, f (ψ (compactifyReal x)) ∂(μ : Measure ℝ)| ≤
      2 * ‖f‖ * (μ : Measure ℝ).real (Set.Ici M_val) := by
  intro ψ
  let h : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun u ↦ f (ψ u), f.continuous.comp ψ.continuous⟩
  have hψ_id : ∀ x : ℝ, 0 ≤ x → x ≤ M_val → ψ (compactifyReal x) = x := fun x hx0 hxM ↦ by
    have hge : (M_val + 1)⁻¹ ≤ (x + 1)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    simp only [ψ, ContinuousMap.coe_mk, compactifyReal_of_nonneg hx0, max_eq_left hge,
      inv_inv, add_sub_cancel_right]
  have hint_f : Integrable (fun x ↦ f x) (μ : Measure ℝ) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
  have hint_h : Integrable (fun x ↦ h (compactifyReal x)) (μ : Measure ℝ) :=
    Integrable.of_bound (h.continuous.comp continuous_compactifyReal).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x ↦ f.norm_coe_le_norm _)
  change |∫ x, f x ∂(μ : Measure ℝ) - ∫ x, h (compactifyReal x) ∂(μ : Measure ℝ)| ≤ _
  rw [← integral_sub hint_f hint_h]
  have hbd_ae : ∀ᵐ x ∂(μ : Measure ℝ),
      |f x - h (compactifyReal x)| ≤ Set.indicator (Set.Ici M_val) (fun _ ↦ 2 * ‖f‖) x := by
    filter_upwards [hμ_supp] with x hx
    simp only [Set.indicator_apply, Set.mem_Ici]
    split_ifs with hM
    · calc |f x - h (compactifyReal x)| ≤ |f x| + |h (compactifyReal x)| := abs_sub _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := by ring
    · have hle : x ≤ M_val := le_of_not_ge hM
      simp [h, hψ_id x hx hle]
  calc |∫ x, (f x - h (compactifyReal x)) ∂(μ : Measure ℝ)|
      ≤ ∫ x, |f x - h (compactifyReal x)| ∂(μ : Measure ℝ) := abs_integral_le_integral_abs
    _ ≤ ∫ x, Set.indicator (Set.Ici M_val) (fun _ ↦ 2 * ‖f‖) x ∂(μ : Measure ℝ) :=
        integral_mono_ae (hint_f.sub hint_h).abs
          ((integrable_const _).indicator measurableSet_Ici) hbd_ae
    _ = 2 * ‖f‖ * (μ : Measure ℝ).real (Set.Ici M_val) := by
        rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]

/-! ### 3. Remark 2: Almost-Sure Weak Convergence of the Empirical Spectral Distribution -/

/-- Almost-sure weak convergence of the empirical spectral distribution against any sequence
`Fbar : ℕ → ProbabilityMeasure ℝ` supported on `[0, ∞)` whose Stieltjes transforms match
`(N_r n)⁻¹ Re Tr Θ_n(z)` for all `z < 0`. -/
theorem tendsto_stieltjes_empiricalSpectralMeasure_ae_of_Fbar {K : ℕ} [NeZero K]
    (N_r N_t : ℕ → ℕ) [∀ n, NeZero (N_r n)] (L M : ℕ → Fin K → ℕ)
    (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ)
    (hreg : IsResolventAsymptoticRegime N_r N_t L M A Atilde)
    (hsum : Summable fun n ↦ ((N_r n : ℝ)⁻¹) ^ 2)
    (Fbar : ℕ → ProbabilityMeasure ℝ)
    (hFbar_supp : ∀ n, ∀ᵐ x ∂(Fbar n : Measure ℝ), 0 ≤ x)
    (hFbar_st : ∀ n, ∀ z < 0,
      (N_r n : ℝ)⁻¹ * (thetaReceive (fun k ↦ A n k * (A n k)ᴴ) z
        (resolventDeltaTilde (fun k ↦ A n k * (A n k)ᴴ)
          (fun k ↦ (Atilde n k)ᴴ * Atilde n k) (M n) z)).trace.re =
        ∫ x, (x - z)⁻¹ ∂(Fbar n : Measure ℝ)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun n ↦ stochGaussianMeasure (L n) (M n)),
      ∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n ↦
          (∫ x, f x ∂(((sumFactorMatrix (A n) (ω n) (Atilde n) *
            (sumFactorMatrix (A n) (ω n) (Atilde n))ᴴ).spectralMeasure
            (Matrix.posSemidef_self_mul_conjTranspose
              (sumFactorMatrix (A n) (ω n) (Atilde n))).isHermitian : Measure ℝ))) -
          (∫ x, f x ∂(Fbar n : Measure ℝ))) atTop (𝓝 0) := by
  let ν := empiricalSpectralNu A Atilde
  obtain ⟨c_dim, c_rt, C_op, c_tr, hc_dim, hc_rt, hC_op, hc_tr, hEv_reg⟩ :=
    asymptoticRegime_eventual_bounds' hreg
  let B_Cr : ℝ := (K : ℝ) * C_op ^ 2 * c_rt⁻¹ * c_dim⁻¹
  have hBCr_nn : 0 ≤ B_Cr := by positivity
  have hR1 : limsup (fun n ↦ ENNReal.ofReal ‖(1 : Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ)‖)
      atTop < ⊤ := by
    have hle : ∀ n, ENNReal.ofReal ‖(1 : Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ)‖ ≤ 1 := fun n ↦ by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal Matrix.l2_opNorm_one_le
    exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hle)).trans_lt
      ENNReal.one_lt_top
  obtain ⟨P, _, _, hunif⟩ := theorem_convergence_resolvent_uniform N_r N_t L M A Atilde
    (fun n ↦ (1 : Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ)) hreg hR1
  have hEv_reg' : ∀ᶠ n in atTop, 0 < N_r n ∧ 0 < N_t n ∧ (∀ k, 0 < M n k) ∧
      (∀ k, c_dim * (N_r n : ℝ) ≤ (M n k : ℝ)) ∧ (N_t n : ℝ) ≤ c_rt⁻¹ * (N_r n : ℝ) ∧
      (∀ k, ‖A n k * (A n k)ᴴ‖ ≤ C_op) ∧ (∀ k, ‖(Atilde n k)ᴴ * Atilde n k‖ ≤ C_op) :=
    hEv_reg.mono fun _ ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hae_rat : ∀ q : {q : ℚ // q < 0},
      ∀ᵐ ω ∂Measure.infinitePi (fun n ↦ stochGaussianMeasure (L n) (M n)),
        Tendsto (fun n ↦
          (∫ x, (x - (q.1 : ℝ))⁻¹ ∂(ν n (ω n) : Measure ℝ)) -
          (∫ x, (x - (q.1 : ℝ))⁻¹ ∂(Fbar n : Measure ℝ))) atTop (𝓝 0) := fun ⟨q, hq⟩ ↦ by
    have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
    have hmean := empiricalSpectral_stieltjes_mean_tendsto N_r N_t L M A Atilde hsum Fbar hFbar_st
      hunif q hq
    have hfluct := tendsto_stieltjes_fluct_ae N_r N_t L M A Atilde hsum hc_dim hc_rt hC_op
      hEv_reg' q hq
    filter_upwards [hfluct] with ω hω
    have hadd := hω.add hmean
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    rw [empiricalSpectralNu_stieltjes A Atilde n (ω n) hq']; ring
  filter_upwards [ae_all_iff.mpr hae_rat] with ω hω
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_nat : ℕ := Nat.ceil (16 * (B_Cr + 1) * (‖f‖ + 1) / ε) + 1
  let M_val : ℝ := (M_nat : ℝ)
  have hMv : 0 < M_val := by positivity
  let ψ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun u ↦ (max (u : ℝ) (M_val + 1)⁻¹)⁻¹ - 1,
      ((continuous_subtype_val.max continuous_const).inv₀
        (fun u ↦ ((inv_pos.mpr (by linarith : 0 < M_val + 1)).trans_le (le_max_right _ _)).ne')).sub
        continuous_const⟩
  let h : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun u ↦ f (ψ u), f.continuous.comp ψ.continuous⟩
  have hEv_Fbar_tight : ∀ᶠ n in atTop,
      (Fbar n : Measure ℝ).real (Set.Ici M_val) ≤ 2 * (B_Cr / M_val) := by
    filter_upwards [hEv_reg] with n ⟨hNr_pos, hNt_pos, hM_pos, hM_lo, hNt_le,
        hOp_A, hOp_At, hTr_A, hTr_At⟩
    have hNr_r : (0 : ℝ) < N_r n := Nat.cast_pos.mpr hNr_pos
    have hNt_r : (0 : ℝ) < N_t n := Nat.cast_pos.mpr hNt_pos
    have h1 := prob_Ici_le_two_mul_one_sub_stieltjes (Fbar n) (hFbar_supp n) hMv
    rw [← hFbar_st n (-M_val) (neg_lt_zero.mpr hMv)] at h1
    have h2 := one_sub_mul_inv_card_trace_thetaReceive_le
      (fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A n k))
      (fun k ↦ (mul_pos hc_tr hNr_r).trans_le (hTr_A k))
      (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde n k))
      (fun k ↦ (mul_pos hc_tr hNt_r).trans_le (hTr_At k)) hM_pos hMv
    rw [mul_assoc] at h2
    have hCr := empiricalSpectral_cr_le hc_dim hc_rt hC_op hNr_pos hM_lo hNt_le hOp_A hOp_At
    exact h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (div_le_div_of_nonneg_right hCr hMv.le)) (by norm_num))
  have hEv_nu_tight : ∀ᶠ n in atTop,
      (ν n (ω n) : Measure ℝ).real (Set.Ici M_val) ≤ 2 * ((B_Cr + 1) / M_val) := by
    let qM : {q : ℚ // q < 0} := ⟨-(M_nat : ℚ), by
      have : (0 : ℚ) < (M_nat : ℚ) := by positivity
      linarith⟩
    have hqM_val : (qM.1 : ℝ) = -M_val := by simp [qM, M_val]
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hω qM)) (1 / M_val ^ 2) (by positivity)
    filter_upwards [eventually_ge_atTop N₁, hEv_reg] with n hn ⟨hNr_pos, hNt_pos, hM_pos, hM_lo,
        hNt_le, hOp_A, hOp_At, hTr_A, hTr_At⟩
    have hNr_r : (0 : ℝ) < N_r n := Nat.cast_pos.mpr hNr_pos
    have hNt_r : (0 : ℝ) < N_t n := Nat.cast_pos.mpr hNt_pos
    have h1 := prob_Ici_le_two_mul_one_sub_stieltjes (ν n (ω n))
      (empiricalSpectralNu_ae_nonneg A Atilde n (ω n)) hMv
    have hdiff := hN₁ n hn
    rw [Real.dist_eq, sub_zero, hqM_val] at hdiff
    have h2 := one_sub_mul_inv_card_trace_thetaReceive_le
      (fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A n k))
      (fun k ↦ (mul_pos hc_tr hNr_r).trans_le (hTr_A k))
      (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde n k))
      (fun k ↦ (mul_pos hc_tr hNt_r).trans_le (hTr_At k)) hM_pos hMv
    rw [mul_assoc, hFbar_st n (-M_val) (neg_lt_zero.mpr hMv)] at h2
    have hCr := empiricalSpectral_cr_le hc_dim hc_rt hC_op hNr_pos hM_lo hNt_le hOp_A hOp_At
    have hstep : 1 - M_val * ∫ x, (x - (-M_val))⁻¹ ∂(ν n (ω n) : Measure ℝ) ≤
        (B_Cr + 1) / M_val := by
      have hMdiff : M_val * ((∫ x, (x - (-M_val))⁻¹ ∂(Fbar n : Measure ℝ)) -
            (∫ x, (x - (-M_val))⁻¹ ∂(ν n (ω n) : Measure ℝ))) ≤ 1 / M_val := by
        have h3 : (∫ x, (x - (-M_val))⁻¹ ∂(Fbar n : Measure ℝ)) -
              (∫ x, (x - (-M_val))⁻¹ ∂(ν n (ω n) : Measure ℝ)) ≤ 1 / M_val ^ 2 := by
          linarith [(abs_le.mp hdiff.le).1]
        calc M_val * _ ≤ M_val * (1 / M_val ^ 2) := mul_le_mul_of_nonneg_left h3 hMv.le
          _ = 1 / M_val := by rw [sq, one_div, mul_inv, mul_comm M_val⁻¹, ← mul_assoc,
              mul_inv_cancel₀ hMv.ne', one_mul, one_div]
      have h2' := h2.trans (div_le_div_of_nonneg_right hCr hMv.le)
      linarith [show (B_Cr + 1) / M_val = B_Cr / M_val + 1 / M_val by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left hstep (by norm_num))
  obtain ⟨N₂, hN₂⟩ :=
    (Metric.tendsto_atTop.mp (empiricalSpectral_compact_tendsto N_r N_t L M A Atilde Fbar
      hFbar_supp ω hω h)) (ε / 2) (by positivity)
  have hEv_all : ∀ᶠ n in atTop,
      |(∫ x, f x ∂(ν n (ω n) : Measure ℝ)) - (∫ x, f x ∂(Fbar n : Measure ℝ))| < ε := by
    filter_upwards [eventually_ge_atTop N₂, hEv_Fbar_tight, hEv_nu_tight] with n hn hF_t hnu_t
    have hh_n := hN₂ n hn
    rw [Real.dist_eq, sub_zero] at hh_n
    have ht1 : |∫ x, f x ∂(ν n (ω n) : Measure ℝ) -
          ∫ x, h (compactifyReal x) ∂(ν n (ω n) : Measure ℝ)| ≤
        4 * ‖f‖ * ((B_Cr + 1) / M_val) :=
      ((empiricalSpectral_tail_err f M_val hMv (ν n (ω n))
        (empiricalSpectralNu_ae_nonneg A Atilde n (ω n))).trans
        (mul_le_mul_of_nonneg_left hnu_t (by positivity))).trans_eq (by ring)
    have ht2 : |∫ x, f x ∂(Fbar n : Measure ℝ) -
          ∫ x, h (compactifyReal x) ∂(Fbar n : Measure ℝ)| ≤
        4 * ‖f‖ * (B_Cr / M_val) :=
      ((empiricalSpectral_tail_err f M_val hMv (Fbar n) (hFbar_supp n)).trans
        (mul_le_mul_of_nonneg_left hF_t (by positivity))).trans_eq (by ring)
    have hM_bound : 4 * ‖f‖ * ((B_Cr + 1) / M_val) ≤ ε / 4 := by
      have hM_ge : 16 * (B_Cr + 1) * (‖f‖ + 1) / ε ≤ M_val := by
        dsimp only [M_val, M_nat]; push_cast
        linarith [Nat.le_ceil (16 * (B_Cr + 1) * (‖f‖ + 1) / ε)]
      have h1 : 16 * (B_Cr + 1) * (‖f‖ + 1) ≤ M_val * ε := (div_le_iff₀ hε).mp hM_ge
      have h2 : 4 * ‖f‖ * (B_Cr + 1) ≤ (ε / 4) * M_val := by
        have hfn : 0 ≤ ‖f‖ := norm_nonneg f
        nlinarith
      rw [← mul_div_assoc, div_le_iff₀ hMv]; linarith
    have hF_bound : 4 * ‖f‖ * (B_Cr / M_val) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hMv.le)
        (by positivity)).trans hM_bound
    set a := ∫ x, f x ∂(ν n (ω n) : Measure ℝ)
    set b := ∫ x, h (compactifyReal x) ∂(ν n (ω n) : Measure ℝ)
    set c := ∫ x, h (compactifyReal x) ∂(Fbar n : Measure ℝ)
    set d := ∫ x, f x ∂(Fbar n : Measure ℝ)
    calc |a - d| = |(a - b) + (b - c) - (d - c)| := by congr 1; ring
      _ ≤ |(a - b) + (b - c)| + |d - c| := abs_sub _ _
      _ ≤ |a - b| + |b - c| + |d - c| := by gcongr; exact abs_add_le _ _
      _ < ε / 4 + ε / 2 + ε / 4 :=
          add_lt_add_of_lt_of_le
            (add_lt_add_of_le_of_lt (ht1.trans hM_bound) hh_n) (ht2.trans hF_bound)
      _ = ε := by ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv_all
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hNn := hN n hn
  dsimp only [ν, empiricalSpectralNu] at hNn
  exact hNn

/-- **Remark 2 (existence of the deterministic-equivalent ESD and almost-sure weak convergence)**:
on `μ_all = Measure.infinitePi (fun n ↦ stochGaussianMeasure (L n) (M n))`,
assuming `IsResolventAsymptoticRegime`, `Summable (fun n ↦ (N_r n : ℝ)⁻¹ ^ 2)`, and per-index
positivity of dimensions and covariance traces, there exists a sequence of probability measures
`Fbar : ℕ → ProbabilityMeasure ℝ` supported on `[0, ∞)` whose Stieltjes transforms match
`(N_r n)⁻¹ Re Tr Θ_n(z)` for all `z < 0`, such that almost surely for every bounded continuous
function `f`, `∫ f dF^{Z_n Z_nᴴ} - ∫ f dFbar_n → 0`. -/
theorem tendsto_stieltjes_empiricalSpectralMeasure_ae {K : ℕ} [NeZero K]
    (N_r N_t : ℕ → ℕ) [∀ n, NeZero (N_r n)] (L M : ℕ → Fin K → ℕ)
    (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ)
    (hreg : IsResolventAsymptoticRegime N_r N_t L M A Atilde)
    (hsum : Summable fun n ↦ ((N_r n : ℝ)⁻¹) ^ 2)
    (hNt : ∀ n, 0 < N_t n) (hL : ∀ n k, 0 < L n k) (hM : ∀ n k, 0 < M n k)
    (hAtr : ∀ n k, 0 < (A n k * (A n k)ᴴ).trace.re)
    (hAtildetr : ∀ n k, 0 < ((Atilde n k)ᴴ * Atilde n k).trace.re) :
    ∃ Fbar : ℕ → ProbabilityMeasure ℝ,
      (∀ n, ∀ᵐ x ∂(Fbar n : Measure ℝ), 0 ≤ x) ∧
      (∀ n, ∀ z < 0,
        (N_r n : ℝ)⁻¹ * (thetaReceive (fun k ↦ A n k * (A n k)ᴴ) z
          (resolventDeltaTilde (fun k ↦ A n k * (A n k)ᴴ)
            (fun k ↦ (Atilde n k)ᴴ * Atilde n k) (M n) z)).trace.re =
          ∫ x, (x - z)⁻¹ ∂(Fbar n : Measure ℝ)) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun n ↦ stochGaussianMeasure (L n) (M n)),
        ∀ f : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun n ↦
            (∫ x, f x ∂(((sumFactorMatrix (A n) (ω n) (Atilde n) *
              (sumFactorMatrix (A n) (ω n) (Atilde n))ᴴ).spectralMeasure
              (Matrix.posSemidef_self_mul_conjTranspose
                (sumFactorMatrix (A n) (ω n) (Atilde n))).isHermitian : Measure ℝ))) -
            (∫ x, f x ∂(Fbar n : Measure ℝ))) atTop (𝓝 0) := by
  choose Fbar hFbar_supp hFbar_st using fun n ↦
    exists_detEquiv_stieltjes_measure (L n) (M n) (A n) (Atilde n)
      (hNt n) (hL n) (hM n) (hAtr n) (hAtildetr n)
  exact ⟨Fbar, hFbar_supp, hFbar_st,
    tendsto_stieltjes_empiricalSpectralMeasure_ae_of_Fbar N_r N_t L M A Atilde
      hreg hsum Fbar hFbar_supp hFbar_st⟩

/-! ### 4. Non-Degenerate `K = 2` Joint-Hypothesis Witness -/

private def rectEmbed (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

private lemma rectEmbed_mul_conjTranspose (m : ℕ) :
    rectEmbed m * (rectEmbed m)ᴴ = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rectEmbed, Matrix.of_apply,
    Matrix.one_apply]
  let j₀ : Fin (2 * m) := ⟨i.1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · by_cases h : i = i'
    · subst h; simp [j₀]
    · have hne : i'.1 ≠ i.1 := fun heq ↦ h (Fin.ext heq.symm)
      simp [j₀, h, hne]
  · intro j _ hj
    have hne : i.1 ≠ j.1 := fun heq ↦ hj (Fin.ext heq.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j₀) h

/-- Unconditional non-degenerate `K = 2` joint-hypothesis witness for Remark 2
(`tendsto_stieltjes_empiricalSpectralMeasure_ae`), with distinct block dimensions
`L n = ![n + 1, 2 * (n + 1)]`, `M n = ![n + 1, 2 * (n + 1)]`, and distinct receive/transmit
covariance blocks satisfying `IsResolventAsymptoticRegime`,
`Summable (fun n ↦ (N_r n : ℝ)⁻¹ ^ 2)`, and all per-index positivity hypotheses. -/
theorem exists_nondegenerate_resolventSpectral_witness :
    ∃ (N_r N_t : ℕ → ℕ) (L M : ℕ → Fin 2 → ℕ)
      (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
      (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ),
      (∀ n, 0 < N_r n) ∧
      (∀ n, 0 < N_t n) ∧
      (∀ n k, 0 < L n k) ∧
      (∀ n k, 0 < M n k) ∧
      (∀ n, L n 0 ≠ L n 1) ∧
      (∀ n, M n 0 ≠ M n 1) ∧
      (∀ n k, 0 < (A n k * (A n k)ᴴ).trace.re) ∧
      (∀ n k, 0 < ((Atilde n k)ᴴ * Atilde n k).trace.re) ∧
      (∀ n, A n 0 * (A n 0)ᴴ ≠ A n 1 * (A n 1)ᴴ) ∧
      IsResolventAsymptoticRegime N_r N_t L M A Atilde ∧
      Summable (fun n ↦ ((N_r n : ℝ)⁻¹) ^ 2) := by
  let N_r : ℕ → ℕ := fun n ↦ n + 1
  let N_t : ℕ → ℕ := fun n ↦ n + 1
  let L : ℕ → Fin 2 → ℕ := fun n k ↦ match k with
    | ⟨0, _⟩ => n + 1
    | ⟨1, _⟩ => 2 * (n + 1)
  let M : ℕ → Fin 2 → ℕ := fun n k ↦ match k with
    | ⟨0, _⟩ => n + 1
    | ⟨1, _⟩ => 2 * (n + 1)
  let A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ := fun n k ↦ match k with
    | ⟨0, _⟩ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    | ⟨1, _⟩ => (2 : ℂ) • rectEmbed (n + 1)
  let Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ := fun n k ↦ match k with
    | ⟨0, _⟩ => (2 : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    | ⟨1, _⟩ => (3 : ℂ) • (rectEmbed (n + 1))ᴴ
  have hΩ0 : ∀ n, A n 0 * (A n 0)ᴴ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := fun n ↦ by
    change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * 1ᴴ = 1
    simp
  have hΩ1 : ∀ n, A n 1 * (A n 1)ᴴ = (4 : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
    fun n ↦ by
      change ((2 : ℂ) • rectEmbed (n + 1)) * ((2 : ℂ) • rectEmbed (n + 1))ᴴ = (4 : ℂ) • 1
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        rectEmbed_mul_conjTranspose]
      norm_num
  have hΩt0 : ∀ n, (Atilde n 0)ᴴ * Atilde n 0 =
      (4 : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := fun n ↦ by
    change ((2 : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))ᴴ *
        ((2 : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) = (4 : ℂ) • 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.one_mul]
    norm_num
  have hΩt1 : ∀ n, (Atilde n 1)ᴴ * Atilde n 1 =
      (9 : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := fun n ↦ by
    change ((3 : ℂ) • (rectEmbed (n + 1))ᴴ)ᴴ * ((3 : ℂ) • (rectEmbed (n + 1))ᴴ) = (9 : ℂ) • 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, rectEmbed_mul_conjTranspose]
    norm_num
  have htr_smul : ∀ (n : ℕ) (c : ℝ),
      (((c : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))).trace.re =
        c * ((n + 1 : ℕ) : ℝ) := fun n c ↦ by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
  have htr_A0 : ∀ n, (A n 0 * (A n 0)ᴴ).trace.re = ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [hΩ0 n, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have htr_A1 : ∀ n, (A n 1 * (A n 1)ᴴ).trace.re = 4 * ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [hΩ1 n]
    simpa only [Complex.ofReal_ofNat] using htr_smul n 4
  have htr_At0 : ∀ n, ((Atilde n 0)ᴴ * Atilde n 0).trace.re = 4 * ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [hΩt0 n]
    simpa only [Complex.ofReal_ofNat] using htr_smul n 4
  have htr_At1 : ∀ n, ((Atilde n 1)ᴴ * Atilde n 1).trace.re = 9 * ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [hΩt1 n]
    simpa only [Complex.ofReal_ofNat] using htr_smul n 9
  refine ⟨N_r, N_t, L, M, A, Atilde,
    fun n ↦ Nat.succ_pos n,
    fun n ↦ Nat.succ_pos n,
    fun n k ↦ by fin_cases k <;> dsimp only [L] <;> omega,
    fun n k ↦ by fin_cases k <;> dsimp only [M] <;> omega,
    fun n ↦ by dsimp only [L]; omega,
    fun n ↦ by dsimp only [M]; omega,
    fun n k ↦ by
      fin_cases k
      · rw [htr_A0 n]; positivity
      · rw [htr_A1 n]; positivity,
    fun n k ↦ by
      fin_cases k
      · rw [htr_At0 n]; positivity
      · rw [htr_At1 n]; positivity,
    fun n heq ↦ by
      rw [hΩ0 n, hΩ1 n] at heq
      have h00 := congrFun (congrFun heq ⟨0, Nat.succ_pos n⟩) ⟨0, Nat.succ_pos n⟩
      simp at h00,
    ?_, ?_⟩
  · rw [isResolventAsymptoticRegime_iff]
    have hL_ratio : ∀ (n : ℕ) (k : Fin 2),
        (L n k : ℝ) / (N_r n : ℝ) = if k = 0 then 1 else 2 := fun n k ↦ by
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      fin_cases k
      · change ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1
        exact div_self hn
      · change ((2 * (n + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 2
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hn]
    have hM_ratio : ∀ (n : ℕ) (k : Fin 2),
        (M n k : ℝ) / (N_r n : ℝ) = if k = 0 then 1 else 2 := hL_ratio
    have hrt_ratio : ∀ n : ℕ, (N_r n : ℝ) / (N_t n : ℝ) = 1 := fun n ↦
      div_self (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)
    refine ⟨tendsto_add_atTop_nat 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp_rw [hL_ratio, hM_ratio, min_self]
      rw [liminf_const]
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ by
        fin_cases k <;> simp
    · simp_rw [hL_ratio, hM_ratio, max_self]
      rw [limsup_const]
      exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ by
        fin_cases k <;> simp
    · simp_rw [hrt_ratio]
      rw [liminf_const]
      simp
    · simp_rw [hrt_ratio]
      rw [limsup_const]
      simp
    · refine lt_of_le_of_lt
        (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_))
        (ENNReal.ofReal_lt_top (r := 9))
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      have h1_le : ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
      fin_cases k
      · refine max_le (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
        · rw [hΩ0 n]; linarith
        · rw [hΩt0 n, norm_smul, Complex.norm_ofNat]; linarith
      · refine max_le (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
        · rw [hΩ1 n, norm_smul, Complex.norm_ofNat]; linarith
        · rw [hΩt1 n, norm_smul, Complex.norm_ofNat]; linarith
    · have htr_r : ∀ (n : ℕ) (k : Fin 2),
          (A n k * (A n k)ᴴ).trace.re / (N_r n : ℝ) = if k = 0 then 1 else 4 := fun n k ↦ by
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        fin_cases k
        · change (A n 0 * (A n 0)ᴴ).trace.re / ((n + 1 : ℕ) : ℝ) = 1
          rw [htr_A0 n]; exact div_self hn
        · change (A n 1 * (A n 1)ᴴ).trace.re / ((n + 1 : ℕ) : ℝ) = 4
          rw [htr_A1 n]; exact mul_div_cancel_right₀ 4 hn
      have htr_t : ∀ (n : ℕ) (k : Fin 2),
          ((Atilde n k)ᴴ * Atilde n k).trace.re / (N_t n : ℝ) = if k = 0 then 4 else 9 :=
        fun n k ↦ by
          have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          fin_cases k
          · change ((Atilde n 0)ᴴ * Atilde n 0).trace.re / ((n + 1 : ℕ) : ℝ) = 4
            rw [htr_At0 n]; exact mul_div_cancel_right₀ 4 hn
          · change ((Atilde n 1)ᴴ * Atilde n 1).trace.re / ((n + 1 : ℕ) : ℝ) = 9
            rw [htr_At1 n]; exact mul_div_cancel_right₀ 9 hn
      simp_rw [htr_r, htr_t]
      rw [liminf_const]
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ by
        fin_cases k <;> simp
  · have h0 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    refine ((summable_nat_add_iff 1).mpr h0).congr fun n ↦ ?_
    simp [N_r, one_div, inv_pow]

end

end Papers.arxiv_2607_17877

end
