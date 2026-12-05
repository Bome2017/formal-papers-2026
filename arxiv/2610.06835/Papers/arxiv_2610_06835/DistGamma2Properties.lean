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

public import Papers.arxiv_2610_06835.DistGamma2

/-!
# Properties of the Distributional Filtered $\gamma_2$ Norm

This module formalizes the remaining results of Section 4.1, Appendix C.1, and Appendix D.1 of
arXiv:2610.06835:
- `equiv_avg_gamma2_real`: real-valuedness of all matrix and vector witnesses in
  `prop:equiv-avg-gamma2` when `B` and `{Z_i}` are real-valued.
- `avggamma2_properties` (`prop:avggamma2-properties`, items i–vi): triangle inequality,
  scalability, Hadamard product bounds, trace-norm lower and upper bounds, and support
  restriction.
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix ComplexOrder Cslib.Quantum
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### Trace-norm, probability simplex, and `filteredGamma2` helpers -/

section TraceNormAndSimplexHelpers

variable {Dom κ : Type*} [Fintype Dom] [DecidableEq Dom]

lemma traceNorm_matConj (A : Matrix Dom Dom ℂ) : (matConj A).traceNorm = A.traceNorm := by
  have hle : ∀ M : Matrix Dom Dom ℂ, (matConj M).traceNorm ≤ M.traceNorm := fun M => by
    rw [traceNorm_eq_sSup_hsInner (matConj M), traceNorm_eq_sSup_hsInner M]
    refine csSup_le ⟨0, 0, by simp, by simp [hsInner_def]⟩ ?_
    rintro v ⟨Γ, hΓ, rfl⟩
    have hEq : ‖hsInner Γ (matConj M)‖ = ‖hsInner (matConj Γ) M‖ := by
      have hstar : hsInner Γ (matConj M) = star (hsInner (matConj Γ) M) := by
        rw [hsInner_eq_sum, hsInner_eq_sum, star_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_sum]
        refine Finset.sum_congr rfl fun y _ => by
          simp [matConj_apply, star_mul']
      rw [hstar, norm_star]
    rw [hEq]
    have hbdd : BddAbove {w : ℝ | ∃ Δ : Matrix Dom Dom ℂ, opNorm Δ ≤ 1 ∧ w = ‖hsInner Δ M‖} := by
      refine ⟨M.traceNorm, ?_⟩
      rintro w ⟨Δ, hΔ, rfl⟩
      exact (norm_hsInner_le_opNorm_mul_traceNorm Δ M).trans
        (by simpa using mul_le_mul_of_nonneg_right hΔ M.traceNorm_nonneg)
    exact le_csSup hbdd ⟨matConj Γ, by rwa [opNorm_matConj], rfl⟩
  exact le_antisymm (hle A) (by simpa [matConj_matConj] using hle (matConj A))

lemma traceNorm_add_le (A B : Matrix Dom Dom ℂ) :
    (A + B).traceNorm ≤ A.traceNorm + B.traceNorm := by
  rw [traceNorm_eq_sSup_hsInner (A + B)]
  refine csSup_le ⟨0, 0, by simp, by simp [hsInner_def]⟩ ?_
  rintro v ⟨Γ, hΓ, rfl⟩
  have hadd : hsInner Γ (A + B) = hsInner Γ A + hsInner Γ B := by
    simp only [hsInner_def, Matrix.mul_add, Matrix.trace_add]
  rw [hadd]
  calc ‖hsInner Γ A + hsInner Γ B‖
      ≤ ‖hsInner Γ A‖ + ‖hsInner Γ B‖ := norm_add_le _ _
    _ ≤ opNorm Γ * A.traceNorm + opNorm Γ * B.traceNorm :=
        add_le_add (norm_hsInner_le_opNorm_mul_traceNorm Γ A)
          (norm_hsInner_le_opNorm_mul_traceNorm Γ B)
    _ ≤ 1 * A.traceNorm + 1 * B.traceNorm :=
        add_le_add (mul_le_mul_of_nonneg_right hΓ A.traceNorm_nonneg)
          (mul_le_mul_of_nonneg_right hΓ B.traceNorm_nonneg)
    _ = A.traceNorm + B.traceNorm := by simp

lemma traceNorm_smul (c : ℂ) (A : Matrix Dom Dom ℂ) :
    (c • A).traceNorm = ‖c‖ * A.traceNorm := by
  rw [traceNorm_eq_sSup_hsInner (c • A), traceNorm_eq_sSup_hsInner A]
  have hbddA : BddAbove {w : ℝ | ∃ Γ : Matrix Dom Dom ℂ, opNorm Γ ≤ 1 ∧ w = ‖hsInner Γ A‖} := by
    refine ⟨A.traceNorm, ?_⟩
    rintro w ⟨Γ, hΓ, rfl⟩
    exact (norm_hsInner_le_opNorm_mul_traceNorm Γ A).trans
      (by simpa using mul_le_mul_of_nonneg_right hΓ A.traceNorm_nonneg)
  have hbddC : BddAbove {w : ℝ | ∃ Γ : Matrix Dom Dom ℂ,
      opNorm Γ ≤ 1 ∧ w = ‖hsInner Γ (c • A)‖} := by
    refine ⟨‖c‖ * A.traceNorm, ?_⟩
    rintro w ⟨Γ, hΓ, rfl⟩
    have hs : hsInner Γ (c • A) = c * hsInner Γ A := by
      simp only [hsInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hs, norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_hsInner_le_opNorm_mul_traceNorm Γ A).trans
        (by simpa using mul_le_mul_of_nonneg_right hΓ A.traceNorm_nonneg))
      (norm_nonneg c)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, by simp, by simp [hsInner_def]⟩ ?_
    rintro v ⟨Γ, hΓ, rfl⟩
    have hs : hsInner Γ (c • A) = c * hsInner Γ A := by
      simp only [hsInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hs, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_csSup hbddA ⟨Γ, hΓ, rfl⟩) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      simp only [norm_zero, zero_mul]
      exact le_csSup_of_le hbddC ⟨0, by simp, by simp [hsInner_def]⟩ (le_refl 0)
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [mul_comm, ← le_div_iff₀ hcpos]
      refine csSup_le ⟨0, 0, by simp, by simp [hsInner_def]⟩ ?_
      rintro v ⟨Γ, hΓ, rfl⟩
      rw [le_div_iff₀ hcpos, mul_comm]
      have hs : hsInner Γ (c • A) = c * hsInner Γ A := by
        simp only [hsInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hle := le_csSup hbddC ⟨Γ, hΓ, rfl⟩
      rwa [hs, norm_mul] at hle

omit [DecidableEq Dom] in
/-- The probability simplex `{μ : Dom → ℝ | IsProbDist μ}` is compact. -/
lemma isCompact_probDist : IsCompact {μ : Dom → ℝ | IsProbDist μ} := by
  have hbox : IsCompact (Set.univ.pi fun _ : Dom => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : {μ : Dom → ℝ | IsProbDist μ} ⊆ Set.univ.pi fun _ : Dom => Set.Icc (0 : ℝ) 1 := by
    intro μ hμ x _
    refine ⟨hμ.1 x, ?_⟩
    have hle : μ x ≤ ∑ y : Dom, μ y :=
      Finset.single_le_sum (fun y _ => hμ.1 y) (Finset.mem_univ x)
    linarith [hμ.2]
  have hclosed : IsClosed {μ : Dom → ℝ | IsProbDist μ} := by
    have h1 : IsClosed {μ : Dom → ℝ | ∀ x : Dom, 0 ≤ μ x} := by
      have : {μ : Dom → ℝ | ∀ x : Dom, 0 ≤ μ x} = ⋂ x : Dom, {μ : Dom → ℝ | 0 ≤ μ x} := by
        ext μ; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {μ : Dom → ℝ | ∑ x : Dom, μ x = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

omit [DecidableEq Dom] in
/-- The probability simplex `{μ : Dom → ℝ | IsProbDist μ}` is convex. -/
lemma convex_probDist : Convex ℝ {μ : Dom → ℝ | IsProbDist μ} := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  refine ⟨fun x => add_nonneg (mul_nonneg ha (hμ₁.1 x)) (mul_nonneg hb (hμ₂.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hμ₁.2, hμ₂.2, mul_one, hab]

omit [Fintype Dom] [DecidableEq Dom] in
/-- `μ ↦ distProj μ` is continuous on `Dom → ℝ`. -/
lemma continuous_distProj : Continuous (distProj : (Dom → ℝ) → Matrix Dom Dom ℂ) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  have hx : Continuous (fun μ : Dom → ℝ => ((Real.sqrt (μ x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_apply x))
  have hy : Continuous (fun μ : Dom → ℝ => ((Real.sqrt (μ y) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_apply y))
  exact hx.mul hy

lemma filteredGamma2_bddAbove {B : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hcov : FiltersCover B Z) :
    BddAbove {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ,
      (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = opNorm (Γ ⊙ B)} := by
  let M : ℝ := ∑ x : Dom, ∑ y : Dom,
    if h : B x y ≠ 0 then ‖B x y‖ / ‖Z (hcov x y h).choose x y‖ else 0
  refine ⟨M, ?_⟩
  rintro v ⟨Γ, hΓ, rfl⟩
  calc opNorm (Γ ⊙ B)
      ≤ ∑ x : Dom, ∑ y : Dom, ‖(Γ ⊙ B) x y‖ := opNorm_le_sum_abs (Γ ⊙ B)
    _ ≤ M := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
        rw [Matrix.hadamard_apply, norm_mul]
        split_ifs with h
        · let i := (hcov x y h).choose
          have hi : Z i x y ≠ 0 := (hcov x y h).choose_spec
          have hpos : 0 < ‖Z i x y‖ := norm_pos_iff.mpr hi
          have hΓ_entry : ‖Γ x y‖ * ‖Z i x y‖ ≤ 1 := by
            rw [← norm_mul, ← Matrix.hadamard_apply]
            exact (opNorm_entry_le (Γ ⊙ Z i) x y).trans (hΓ i)
          rw [le_div_iff₀ hpos]
          calc ‖Γ x y‖ * ‖B x y‖ * ‖Z i x y‖
              = (‖Γ x y‖ * ‖Z i x y‖) * ‖B x y‖ := by ring
            _ ≤ 1 * ‖B x y‖ := mul_le_mul_of_nonneg_right hΓ_entry (norm_nonneg _)
            _ = ‖B x y‖ := one_mul _
        · push Not at h
          simp [h]

lemma filteredGamma2_nonneg {B : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hcov : FiltersCover B Z) : 0 ≤ filteredGamma2 B Z :=
  le_csSup_of_le (filteredGamma2_bddAbove hcov) ⟨0, fun _ => by simp, rfl⟩ (opNorm_nonneg _)

lemma filteredGamma2_matConj {B : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hZ_real : ∀ i : κ, IsRealMatrix (Z i)) (hcov : FiltersCover B Z) :
    filteredGamma2 (matConj B) Z = filteredGamma2 B Z := by
  have hcov' : FiltersCover (matConj B) Z := fun x y h =>
    hcov x y (by simpa [matConj_apply] using h)
  have hle : ∀ (M : Matrix Dom Dom ℂ), FiltersCover M Z →
      filteredGamma2 (matConj M) Z ≤ filteredGamma2 M Z := fun M hM => by
    refine csSup_le ⟨0, 0, fun _ => by simp, by simp⟩ ?_
    rintro v ⟨Γ, hΓ, rfl⟩
    have h1 : opNorm (Γ ⊙ matConj M) = opNorm (matConj Γ ⊙ M) := by
      rw [← opNorm_matConj, matConj_hadamard, matConj_matConj]
    have hfeas : ∀ i : κ, opNorm (matConj Γ ⊙ Z i) ≤ 1 := fun i => by
      have hZeq : matConj Γ ⊙ Z i = matConj (Γ ⊙ Z i) := by
        rw [matConj_hadamard, matConj_eq_self_of_isReal (hZ_real i)]
      rw [hZeq, opNorm_matConj]
      exact hΓ i
    rw [h1]
    exact le_csSup (filteredGamma2_bddAbove hM) ⟨matConj Γ, hfeas, rfl⟩
  exact le_antisymm (hle B hcov) (by simpa [matConj_matConj] using hle (matConj B) hcov')

/-- Multi-filter Schur multiplier bound: if `A x y = ∑ i, Z i x y * ⟨u i x, v i y⟩` with
`∑ i, ‖u i x‖² ≤ a²` and `∑ i, ‖v i y‖² ≤ b²`, then for every `Γ` with `∀ i, opNorm (Γ ⊙ Z i) ≤ 1`,
`opNorm (Γ ⊙ A) ≤ a * b`. -/
lemma opNorm_hadamard_le_of_filtered_vec_factor {d : Type*} [Fintype κ] [Fintype d]
    (A Γ : Matrix Dom Dom ℂ) (Z : κ → Matrix Dom Dom ℂ)
    (u v : κ → Dom → EuclideanSpace ℂ d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ x : Dom, ∑ i : κ, ‖u i x‖ ^ 2 ≤ a ^ 2)
    (hv : ∀ y : Dom, ∑ i : κ, ‖v i y‖ ^ 2 ≤ b ^ 2)
    (hA : ∀ x y : Dom, A x y = ∑ i : κ, Z i x y * inner ℂ (u i x) (v i y))
    (hΓ : ∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) :
    opNorm (Γ ⊙ A) ≤ a * b := by
  rw [opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ha hb) fun η => ?_
  change ‖(Matrix.toEuclideanLin (Γ ⊙ A)) η‖ ≤ a * b * ‖η‖
  by_cases hres : (Matrix.toEuclideanLin (Γ ⊙ A)) η = 0
  · rw [hres, norm_zero]
    exact mul_nonneg (mul_nonneg ha hb) (norm_nonneg η)
  · let w := (Matrix.toEuclideanLin (Γ ⊙ A)) η
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hres
    let ξ : EuclideanSpace ℂ Dom := (‖w‖⁻¹ : ℝ) • w
    have hξ_norm : ‖ξ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        inv_mul_cancel₀ (ne_of_gt hw_pos)]
    have hw_eq : ‖w‖ = ‖inner ℂ ξ w‖ := by
      have h1 : inner ℂ ξ w = ((‖w‖ : ℝ) : ℂ) := by
        simp only [ξ, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), sq]
        have hw0 : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw_pos)
        rw [Complex.ofReal_inv]; field_simp [hw0]; rfl
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hw_pos)]
    change ‖w‖ ≤ a * b * ‖η‖
    rw [hw_eq]
    let ξik : κ × d → EuclideanSpace ℂ Dom := fun p =>
      (EuclideanSpace.equiv Dom ℂ).symm fun x => ξ.ofLp x * (u p.1 x).ofLp p.2
    let ηik : κ × d → EuclideanSpace ℂ Dom := fun p =>
      (EuclideanSpace.equiv Dom ℂ).symm fun y => (v p.1 y).ofLp p.2 * η.ofLp y
    have hexpand : inner ℂ ξ w =
        ∑ p : κ × d, inner ℂ (ξik p) ((Matrix.toEuclideanLin (Γ ⊙ Z p.1)) (ηik p)) := by
      rw [inner_eq_star_dotProduct_left]
      simp_rw [inner_eq_star_dotProduct_left]
      change ∑ x : Dom, star (ξ.ofLp x) * (∑ y : Dom, (Γ x y * A x y) * η.ofLp y) =
        ∑ p : κ × d, ∑ x : Dom, star (ξ.ofLp x * (u p.1 x).ofLp p.2) *
          (∑ y : Dom, (Γ x y * Z p.1 x y) * ((v p.1 y).ofLp p.2 * η.ofLp y))
      simp_rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type, hA x y]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_eq_star_dotProduct_left, dotProduct]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.star_apply, star_mul']; ring
    have hnorm_ξ : ∑ p : κ × d, ‖ξik p‖ ^ 2 ≤ a ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      calc ∑ x : Dom, ∑ p : κ × d, ‖(ξik p).ofLp x‖ ^ 2
          = ∑ x : Dom, ‖ξ.ofLp x‖ ^ 2 * ∑ i : κ, ‖u i x‖ ^ 2 :=
            Finset.sum_congr rfl fun x _ => by
              rw [Fintype.sum_prod_type, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by
                change ‖ξ.ofLp x * (u i x).ofLp k‖ ^ 2 = _
                rw [norm_mul, mul_pow]
        _ ≤ ∑ x : Dom, ‖ξ.ofLp x‖ ^ 2 * a ^ 2 := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hu x) (sq_nonneg _)
        _ = (∑ x : Dom, ‖ξ.ofLp x‖ ^ 2) * a ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = a ^ 2 := by rw [← EuclideanSpace.norm_sq_eq, hξ_norm, one_pow, one_mul]
    have hnorm_η : ∑ p : κ × d, ‖ηik p‖ ^ 2 ≤ b ^ 2 * ‖η‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      calc ∑ y : Dom, ∑ p : κ × d, ‖(ηik p).ofLp y‖ ^ 2
          = ∑ y : Dom, (∑ i : κ, ‖v i y‖ ^ 2) * ‖η.ofLp y‖ ^ 2 :=
            Finset.sum_congr rfl fun y _ => by
              rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by
                change ‖(v i y).ofLp k * η.ofLp y‖ ^ 2 = _
                rw [norm_mul, mul_pow]
        _ ≤ ∑ y : Dom, b ^ 2 * ‖η.ofLp y‖ ^ 2 := Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_right (hv y) (sq_nonneg _)
        _ = b ^ 2 * ∑ y : Dom, ‖η.ofLp y‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    have hcs : (∑ p : κ × d, ‖ξik p‖ * ‖ηik p‖) ≤ a * b * ‖η‖ := by
      have hsq : (∑ p : κ × d, ‖ξik p‖ * ‖ηik p‖) ^ 2 ≤ (a * b * ‖η‖) ^ 2 := by
        calc (∑ p : κ × d, ‖ξik p‖ * ‖ηik p‖) ^ 2
            ≤ (∑ p : κ × d, ‖ξik p‖ ^ 2) * (∑ p : κ × d, ‖ηik p‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ ≤ a ^ 2 * (b ^ 2 * ‖η‖ ^ 2) :=
              mul_le_mul hnorm_ξ hnorm_η (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg a)
          _ = (a * b * ‖η‖) ^ 2 := by ring
      nlinarith [Finset.sum_nonneg (fun p (_ : p ∈ Finset.univ) =>
        mul_nonneg (norm_nonneg (ξik p)) (norm_nonneg (ηik p))),
        mul_nonneg (mul_nonneg ha hb) (norm_nonneg η)]
    rw [hexpand]
    calc ‖∑ p : κ × d, inner ℂ (ξik p) ((Matrix.toEuclideanLin (Γ ⊙ Z p.1)) (ηik p))‖
        ≤ ∑ p : κ × d, ‖inner ℂ (ξik p) ((Matrix.toEuclideanLin (Γ ⊙ Z p.1)) (ηik p))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p : κ × d, ‖ξik p‖ * ‖(Matrix.toEuclideanLin (Γ ⊙ Z p.1)) (ηik p)‖ :=
          Finset.sum_le_sum fun p _ => norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ∑ p : κ × d, ‖ξik p‖ * (opNorm (Γ ⊙ Z p.1) * ‖ηik p‖) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm
              (Matrix.toEuclideanLin (Γ ⊙ Z p.1)).toContinuousLinearMap (ηik p))
            (norm_nonneg _)
      _ ≤ ∑ p : κ × d, ‖ξik p‖ * (1 * ‖ηik p‖) := Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hΓ p.1) (norm_nonneg _)) (norm_nonneg _)
      _ = ∑ p : κ × d, ‖ξik p‖ * ‖ηik p‖ := by simp
      _ ≤ a * b * ‖η‖ := hcs

end TraceNormAndSimplexHelpers

/-! ### Real-valuedness in `prop:equiv-avg-gamma2` -/

section EquivAvgGamma2Real

variable {Dom κ : Type*} [Fintype Dom] [DecidableEq Dom] [Fintype κ]

/-- Proposition 4.2 (`prop:equiv-avg-gamma2`, real-valued "Moreover" clause): when `B` and
`{Z_i}` are real-valued and Hermitian, all matrix and vector witnesses in the three
characterizations of `distGamma2 μ B Z` may be taken real-valued. -/
theorem equiv_avg_gamma2_real {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {B : Matrix Dom Dom ℂ} (hB_herm : B.IsHermitian) (hB_real : IsRealMatrix B)
    {Z : κ → Matrix Dom Dom ℂ} (hZ_herm : ∀ i : κ, (Z i).IsHermitian)
    (hZ_real : ∀ i : κ, IsRealMatrix (Z i))
    (hcov : FiltersCoverSupport μ B Z) :
    distGamma2 μ B Z =
      sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧ IsRealMatrix Γ ∧
        (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = hsInnerRe Γ (B ⊙ distProj μ)} ∧
      (∃ H : κ → Matrix Dom Dom ℂ, (∀ i, (H i).IsHermitian ∧ IsRealMatrix (H i)) ∧
        (∀ x y : Dom, 0 < μ x → 0 < μ y → B x y = ∑ i : κ, Z i x y * H i x y) ∧
        ∑ i : κ, (H i ⊙ distProj μ).traceNorm = distGamma2 μ B Z) ∧
      (∃ (d : ℕ) (u w : κ → Dom → EuclideanSpace ℂ (Fin d)),
        (∀ i x k, ((u i x).ofLp k).im = 0) ∧ (∀ i x k, ((w i x).ofLp k).im = 0) ∧
        (∀ x y : Dom, 0 < μ x → 0 < μ y →
          B x y = ∑ i : κ, Z i x y * inner ℂ (u i x) (w i y)) ∧
        (1 / 2 : ℝ) * ∑ i : κ, ∑ x : Dom, μ x * (‖u i x‖ ^ 2 + ‖w i x‖ ^ 2) =
          distGamma2 μ B Z) := by
  obtain ⟨h1, h2, h3, ⟨H, hH_herm, hH_feas, hH_val⟩, ⟨d, u, w, huw_feas, huw_val⟩⟩ :=
    equiv_avg_gamma2 hμ hB_herm hZ_herm hZ_real hcov
  have hM_real : IsRealMatrix (B ⊙ distProj μ) := fun x y => by
    simp only [Matrix.hadamard_apply, distProj_apply, ← Complex.ofReal_mul, Complex.mul_im,
      Complex.ofReal_im, mul_zero, Complex.ofReal_re, hB_real x y, zero_mul, add_zero]
  -- 1. Real Hermitian Γ in maximization form
  have hreal_max : distGamma2 μ B Z =
      sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧ IsRealMatrix Γ ∧
        (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = hsInnerRe Γ (B ⊙ distProj μ)} := by
    let RSet := {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧ IsRealMatrix Γ ∧
      (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧ v = hsInnerRe Γ (B ⊙ distProj μ)}
    have hbdd_R : BddAbove RSet := by
      obtain ⟨M, hM⟩ := distGamma2_bddAbove hμ hcov
      refine ⟨M, ?_⟩
      rintro v ⟨Γ, _, _, hΓ, rfl⟩
      exact (Complex.re_le_norm _).trans (hM ⟨Γ, hΓ, rfl⟩)
    have hne_R : RSet.Nonempty :=
      ⟨0, 0, isHermitian_zero, fun _ _ => rfl, fun _ => by simp, by simp [hsInnerRe_def,
        hsInner_def]⟩
    refine le_antisymm ?_ ?_
    · rw [h1]
      refine csSup_le ⟨0, 0, isHermitian_zero, fun _ => by simp,
        by simp [hsInnerRe_def, hsInner_def]⟩ ?_
      rintro v ⟨Γ, hΓ_herm, hΓ_feas, rfl⟩
      let Γ' : Matrix Dom Dom ℂ := ((1 / 2 : ℝ) : ℂ) • (Γ + matConj Γ)
      have hΓ'_herm : Γ'.IsHermitian := by
        have h1' : (Γ + matConj Γ).IsHermitian := hΓ_herm.add (matConj_isHermitian hΓ_herm)
        ext x y
        have hxy := congrFun (congrFun h1'.eq x) y
        simp only [Γ', conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, Complex.conj_ofReal] at hxy ⊢
        rw [hxy]
      have hΓ'_real : IsRealMatrix Γ' := fun x y => by
        simp only [Γ', Matrix.smul_apply, Matrix.add_apply, matConj_apply, smul_eq_mul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.star_def, Complex.conj_im]
        ring
      have hΓ'_feas : ∀ i : κ, opNorm (Γ' ⊙ Z i) ≤ 1 := fun i => by
        have heq : Γ' ⊙ Z i = ((1 / 2 : ℝ) : ℂ) • (Γ ⊙ Z i + matConj (Γ ⊙ Z i)) := by
          ext x y
          have hZr := matConj_eq_self_of_isReal (hZ_real i)
          have hZxy := congrFun (congrFun hZr x) y
          simp only [Γ', Matrix.hadamard_apply, Matrix.smul_apply, Matrix.add_apply,
            matConj_apply, smul_eq_mul, star_mul'] at hZxy ⊢
          rw [hZxy]; ring
        rw [heq, opNorm_smul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have htri : opNorm (Γ ⊙ Z i + matConj (Γ ⊙ Z i)) ≤ 2 * opNorm (Γ ⊙ Z i) := by
          calc opNorm (Γ ⊙ Z i + matConj (Γ ⊙ Z i))
              ≤ opNorm (Γ ⊙ Z i) + opNorm (matConj (Γ ⊙ Z i)) := opNorm_add_le _ _
            _ = 2 * opNorm (Γ ⊙ Z i) := by rw [opNorm_matConj]; ring
        linarith [hΓ_feas i]
      have hobj : hsInnerRe Γ' (B ⊙ distProj μ) = hsInnerRe Γ (B ⊙ distProj μ) := by
        have hmc : hsInner (matConj Γ) (B ⊙ distProj μ) = star (hsInner Γ (B ⊙ distProj μ)) := by
          rw [hsInner_eq_sum, hsInner_eq_sum, star_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hMxy : star ((B ⊙ distProj μ) x y) = (B ⊙ distProj μ) x y :=
            Complex.conj_eq_iff_im.mpr (hM_real x y)
          simp only [matConj_apply, star_mul', star_star, hMxy]
        simp only [hsInnerRe_def, Γ', hsInner_smul_left, hsInner_add_left, hmc, Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.star_def, Complex.conj_re]
        ring
      rw [← hobj]
      exact le_csSup hbdd_R ⟨Γ', hΓ'_herm, hΓ'_real, hΓ'_feas, rfl⟩
    · refine csSup_le hne_R ?_
      rintro v ⟨Γ, _, _, hΓ, rfl⟩
      exact (Complex.re_le_norm _).trans
        (le_csSup (distGamma2_bddAbove hμ hcov) ⟨Γ, hΓ, rfl⟩)
  -- 2. Real Hermitian H_i attaining the trace-norm minimum
  let H' : κ → Matrix Dom Dom ℂ := fun i => ((1 / 2 : ℝ) : ℂ) • (H i + matConj (H i))
  have hH'_herm_real : ∀ i, (H' i).IsHermitian ∧ IsRealMatrix (H' i) := fun i => by
    refine ⟨?_, fun x y => by
      simp only [H', Matrix.smul_apply, Matrix.add_apply, matConj_apply, smul_eq_mul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, Complex.star_def, Complex.conj_im]; ring⟩
    have h1' : (H i + matConj (H i)).IsHermitian :=
      (hH_herm i).add (matConj_isHermitian (hH_herm i))
    ext x y
    have hxy := congrFun (congrFun h1'.eq x) y
    simp only [H', conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal] at hxy ⊢
    rw [hxy]
  have hH'_feas : ∀ x y : Dom, 0 < μ x → 0 < μ y →
      B x y = ∑ i : κ, Z i x y * H' i x y := fun x y hx hy => by
    have h1' := hH_feas x y hx hy
    have h2' : B x y = ∑ i : κ, Z i x y * star (H i x y) := by
      have hstar := congrArg star h1'
      simp only [Complex.star_def, star_sum, Complex.conj_eq_iff_im.mpr (hB_real x y)] at hstar
      rw [hstar]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Complex.conj_eq_iff_im.mpr (hZ_real i x y), ← Complex.star_def]
    have hsum : B x y + B x y =
        ∑ i : κ, Z i x y * (H i x y + star (H i x y)) := by
      calc B x y + B x y
          = (∑ i : κ, Z i x y * H i x y) + (∑ i : κ, Z i x y * star (H i x y)) :=
            congrArg₂ (· + ·) h1' h2'
        _ = ∑ i : κ, (Z i x y * H i x y + Z i x y * star (H i x y)) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ i : κ, Z i x y * (H i x y + star (H i x y)) :=
            Finset.sum_congr rfl fun i _ => by ring
    calc B x y = ((1 / 2 : ℝ) : ℂ) * (B x y + B x y) := by push_cast; ring
      _ = ((1 / 2 : ℝ) : ℂ) * ∑ i : κ, Z i x y * (H i x y + star (H i x y)) := by rw [hsum]
      _ = ∑ i : κ, Z i x y * H' i x y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by
            simp only [H', Matrix.smul_apply, Matrix.add_apply, matConj_apply, smul_eq_mul]
            ring
  have hH'_le : ∑ i : κ, (H' i ⊙ distProj μ).traceNorm ≤ distGamma2 μ B Z := by
    rw [← hH_val]
    refine Finset.sum_le_sum fun i _ => ?_
    have heq : H' i ⊙ distProj μ =
        ((1 / 2 : ℝ) : ℂ) • (H i ⊙ distProj μ + matConj (H i ⊙ distProj μ)) := by
      ext x y
      simp only [H', Matrix.hadamard_apply, Matrix.smul_apply, Matrix.add_apply, matConj_apply,
        distProj_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [heq, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have htri := traceNorm_add_le (H i ⊙ distProj μ) (matConj (H i ⊙ distProj μ))
    rw [traceNorm_matConj] at htri
    linarith
  have hH'_ge : distGamma2 μ B Z ≤ ∑ i : κ, (H' i ⊙ distProj μ).traceNorm := by
    rw [h2]
    refine csInf_le ⟨0, ?_⟩ ⟨H', fun i => (hH'_herm_real i).1, hH'_feas, rfl⟩
    rintro v ⟨K, _, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => Matrix.traceNorm_nonneg _
  have hH'_val : ∑ i : κ, (H' i ⊙ distProj μ).traceNorm = distGamma2 μ B Z :=
    le_antisymm hH'_le hH'_ge
  -- 3. Real vectors u', w' in Fin (d + d) attaining the vector-factorization minimum
  let eSum : Fin d ⊕ Fin d ≃ Fin (d + d) := finSumFinEquiv
  let u' : κ → Dom → EuclideanSpace ℂ (Fin (d + d)) := fun i x =>
    WithLp.toLp 2 fun k =>
      match eSum.symm k with
      | Sum.inl j => (((u i x).ofLp j).re : ℂ)
      | Sum.inr j => (((u i x).ofLp j).im : ℂ)
  let w' : κ → Dom → EuclideanSpace ℂ (Fin (d + d)) := fun i y =>
    WithLp.toLp 2 fun k =>
      match eSum.symm k with
      | Sum.inl j => (((w i y).ofLp j).re : ℂ)
      | Sum.inr j => (((w i y).ofLp j).im : ℂ)
  have hu'_real : ∀ i x k, ((u' i x).ofLp k).im = 0 := fun i x k => by
    have hk : (u' i x).ofLp k =
        match eSum.symm k with
        | Sum.inl j => (((u i x).ofLp j).re : ℂ)
        | Sum.inr j => (((u i x).ofLp j).im : ℂ) := rfl
    rw [hk]
    cases eSum.symm k <;> simp
  have hw'_real : ∀ i x k, ((w' i x).ofLp k).im = 0 := fun i x k => by
    have hk : (w' i x).ofLp k =
        match eSum.symm k with
        | Sum.inl j => (((w i x).ofLp j).re : ℂ)
        | Sum.inr j => (((w i x).ofLp j).im : ℂ) := rfl
    rw [hk]
    cases eSum.symm k <;> simp
  have hinner_real : ∀ i x y,
      inner ℂ (u' i x) (w' i y) = ((inner ℂ (u i x) (w i y)).re : ℂ) := fun i x y => by
    rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left, dotProduct, dotProduct]
    rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Complex.re_sum,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change star (match eSum.symm (eSum (Sum.inl j)) with
        | Sum.inl a => (((u i x).ofLp a).re : ℂ)
        | Sum.inr a => (((u i x).ofLp a).im : ℂ)) *
      (match eSum.symm (eSum (Sum.inl j)) with
        | Sum.inl a => (((w i y).ofLp a).re : ℂ)
        | Sum.inr a => (((w i y).ofLp a).im : ℂ)) +
      star (match eSum.symm (eSum (Sum.inr j)) with
        | Sum.inl a => (((u i x).ofLp a).re : ℂ)
        | Sum.inr a => (((u i x).ofLp a).im : ℂ)) *
      (match eSum.symm (eSum (Sum.inr j)) with
        | Sum.inl a => (((w i y).ofLp a).re : ℂ)
        | Sum.inr a => (((w i y).ofLp a).im : ℂ)) =
      ((star ((u i x).ofLp j) * (w i y).ofLp j).re : ℂ)
    simp only [Equiv.symm_apply_apply, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hnorm_u' : ∀ i x, ‖u' i x‖ ^ 2 = ‖u i x‖ ^ 2 := fun i x => by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eSum,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖match eSum.symm (eSum (Sum.inl j)) with
        | Sum.inl a => (((u i x).ofLp a).re : ℂ)
        | Sum.inr a => (((u i x).ofLp a).im : ℂ)‖ ^ 2 +
      ‖match eSum.symm (eSum (Sum.inr j)) with
        | Sum.inl a => (((u i x).ofLp a).re : ℂ)
        | Sum.inr a => (((u i x).ofLp a).im : ℂ)‖ ^ 2 =
      ‖(u i x).ofLp j‖ ^ 2
    simp only [Equiv.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hnorm_w' : ∀ i x, ‖w' i x‖ ^ 2 = ‖w i x‖ ^ 2 := fun i x => by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eSum,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖match eSum.symm (eSum (Sum.inl j)) with
        | Sum.inl a => (((w i x).ofLp a).re : ℂ)
        | Sum.inr a => (((w i x).ofLp a).im : ℂ)‖ ^ 2 +
      ‖match eSum.symm (eSum (Sum.inr j)) with
        | Sum.inl a => (((w i x).ofLp a).re : ℂ)
        | Sum.inr a => (((w i x).ofLp a).im : ℂ)‖ ^ 2 =
      ‖(w i x).ofLp j‖ ^ 2
    simp only [Equiv.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have huw'_feas : ∀ x y : Dom, 0 < μ x → 0 < μ y →
      B x y = ∑ i : κ, Z i x y * inner ℂ (u' i x) (w' i y) := fun x y hx hy => by
    have h := huw_feas x y hx hy
    have hre := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.mul_re] at hre
    apply Complex.ext
    · rw [hre]
      simp only [Complex.re_sum, Complex.mul_re, hinner_real, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      refine Finset.sum_congr rfl fun i _ => by simp [hZ_real i x y]
    · rw [hB_real x y]
      simp only [Complex.im_sum, Complex.mul_im, hinner_real, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero]
      exact (Finset.sum_eq_zero fun i _ => by simp [hZ_real i x y]).symm
  have huw'_val : (1 / 2 : ℝ) * ∑ i : κ, ∑ x : Dom, μ x * (‖u' i x‖ ^ 2 + ‖w' i x‖ ^ 2) =
      distGamma2 μ B Z := by
    rw [← huw_val]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by
      rw [hnorm_u', hnorm_w']
  exact ⟨hreal_max, ⟨H', hH'_herm_real, hH'_feas, hH'_val⟩,
    ⟨d + d, u', w', hu'_real, hw'_real, huw'_feas, huw'_val⟩⟩

end EquivAvgGamma2Real


/-! ### Basic properties of `\bar{γ}_2^μ` (`prop:avggamma2-properties`, items i–vi) -/

section AvgGamma2Properties

variable {Dom κ : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Item (i) of `prop:avggamma2-properties`: triangle inequality. -/
theorem distGamma2_add_le {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {A B : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hcovA : FiltersCoverSupport μ A Z) (hcovB : FiltersCoverSupport μ B Z) :
    distGamma2 μ (A + B) Z ≤ distGamma2 μ A Z + distGamma2 μ B Z := by
  refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
  rintro v ⟨Γ, hΓ, rfl⟩
  have hhad : (A + B) ⊙ distProj μ = A ⊙ distProj μ + B ⊙ distProj μ := by
    ext x y; simp [Matrix.hadamard_apply, add_mul]
  rw [hhad, hsInner_add_right]
  calc ‖hsInner Γ (A ⊙ distProj μ) + hsInner Γ (B ⊙ distProj μ)‖
      ≤ ‖hsInner Γ (A ⊙ distProj μ)‖ + ‖hsInner Γ (B ⊙ distProj μ)‖ := norm_add_le _ _
    _ ≤ distGamma2 μ A Z + distGamma2 μ B Z :=
        add_le_add (le_csSup (distGamma2_bddAbove hμ hcovA) ⟨Γ, hΓ, rfl⟩)
          (le_csSup (distGamma2_bddAbove hμ hcovB) ⟨Γ, hΓ, rfl⟩)

/-- Item (ii) of `prop:avggamma2-properties`: scalability. -/
theorem distGamma2_smul {μ : Dom → ℝ} (hμ : IsProbDist μ)
    (r : ℝ) {A : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hcov : FiltersCoverSupport μ A Z) :
    distGamma2 μ ((r : ℂ) • A) Z = |r| * distGamma2 μ A Z := by
  have hcov_r : FiltersCoverSupport μ ((r : ℂ) • A) Z := fun x y hx hy h =>
    hcov x y hx hy (fun h0 => h (by simp [h0]))
  have hsmul_had : ∀ M : Matrix Dom Dom ℂ,
      ((r : ℂ) • A) ⊙ M = (r : ℂ) • (A ⊙ M) := fun M => by
    ext x y; simp [Matrix.hadamard_apply, mul_assoc]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
    rintro v ⟨Γ, hΓ, rfl⟩
    rw [hsmul_had, hsInner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (distGamma2_bddAbove hμ hcov) ⟨Γ, hΓ, rfl⟩) (abs_nonneg r)
  · by_cases hr : r = 0
    · subst hr
      simp only [abs_zero, zero_mul]
      exact distGamma2_nonneg hμ hcov_r
    · have hrpos : 0 < |r| := abs_pos.mpr hr
      rw [mul_comm, ← le_div_iff₀ hrpos]
      refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
      rintro v ⟨Γ, hΓ, rfl⟩
      rw [le_div_iff₀ hrpos, mul_comm]
      calc |r| * ‖hsInner Γ (A ⊙ distProj μ)‖
          = ‖hsInner Γ (((r : ℂ) • A) ⊙ distProj μ)‖ := by
            rw [hsmul_had, hsInner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ distGamma2 μ ((r : ℂ) • A) Z :=
            le_csSup (distGamma2_bddAbove hμ hcov_r) ⟨Γ, hΓ, rfl⟩

/-- Item (iii-a) of `prop:avggamma2-properties`: Hadamard product bound on the target matrix. -/
theorem distGamma2_hadamard_le {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {A B : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hcovA : FiltersCoverSupport μ A Z) :
    distGamma2 μ (A ⊙ B) Z ≤ distGamma2 μ A Z * gamma2 B := by
  refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
  rintro v ⟨Γ, hΓ, rfl⟩
  have hshift : hsInner Γ ((A ⊙ B) ⊙ distProj μ) = hsInner (Γ ⊙ matConj B) (A ⊙ distProj μ) := by
    rw [hsInner_eq_sum, hsInner_eq_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.hadamard_apply, matConj_apply, star_mul', star_star]; ring
  rw [hshift]
  by_cases hg : gamma2 B = 0
  · have hzero : B = 0 := by
      ext x y
      by_contra hne
      have hpos : 0 < ‖B x y‖ := norm_pos_iff.mpr hne
      have h1 : opNorm ((1 : Matrix Dom Dom ℂ) ⊙ B) ≤ gamma2 B := by
        by_cases hE : IsEmpty Dom
        · exact (hE.false x).elim
        · have : Nonempty Dom := not_isEmpty_iff.mp hE
          exact le_csSup (gamma2_bddAbove B) ⟨1, le_of_eq opNorm_one, rfl⟩
      have h2 : opNorm ((Matrix.of fun a b => if a = x ∧ b = y then (1 : ℂ) else 0) ⊙ B) ≤
          gamma2 B := by
        let E : Matrix Dom Dom ℂ := Matrix.of fun a b => if a = x ∧ b = y then 1 else 0
        have hE_op : opNorm E ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
          change ‖(Matrix.toEuclideanLin E) w‖ ≤ 1 * ‖w‖
          rw [one_mul]
          have hsq : ‖(Matrix.toEuclideanLin E) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hsum :
                ∑ a : Dom, ‖((Matrix.toEuclideanLin E) w).ofLp a‖ ^ 2 = ‖w.ofLp y‖ ^ 2 := by
              rw [Finset.sum_eq_single x]
              · change ‖∑ b : Dom, (if x = x ∧ b = y then (1 : ℂ) else 0) * w.ofLp b‖ ^ 2 = _
                simp
              · intro a _ ha
                change ‖∑ b : Dom, (if a = x ∧ b = y then (1 : ℂ) else 0) * w.ofLp b‖ ^ 2 = 0
                simp [ha]
              · intro h; exact (h (Finset.mem_univ x)).elim
            rw [hsum]
            exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le w y) 2
          nlinarith [norm_nonneg ((Matrix.toEuclideanLin E) w), norm_nonneg w]
        exact le_csSup (gamma2_bddAbove B) ⟨E, hE_op, rfl⟩
      have h3 : ‖B x y‖ ≤ opNorm ((Matrix.of fun a b =>
          if a = x ∧ b = y then (1 : ℂ) else 0) ⊙ B) := by
        simpa [Matrix.hadamard_apply] using
          opNorm_entry_le ((Matrix.of fun a b => if a = x ∧ b = y then (1 : ℂ) else 0) ⊙ B) x y
      linarith
    subst hzero
    have hmc : matConj (0 : Matrix Dom Dom ℂ) = 0 := by ext x y; simp [matConj_apply]
    simp [hmc, hsInner_def, hg]
  · have hg_pos : 0 < gamma2 B := lt_of_le_of_ne (gamma2_nonneg B) (Ne.symm hg)
    let c : ℝ := (gamma2 B)⁻¹
    let Γ' : Matrix Dom Dom ℂ := (c : ℂ) • (Γ ⊙ matConj B)
    have hΓ'_feas : ∀ i : κ, opNorm (Γ' ⊙ Z i) ≤ 1 := fun i => by
      have heq : Γ' ⊙ Z i = (c : ℂ) • ((Γ ⊙ Z i) ⊙ matConj B) := by
        ext x y; simp only [Γ', Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq, opNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hg_pos))]
      calc c * opNorm ((Γ ⊙ Z i) ⊙ matConj B)
          ≤ c * (gamma2 (matConj B) * opNorm (Γ ⊙ Z i)) :=
            mul_le_mul_of_nonneg_left (opNorm_hadamard_le_gamma2_mul_opNorm _ _)
              (inv_nonneg.mpr (le_of_lt hg_pos))
        _ = c * (gamma2 B * opNorm (Γ ⊙ Z i)) := by rw [gamma2_matConj]
        _ ≤ c * (gamma2 B * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hΓ i) (le_of_lt hg_pos))
            (inv_nonneg.mpr (le_of_lt hg_pos))
        _ = 1 := by simp only [c, mul_one, inv_mul_cancel₀ (ne_of_gt hg_pos)]
    have hle := le_csSup (distGamma2_bddAbove hμ hcovA) ⟨Γ', hΓ'_feas, rfl⟩
    have hobj : ‖hsInner Γ' (A ⊙ distProj μ)‖ = c * ‖hsInner (Γ ⊙ matConj B) (A ⊙ distProj μ)‖ := by
      rw [hsInner_smul_left, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hg_pos))]
    rw [hobj] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hg_pos)
    rwa [mul_comm c, mul_assoc, inv_mul_cancel₀ (ne_of_gt hg_pos), mul_one] at hmul

/-- Item (iii-b) of `prop:avggamma2-properties`: Hadamard product bound on the filters. -/
theorem distGamma2_le_hadamard_filters {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {A B : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hcovB : FiltersCoverSupport μ A (fun i => Z i ⊙ B)) :
    distGamma2 μ A Z ≤ distGamma2 μ A (fun i => Z i ⊙ B) * gamma2 B := by
  have hcovA : FiltersCoverSupport μ A Z := fun x y hx hy hA => by
    obtain ⟨i, hi⟩ := hcovB x y hx hy hA
    exact ⟨i, fun h0 => hi (by simp [Matrix.hadamard_apply, h0])⟩
  refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
  rintro v ⟨Γ, hΓ, rfl⟩
  by_cases hg : gamma2 B = 0
  · have hzero : B = 0 := by
      ext x y
      by_contra hne
      have hpos : 0 < ‖B x y‖ := norm_pos_iff.mpr hne
      let E : Matrix Dom Dom ℂ := Matrix.of fun a b => if a = x ∧ b = y then 1 else 0
      have hE_op : opNorm E ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
        change ‖(Matrix.toEuclideanLin E) w‖ ≤ 1 * ‖w‖
        rw [one_mul]
        have hsq : ‖(Matrix.toEuclideanLin E) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum :
              ∑ a : Dom, ‖((Matrix.toEuclideanLin E) w).ofLp a‖ ^ 2 = ‖w.ofLp y‖ ^ 2 := by
            rw [Finset.sum_eq_single x]
            · change ‖∑ b : Dom, (if x = x ∧ b = y then (1 : ℂ) else 0) * w.ofLp b‖ ^ 2 = _
              simp
            · intro a _ ha
              change ‖∑ b : Dom, (if a = x ∧ b = y then (1 : ℂ) else 0) * w.ofLp b‖ ^ 2 = 0
              simp [ha]
            · intro h; exact (h (Finset.mem_univ x)).elim
          rw [hsum]
          exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le w y) 2
        nlinarith [norm_nonneg ((Matrix.toEuclideanLin E) w), norm_nonneg w]
      have h2 : opNorm (E ⊙ B) ≤ gamma2 B := le_csSup (gamma2_bddAbove B) ⟨E, hE_op, rfl⟩
      have h3 : ‖B x y‖ ≤ opNorm (E ⊙ B) := by
        simpa [E, Matrix.hadamard_apply] using opNorm_entry_le (E ⊙ B) x y
      linarith
    -- Then A ⊙ distProj μ = 0 because FiltersCoverSupport μ A (Z ⊙ 0)
    have hA0 : A ⊙ distProj μ = 0 := by
      ext x y
      simp only [Matrix.hadamard_apply, distProj_apply, Matrix.zero_apply]
      by_cases hx : 0 < μ x
      · by_cases hy : 0 < μ y
        · by_cases hAxy : A x y = 0
          · simp [hAxy]
          · obtain ⟨i, hi⟩ := hcovB x y hx hy hAxy
            simp [hzero, Matrix.hadamard_apply] at hi
        · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ.1 y)
          simp [hy0]
      · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
        simp [hx0]
    simp [hA0, hsInner_def, hg]
  · have hg_pos : 0 < gamma2 B := lt_of_le_of_ne (gamma2_nonneg B) (Ne.symm hg)
    let c : ℝ := (gamma2 B)⁻¹
    let Γ' : Matrix Dom Dom ℂ := (c : ℂ) • Γ
    have hΓ'_feas : ∀ i : κ, opNorm (Γ' ⊙ (Z i ⊙ B)) ≤ 1 := fun i => by
      have heq : Γ' ⊙ (Z i ⊙ B) = (c : ℂ) • ((Γ ⊙ Z i) ⊙ B) := by
        ext x y; simp only [Γ', Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq, opNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hg_pos))]
      calc c * opNorm ((Γ ⊙ Z i) ⊙ B)
          ≤ c * (gamma2 B * opNorm (Γ ⊙ Z i)) :=
            mul_le_mul_of_nonneg_left (opNorm_hadamard_le_gamma2_mul_opNorm _ _)
              (inv_nonneg.mpr (le_of_lt hg_pos))
        _ ≤ c * (gamma2 B * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hΓ i) (le_of_lt hg_pos))
            (inv_nonneg.mpr (le_of_lt hg_pos))
        _ = 1 := by simp only [c, mul_one, inv_mul_cancel₀ (ne_of_gt hg_pos)]
    have hle := le_csSup (distGamma2_bddAbove hμ hcovB) ⟨Γ', hΓ'_feas, rfl⟩
    have hobj : ‖hsInner Γ' (A ⊙ distProj μ)‖ = c * ‖hsInner Γ (A ⊙ distProj μ)‖ := by
      rw [hsInner_smul_left, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hg_pos))]
    rw [hobj] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hg_pos)
    rwa [mul_comm c, mul_assoc, inv_mul_cancel₀ (ne_of_gt hg_pos), mul_one] at hmul

/-- Item (iii-c) of `prop:avggamma2-properties`: common real Hadamard factor on target and
filters. -/
theorem distGamma2_hadamard_both_le {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {A B : Matrix Dom Dom ℂ} (hB_real : IsRealMatrix B)
    {Z : κ → Matrix Dom Dom ℂ} (hcovA : FiltersCoverSupport μ A Z) :
    distGamma2 μ (A ⊙ B) (fun i => Z i ⊙ B) ≤ distGamma2 μ A Z := by
  refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
  rintro v ⟨Γ, hΓ, rfl⟩
  have hshift : hsInner Γ ((A ⊙ B) ⊙ distProj μ) = hsInner (Γ ⊙ B) (A ⊙ distProj μ) := by
    rw [hsInner_eq_sum, hsInner_eq_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hBr : star (B x y) = B x y := Complex.conj_eq_iff_im.mpr (hB_real x y)
    simp only [Matrix.hadamard_apply, star_mul', hBr]; ring
  have hfeas : ∀ i : κ, opNorm ((Γ ⊙ B) ⊙ Z i) ≤ 1 := fun i => by
    have heq : (Γ ⊙ B) ⊙ Z i = Γ ⊙ (Z i ⊙ B) := by
      ext x y; simp only [Matrix.hadamard_apply]; ring
    rw [heq]; exact hΓ i
  rw [hshift]
  exact le_csSup (distGamma2_bddAbove hμ hcovA) ⟨Γ ⊙ B, hfeas, rfl⟩

/-- Item (iv) of `prop:avggamma2-properties`: trace-norm lower bound. -/
theorem traceNorm_le_distGamma2_mul_bound {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {A : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hcov : FiltersCoverSupport μ A Z) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ i : κ, gamma2 (Z i) ≤ M) :
    (A ⊙ distProj μ).traceNorm ≤ distGamma2 μ A Z * M := by
  rw [traceNorm_eq_sSup_hsInner (A ⊙ distProj μ)]
  refine csSup_le ⟨0, 0, by simp, by simp [hsInner_def]⟩ ?_
  rintro v ⟨Γ, hΓ, rfl⟩
  let Γ' : Matrix Dom Dom ℂ := ((M⁻¹ : ℝ) : ℂ) • Γ
  have hΓ'_feas : ∀ i : κ, opNorm (Γ' ⊙ Z i) ≤ 1 := fun i => by
    have heq : Γ' ⊙ Z i = ((M⁻¹ : ℝ) : ℂ) • (Γ ⊙ Z i) := by
      ext x y; simp [Γ', Matrix.hadamard_apply, mul_assoc]
    rw [heq, opNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hM_pos))]
    calc M⁻¹ * opNorm (Γ ⊙ Z i)
        ≤ M⁻¹ * (gamma2 (Z i) * opNorm Γ) :=
          mul_le_mul_of_nonneg_left (opNorm_hadamard_le_gamma2_mul_opNorm _ _)
            (inv_nonneg.mpr (le_of_lt hM_pos))
      _ ≤ M⁻¹ * (M * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hM i) hΓ (opNorm_nonneg Γ) (le_of_lt hM_pos))
          (inv_nonneg.mpr (le_of_lt hM_pos))
      _ = 1 := by simp [inv_mul_cancel₀ (ne_of_gt hM_pos)]
  have hle := le_csSup (distGamma2_bddAbove hμ hcov) ⟨Γ', hΓ'_feas, rfl⟩
  have hobj : ‖hsInner Γ' (A ⊙ distProj μ)‖ = M⁻¹ * ‖hsInner Γ (A ⊙ distProj μ)‖ := by
    rw [hsInner_smul_left, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hM_pos))]
  rw [hobj] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hM_pos)
  rwa [mul_comm M⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt hM_pos), mul_one] at hmul

/-- Item (v) of `prop:avggamma2-properties`: trace-norm upper bound. -/
theorem distGamma2_hadamard_le_traceNorm_mul_filteredGamma2 {μ : Dom → ℝ}
    {A B : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hZ_real : ∀ i : κ, IsRealMatrix (Z i)) (hcovB : FiltersCover B Z) :
    distGamma2 μ (A ⊙ B) Z ≤ (A ⊙ distProj μ).traceNorm * filteredGamma2 B Z := by
  have hcovB' : FiltersCover (matConj B) Z := fun x y h =>
    hcovB x y (by simpa [matConj_apply] using h)
  refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
  rintro v ⟨Γ, hΓ, rfl⟩
  have hshift : hsInner Γ ((A ⊙ B) ⊙ distProj μ) = hsInner (Γ ⊙ matConj B) (A ⊙ distProj μ) := by
    rw [hsInner_eq_sum, hsInner_eq_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.hadamard_apply, matConj_apply, star_mul', star_star]; ring
  rw [hshift]
  calc ‖hsInner (Γ ⊙ matConj B) (A ⊙ distProj μ)‖
      ≤ opNorm (Γ ⊙ matConj B) * (A ⊙ distProj μ).traceNorm :=
        norm_hsInner_le_opNorm_mul_traceNorm _ _
    _ ≤ filteredGamma2 (matConj B) Z * (A ⊙ distProj μ).traceNorm :=
        mul_le_mul_of_nonneg_right
          (le_csSup (filteredGamma2_bddAbove hcovB') ⟨Γ, hΓ, rfl⟩)
          (Matrix.traceNorm_nonneg _)
    _ = (A ⊙ distProj μ).traceNorm * filteredGamma2 B Z := by
        rw [filteredGamma2_matConj hZ_real hcovB, mul_comm]

/-- Item (vi) of `prop:avggamma2-properties`: support restriction. -/
theorem distGamma2_support_restriction {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {A : Matrix Dom Dom ℂ} {Z : κ → Matrix Dom Dom ℂ}
    (hcov : FiltersCoverSupport μ A Z)
    (S : Set Dom) [Fintype S] [DecidableEq S]
    (hS : ∀ x : Dom, 0 < μ x → x ∈ S) :
    distGamma2 μ A Z = distGamma2 μ (A ⊙ subIndicator S) Z ∧
    distGamma2 μ (A ⊙ subIndicator S) Z =
      distGamma2 (fun s : S => μ s.1) (A.submatrix Subtype.val Subtype.val)
        (fun i => (Z i).submatrix Subtype.val Subtype.val) := by
  classical
  have hsum_sub : ∀ {α : Type} [AddCommMonoid α] (g : Dom → α),
      (∀ x : Dom, x ∉ S → g x = 0) → ∑ x : Dom, g x = ∑ s : S, g s.1 := fun g hg => by
    have hsub : Finset.univ.image (Subtype.val : S → Dom) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_image (f := g) (fun _ _ _ _ h => Subtype.ext h)]
    refine (Finset.sum_subset hsub fun x _ hx => ?_).symm
    exact hg x fun hxS => hx (Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_univ _, rfl⟩)
  have hhad_eq : (A ⊙ subIndicator S) ⊙ distProj μ = A ⊙ distProj μ := by
    ext x y
    simp only [Matrix.hadamard_apply, subIndicator_apply, distProj_apply]
    by_cases hx : 0 < μ x
    · by_cases hy : 0 < μ y
      · simp [hS x hx, hS y hy]
      · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ.1 y)
        simp [hy0]
    · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
      simp [hx0]
  have h1 : distGamma2 μ A Z = distGamma2 μ (A ⊙ subIndicator S) Z := by
    rw [distGamma2_def, distGamma2_def, hhad_eq]
  refine ⟨h1, ?_⟩
  let μS : S → ℝ := fun s => μ s.1
  let AS : Matrix S S ℂ := A.submatrix Subtype.val Subtype.val
  let ZS : κ → Matrix S S ℂ := fun i => (Z i).submatrix Subtype.val Subtype.val
  have hμS : IsProbDist μS := by
    refine ⟨fun s => hμ.1 s.1, ?_⟩
    have hsum : ∑ x : Dom, μ x = ∑ s : S, μ s.1 :=
      hsum_sub μ fun x hx => le_antisymm (not_lt.mp fun hp => hx (hS x hp)) (hμ.1 x)
    exact hsum.symm.trans hμ.2
  have hcovS : FiltersCoverSupport μS AS ZS := fun s t hs ht hA =>
    hcov s.1 t.1 hs ht hA
  have hcovA' : FiltersCoverSupport μ (A ⊙ subIndicator S) Z := fun x y hx hy h =>
    hcov x y hx hy (fun h0 => h (by simp [Matrix.hadamard_apply, h0]))
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
    rintro v ⟨Γ, hΓ, rfl⟩
    let ΓS : Matrix S S ℂ := Γ.submatrix Subtype.val Subtype.val
    have hΓS_feas : ∀ i : κ, opNorm (ΓS ⊙ ZS i) ≤ 1 := fun i => by
      have heq : ΓS ⊙ ZS i = (Γ ⊙ Z i).submatrix Subtype.val Subtype.val := by
        ext s t; simp [ΓS, ZS, Matrix.hadamard_apply]
      rw [heq]
      exact (opNorm_submatrix_le ⟨Subtype.val, Subtype.val_injective⟩ (Γ ⊙ Z i)).trans (hΓ i)
    have hobj : hsInner Γ ((A ⊙ subIndicator S) ⊙ distProj μ) =
        hsInner ΓS (AS ⊙ distProj μS) := by
      rw [hhad_eq, hsInner_eq_sum, hsInner_eq_sum]
      rw [hsum_sub (fun x => ∑ y : Dom, star (Γ x y) * (A ⊙ distProj μ) x y) fun x hx =>
        Finset.sum_eq_zero fun y _ => by
          have hx0 : μ x = 0 := le_antisymm (not_lt.mp fun hp => hx (hS x hp)) (hμ.1 x)
          simp [Matrix.hadamard_apply, distProj_apply, hx0]]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hsum_sub (fun y => star (Γ s.1 y) * (A ⊙ distProj μ) s.1 y) fun y hy => by
        have hy0 : μ y = 0 := le_antisymm (not_lt.mp fun hp => hy (hS y hp)) (hμ.1 y)
        simp [Matrix.hadamard_apply, distProj_apply, hy0]]
      refine Finset.sum_congr rfl fun t _ => by
        simp [ΓS, AS, μS, Matrix.hadamard_apply, distProj_apply]
    rw [hobj]
    exact le_csSup (distGamma2_bddAbove hμS hcovS) ⟨ΓS, hΓS_feas, rfl⟩
  · refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
    rintro v ⟨ΓS, hΓS, rfl⟩
    let Γ : Matrix Dom Dom ℂ := Matrix.of fun x y =>
      if hx : x ∈ S then (if hy : y ∈ S then ΓS ⟨x, hx⟩ ⟨y, hy⟩ else 0) else 0
    have hΓ_feas : ∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1 := fun i => by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      change ‖(Matrix.toEuclideanLin (Γ ⊙ Z i)) w‖ ≤ 1 * ‖w‖
      rw [one_mul]
      let wS : EuclideanSpace ℂ S := WithLp.toLp 2 fun s => w.ofLp s.1
      have hwS_le : ‖wS‖ ≤ ‖w‖ := by
        have hsq : ‖wS‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          calc ∑ s : S, ‖wS.ofLp s‖ ^ 2
              = ∑ x ∈ Finset.univ.image (Subtype.val : S → Dom), ‖w.ofLp x‖ ^ 2 := by
                rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
            _ ≤ ∑ x : Dom, ‖w.ofLp x‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        nlinarith [norm_nonneg wS, norm_nonneg w]
      have hact : ‖(Matrix.toEuclideanLin (Γ ⊙ Z i)) w‖ =
          ‖(Matrix.toEuclideanLin (ΓS ⊙ ZS i)) wS‖ := by
        have hsq : ‖(Matrix.toEuclideanLin (Γ ⊙ Z i)) w‖ ^ 2 =
            ‖(Matrix.toEuclideanLin (ΓS ⊙ ZS i)) wS‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          rw [hsum_sub (fun x => ‖((Matrix.toEuclideanLin (Γ ⊙ Z i)) w).ofLp x‖ ^ 2) fun x hx => by
            have h0 : ((Matrix.toEuclideanLin (Γ ⊙ Z i)) w).ofLp x = 0 := by
              change ∑ y : Dom, (Γ x y * Z i x y) * w.ofLp y = 0
              exact Finset.sum_eq_zero fun y _ => by simp [Γ, hx]
            rw [h0, norm_zero, zero_pow (by norm_num)]]
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 2
          change ∑ y : Dom, (Γ s.1 y * Z i s.1 y) * w.ofLp y =
            ∑ t : S, (ΓS s t * Z i s.1 t.1) * w.ofLp t.1
          rw [hsum_sub (fun y => (Γ s.1 y * Z i s.1 y) * w.ofLp y) fun y hy => by simp [Γ, hy]]
          refine Finset.sum_congr rfl fun t _ => by simp [Γ, s.2, t.2]
        nlinarith [norm_nonneg ((Matrix.toEuclideanLin (Γ ⊙ Z i)) w),
          norm_nonneg ((Matrix.toEuclideanLin (ΓS ⊙ ZS i)) wS)]
      calc ‖(Matrix.toEuclideanLin (Γ ⊙ Z i)) w‖
          = ‖(Matrix.toEuclideanLin (ΓS ⊙ ZS i)) wS‖ := hact
        _ ≤ opNorm (ΓS ⊙ ZS i) * ‖wS‖ := ContinuousLinearMap.le_opNorm
            (Matrix.toEuclideanLin (ΓS ⊙ ZS i)).toContinuousLinearMap wS
        _ ≤ 1 * ‖w‖ := mul_le_mul (hΓS i) hwS_le (norm_nonneg wS) zero_le_one
        _ = ‖w‖ := one_mul _
    have hobj : hsInner ΓS (AS ⊙ distProj μS) =
        hsInner Γ ((A ⊙ subIndicator S) ⊙ distProj μ) := by
      rw [hhad_eq, hsInner_eq_sum, hsInner_eq_sum]
      symm
      rw [hsum_sub (fun x => ∑ y : Dom, star (Γ x y) * (A ⊙ distProj μ) x y) fun x hx =>
        Finset.sum_eq_zero fun y _ => by simp [Γ, hx]]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hsum_sub (fun y => star (Γ s.1 y) * (A ⊙ distProj μ) s.1 y) fun y hy => by simp [Γ, hy]]
      refine Finset.sum_congr rfl fun t _ => by
        simp [Γ, s.2, t.2, AS, μS, Matrix.hadamard_apply, distProj_apply]
    rw [hobj]
    exact le_csSup (distGamma2_bddAbove hμ hcovA') ⟨Γ, hΓ_feas, rfl⟩

end AvgGamma2Properties

end Papers.arxiv_2610_06835
