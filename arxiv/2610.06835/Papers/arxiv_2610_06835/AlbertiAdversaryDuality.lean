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

public import Papers.arxiv_2610_06835.AlbertiAdversary

/-!
# Section 9.1 (continued): Universal Hardness Certificate for the Alberti Adversary

This module formalizes Lemma 9.2 (`lem:aadv-universal-hardness-cert`) of arXiv:2610.06835:

- `aadv_universal_hardness_cert`: dual characterization
  `\mathrm{AAdv}_\alpha^\mu(f) = \sup_{\Gamma \succ 0, \forall s, \Gamma \succeq I_{f^{-1}(s)}}
   (\log \alpha - \log \langle \Gamma, |\mu\rangle\langle\mu| \rangle) /
   \max_i D_{\max}(\Gamma \circ S_i \| \Gamma)`.
-/

namespace Papers.arxiv_2610_06835

open Matrix Cslib.Quantum Filter
open scoped MatrixOrder ComplexOrder Topology

public section

/-! ### Lemma 9.2 (`lem:aadv-universal-hardness-cert`): Dual characterization of `albertiAdv` -/

section UniversalHardnessCert

/-- Support restriction `Γ' = Γ ⊙ J_S + I_{Σ\S}` preserves `PosDef`, upgrades
`I_S ⊙ I_{f⁻¹(s)} ≤ Γ` to `I_{f⁻¹(s)} ≤ Γ'`, preserves `⟨Γ, |μ⟩⟨μ|⟩`, and does not increase
`maxSignDmax`. -/
private lemma support_restriction_dual_upgrade {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] {inp : Dom → ι → Bool} {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef)
    (hdom : ∀ s : Ω,
      Matrix.diagonal (fun x =>
        @ite ℂ (x ∈ distSupp μ ∧ s ∈ f x) (Classical.propDecidable _) 1 0) ≤ Γ) :
    ∃ Γ' : Matrix Dom Dom ℂ,
      Γ'.PosDef ∧
      (∀ s : Ω, answerProj f s ≤ Γ') ∧
      hsInnerRe Γ' (distProj μ) = hsInnerRe Γ (distProj μ) ∧
      maxSignDmax inp Γ' ≤ maxSignDmax inp Γ := by
  classical
  have hDom_ne : Nonempty Dom := by
    by_contra h
    have h0 : ∑ x : Dom, μ x = 0 := Finset.sum_eq_zero fun x _ => (h ⟨x⟩).elim
    linarith [hμ.2]
  let PS : Matrix Dom Dom ℂ := Matrix.diagonal fun x => if x ∈ distSupp μ then (1 : ℂ) else 0
  let PSc : Matrix Dom Dom ℂ := Matrix.diagonal fun x => if x ∉ distSupp μ then (1 : ℂ) else 0
  let Γ' : Matrix Dom Dom ℂ := Γ ⊙ subIndicator (distSupp μ) + PSc
  have hΓ'_eq : Γ' = PS * Γ * PS + PSc := by
    ext x y
    simp only [Γ', PS, PSc, Matrix.add_apply, Matrix.hadamard_apply, subIndicator_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hx : x ∈ distSupp μ <;> by_cases hy : y ∈ distSupp μ <;> simp [hx, hy]
  have hPS_herm : PSᴴ = PS := by
    ext x y; by_cases hxy : x = y
    · subst hxy; by_cases hx : x ∈ distSupp μ <;> simp [PS, hx]
    · simp [PS, hxy, Ne.symm hxy]
  have hPSc_herm : PScᴴ = PSc := by
    ext x y; by_cases hxy : x = y
    · subst hxy; by_cases hx : x ∈ distSupp μ <;> simp [PSc, hx]
    · simp [PSc, hxy, Ne.symm hxy]
  have hΓ'_herm : Γ'.IsHermitian := by
    rw [hΓ'_eq, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hPS_herm, hPSc_herm, hΓ.isHermitian.eq, Matrix.mul_assoc]
  have hΓ'_pd : Γ'.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hΓ'_herm, fun v hv => ?_⟩
    have hsplit : star v ⬝ᵥ (Γ' *ᵥ v) =
        star (PS *ᵥ v) ⬝ᵥ (Γ *ᵥ (PS *ᵥ v)) + star (PSc *ᵥ v) ⬝ᵥ (PSc *ᵥ v) := by
      rw [hΓ'_eq, Matrix.add_mulVec, dotProduct_add]
      congr 1
      · calc star v ⬝ᵥ ((PS * Γ * PS) *ᵥ v)
            = star v ⬝ᵥ (PS *ᵥ (Γ *ᵥ (PS *ᵥ v))) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (star v ᵥ* PSᴴ) ⬝ᵥ (Γ *ᵥ (PS *ᵥ v)) := by rw [hPS_herm, dotProduct_mulVec]
          _ = star (PS *ᵥ v) ⬝ᵥ (Γ *ᵥ (PS *ᵥ v)) := by rw [Matrix.star_mulVec]
      · have hidem : PSc * PSc = PSc := by
          ext x y; simp only [PSc, Matrix.diagonal_mul_diagonal]
          by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ distSupp μ <;> simp [hx]
          · simp [hxy]
        calc star v ⬝ᵥ (PSc *ᵥ v)
            = star v ⬝ᵥ (PSc *ᵥ (PSc *ᵥ v)) := by rw [Matrix.mulVec_mulVec, hidem]
          _ = (star v ᵥ* PScᴴ) ⬝ᵥ (PSc *ᵥ v) := by rw [hPSc_herm, dotProduct_mulVec]
          _ = star (PSc *ᵥ v) ⬝ᵥ (PSc *ᵥ v) := by rw [Matrix.star_mulVec]
    rw [hsplit]
    have h1_nn : 0 ≤ star (PS *ᵥ v) ⬝ᵥ (Γ *ᵥ (PS *ᵥ v)) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓ.posSemidef).2 (PS *ᵥ v)
    have h2_nn : 0 ≤ star (PSc *ᵥ v) ⬝ᵥ (PSc *ᵥ v) := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp Matrix.PosSemidef.one).2 (PSc *ᵥ v)
      rwa [Matrix.one_mulVec] at h
    by_cases hvS : PS *ᵥ v = 0
    · have hvSc : PSc *ᵥ v ≠ 0 := by
        intro h0; apply hv; ext x
        have h1 := congr_fun hvS x; have h2 := congr_fun h0 x
        simp only [PS, PSc, Matrix.mulVec_diagonal, Pi.zero_apply] at h1 h2
        by_cases hx : x ∈ distSupp μ
        · simpa [hx] using h1
        · simpa [hx] using h2
      have h2_pos : 0 < star (PSc *ᵥ v) ⬝ᵥ (PSc *ᵥ v) := by
        have h := (Matrix.posDef_iff_dotProduct_mulVec.mp Matrix.PosDef.one).2 (x := PSc *ᵥ v) hvSc
        rwa [Matrix.one_mulVec] at h
      exact add_pos_of_nonneg_of_pos h1_nn h2_pos
    · exact add_pos_of_pos_of_nonneg
        ((Matrix.posDef_iff_dotProduct_mulVec.mp hΓ).2 (x := PS *ᵥ v) hvS) h2_nn
  refine ⟨Γ', hΓ'_pd, ?_, ?_, ?_⟩
  · intro s
    let Ps : Matrix Dom Dom ℂ := Matrix.diagonal fun x =>
      @ite ℂ (x ∈ distSupp μ ∧ s ∈ f x) (Classical.propDecidable _) 1 0
    have h1 : Ps ≤ Γ ⊙ subIndicator (distSupp μ) := by
      have hconj := (Matrix.le_iff.mp (hdom s)).conjTranspose_mul_mul_same PS
      rw [Matrix.le_iff]
      have hrew : PSᴴ * (Γ - Ps) * PS = Γ ⊙ subIndicator (distSupp μ) - Ps := by
        ext x y
        simp only [hPS_herm, PS, Ps, Matrix.mul_sub, Matrix.sub_apply,
          Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.hadamard_apply, subIndicator_apply]
        by_cases hxy : x = y
        · subst hxy
          by_cases hx : x ∈ distSupp μ <;> by_cases hs : s ∈ f x <;> simp [hx, hs]
        · by_cases hx : x ∈ distSupp μ <;> by_cases hy : y ∈ distSupp μ <;>
            simp [hx, hy, hxy]
      rwa [hrew] at hconj
    have h2 : answerProj f s ≤ Ps + PSc := by
      rw [Matrix.le_iff]
      have hrew : Ps + PSc - answerProj f s = Matrix.diagonal fun x =>
          if x ∉ distSupp μ ∧ s ∉ f x then (1 : ℂ) else 0 := by
        ext x y; by_cases hxy : x = y
        · subst hxy
          by_cases hx : x ∈ distSupp μ <;> by_cases hs : s ∈ f x <;>
            simp [Ps, PSc, answerProj_apply, hx, hs]
        · simp [Ps, PSc, answerProj_apply, hxy]
      rw [hrew, Matrix.posSemidef_diagonal_iff]
      intro x; split_ifs <;> simp
    exact h2.trans (add_le_add h1 le_rfl)
  · rw [hsInnerRe_def, hsInnerRe_def, hsInner_def, hsInner_def, hΓ'_herm.eq, hΓ.isHermitian.eq]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Γ', PSc, Matrix.add_apply,
      Matrix.hadamard_apply, subIndicator_apply, distProj_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ distSupp μ
    · by_cases hy : y ∈ distSupp μ
      · simp [hx, hy]
      · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ.1 y)
        simp [hx, hy, hy0]
    · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
      simp [hx, hx0]
  · set d := maxSignDmax inp Γ
    have hd_nn : 0 ≤ d := maxSignDmax_nonneg inp hΓ
    have hc_ge1 : 1 ≤ Real.exp d := Real.one_le_exp hd_nn
    rw [← Real.log_exp d, maxSignDmax_le_log_iff inp hΓ'_pd hc_ge1]
    have hΓ_filt : ∀ i : ι, Γ ⊙ signFilterMat inp i ≤ ((Real.exp d : ℝ) : ℂ) • Γ :=
      (maxSignDmax_le_log_iff inp hΓ hc_ge1).mp (by rw [Real.log_exp])
    intro i
    rw [Matrix.le_iff]
    have hrew : ((Real.exp d : ℝ) : ℂ) • Γ' - Γ' ⊙ signFilterMat inp i =
        (((Real.exp d : ℝ) : ℂ) • Γ - Γ ⊙ signFilterMat inp i) ⊙ subIndicator (distSupp μ) +
          (((Real.exp d - 1 : ℝ) : ℂ)) • PSc := by
      ext x y
      simp only [Γ', PSc, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.hadamard_apply, subIndicator_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        by_cases hx : x ∈ distSupp μ <;> simp [signFilterMat_apply, hx]
      · by_cases hx : x ∈ distSupp μ <;> by_cases hy : y ∈ distSupp μ <;>
          simp [hxy, hx, hy]
    rw [hrew]
    have hPSc_psd : PSc.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro x; split_ifs <;> simp
    exact ((Matrix.le_iff.mp (hΓ_filt i)).hadamard (subIndicator_posSemidef _)).add
      (hPSc_psd.smul (Complex.zero_le_real.mpr (by linarith)))

/-- Fixed-`c` minimax step for Lemma 9.2 (combining Steps 2–6):
if `V` is an upper bound on all dual certificates, then for every `c > 1`,
`Real.exp (-V * Real.log c) ≤ sSup_{W ∈ suppWitnessSet f μ} F_c(|μ⟩⟨μ|, (W/α) ⊙ |μ⟩⟨μ|) ^ 2`. -/
private lemma fixed_c_dual_minimax_step {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {α V : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hV_nn : 0 ≤ V)
    (hV_ub : ∀ Γ : Matrix Dom Dom ℂ, Γ.PosDef → (∀ s : Ω, answerProj f s ≤ Γ) →
      (if maxSignDmax inp Γ = 0 then (0 : ℝ)
        else (Real.log α - Real.log (hsInnerRe Γ (distProj μ))) / maxSignDmax inp Γ) ≤ V)
    {c : ℝ} (hc : 1 < c) :
    Real.exp (-V * Real.log c) ≤
      sSup ((fun W : Matrix Dom Dom ℂ =>
        filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
          (signFilterMat inp) ^ 2) '' suppWitnessSet f μ) := by
  classical
  have hDom_ne : Nonempty Dom := by
    by_contra h
    have h0 : ∑ x : Dom, μ x = 0 := Finset.sum_eq_zero fun x _ => (h ⟨x⟩).elim
    linarith [hμ.2]
  have hμ_tr : (distProj μ).trace.re = 1 := by
    simp only [Matrix.trace, Matrix.diag, distProj_apply, Complex.re_sum]
    have h1 : ∑ x : Dom, ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ x) : ℂ)).re = ∑ x : Dom, μ x :=
      Finset.sum_congr rfl fun x _ => by
        rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt (hμ.1 x)]
    rw [h1, hμ.2]
  have hΓμ_pos : ∀ Γ : Matrix Dom Dom ℂ, Γ.PosDef → 0 < hsInnerRe Γ (distProj μ) := fun Γ hΓ =>
    (hsInnerRe_matLog_le_log hΓ (distProj_posSemidef μ) hμ_tr).1
  let L : Set (Matrix Dom Dom ℂ) := suppWitnessSet f μ
  let K : Set (Matrix Dom Dom ℂ) :=
    {Γ | Γ.PosDef ∧ hsInnerRe Γ (distProj μ) = 1 ∧
      ∀ i : ι, Γ ⊙ signFilterMat inp i ≤ (c : ℂ) • Γ}
  have hL_ne : L.Nonempty :=
    ⟨(1 : Matrix Dom Dom ℂ) ⊙ subIndicator (distSupp μ),
      hadamard_subIndicator_mem_suppWitnessSet (one_mem_witnessSet hμ hnonempty)⟩
  have hK_ne : K.Nonempty :=
    ⟨1, Matrix.PosDef.one, by simpa [hsInnerRe_def, hsInner_def] using hμ_tr,
    one_feasible_filteredFidelity (le_of_lt hc) (signFilterMat_isGramMatrix inp)⟩
  have hK_conv : Convex ℝ K := by
    intro Γ₁ hΓ₁ Γ₂ hΓ₂ a b ha hb hab
    have hcomb_pd : (a • Γ₁ + b • Γ₂).PosDef := by
      have ha' : (a • Γ₁).PosSemidef := by
        simpa [Complex.real_smul] using hΓ₁.1.posSemidef.smul (Complex.zero_le_real.mpr ha)
      have hb' : (b • Γ₂).PosSemidef := by
        simpa [Complex.real_smul] using hΓ₂.1.posSemidef.smul (Complex.zero_le_real.mpr hb)
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        simpa [ha0, hb1] using hΓ₂.1
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : (a • Γ₁).PosDef := by
          have ha_c : (0 : ℂ) < (a : ℂ) := Complex.lt_def.mpr ⟨by simpa using ha_pos, by simp⟩
          simpa [Complex.real_smul] using hΓ₁.1.smul ha_c
        exact h1.add_posSemidef hb'
    refine ⟨hcomb_pd, ?_, fun i => ?_⟩
    · rw [hsInnerRe_def, hsInner_add_left, Complex.add_re]
      have h1 : (hsInner (a • Γ₁) (distProj μ)).re = a * hsInnerRe Γ₁ (distProj μ) := by
        rw [show a • Γ₁ = (a : ℂ) • Γ₁ from by ext x y; simp [Complex.real_smul], hsInner_smul_left]
        simp [hsInnerRe_def]
      have h2 : (hsInner (b • Γ₂) (distProj μ)).re = b * hsInnerRe Γ₂ (distProj μ) := by
        rw [show b • Γ₂ = (b : ℂ) • Γ₂ from by ext x y; simp [Complex.real_smul], hsInner_smul_left]
        simp [hsInnerRe_def]
      rw [h1, h2, hΓ₁.2.1, hΓ₂.2.1]; linarith
    · rw [Matrix.le_iff]
      have hrew : (c : ℂ) • (a • Γ₁ + b • Γ₂) - (a • Γ₁ + b • Γ₂) ⊙ signFilterMat inp i =
          (a : ℂ) • ((c : ℂ) • Γ₁ - Γ₁ ⊙ signFilterMat inp i) +
            (b : ℂ) • ((c : ℂ) • Γ₂ - Γ₂ ⊙ signFilterMat inp i) := by
        ext x y; simp [Matrix.hadamard_apply, Complex.real_smul]; ring
      rw [hrew]
      exact ((Matrix.le_iff.mp (hΓ₁.2.2 i)).smul (Complex.zero_le_real.mpr ha)).add
        ((Matrix.le_iff.mp (hΓ₂.2.2 i)).smul (Complex.zero_le_real.mpr hb))
  -- Define payoff h W Γ = ⟨Γ⁻¹, (α⁻¹ • W) ⊙ distProj μ⟩
  let h : Matrix Dom Dom ℂ → Matrix Dom Dom ℂ → ℝ := fun W Γ =>
    hsInnerRe Γ⁻¹ ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
  -- Express F_c(W)^2 = sInf_{Γ ∈ K} h W Γ
  have hF2_eq : ∀ W ∈ L,
      filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
        (signFilterMat inp) ^ 2 = sInf (h W '' K) := by
    intro W hW
    have hWα_psd : ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ).PosSemidef :=
      ((witnessSet_posSemidef hW.1).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
        |>.hadamard (distProj_posSemidef μ)
    have hK_bdd : BddBelow (h W '' K) := ⟨0, by
      rintro _ ⟨Γ, hΓ, rfl⟩
      exact hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ.1).posSemidef hWα_psd⟩
    have hF_nn := filteredFidelity_nonneg (le_of_lt hc) (distProj μ)
      ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat_isGramMatrix inp)
    refine le_antisymm ?_ ?_
    · refine le_csInf (hK_ne.image _) ?_
      rintro _ ⟨Γ, hΓ, rfl⟩
      have h1 := filteredFidelity_le_of_posDef (A := distProj μ)
        (B := (((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (P := signFilterMat inp) hΓ.1 hΓ.2.2
      have h2 := pow_le_pow_left₀ hF_nn h1 2
      have hnn := hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ.1).posSemidef hWα_psd
      rwa [hΓ.2.1, one_mul, Real.sq_sqrt hnn] at h2
    · -- Any feasible Γ ≻ 0 rescales to Γ₁ = t⁻¹ • Γ ∈ K with same product
      have hinf_nn : 0 ≤ sInf (h W '' K) := le_csInf (hK_ne.image _) (by
        rintro _ ⟨Γ, hΓ, rfl⟩
        exact hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ.1).posSemidef hWα_psd)
      suffices hs : Real.sqrt (sInf (h W '' K)) ≤
          filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
            (signFilterMat inp) by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
        rwa [Real.sq_sqrt hinf_nn] at hsq
      refine le_csInf ⟨_, 1, Matrix.PosDef.one,
        one_feasible_filteredFidelity (le_of_lt hc) (signFilterMat_isGramMatrix inp), rfl⟩ ?_
      rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
      let t : ℝ := hsInnerRe Γ (distProj μ)
      have ht_pos : 0 < t := hΓμ_pos Γ hΓ
      let Γ₁ : Matrix Dom Dom ℂ := ((t⁻¹ : ℝ) : ℂ) • Γ
      have hΓ₁_pd : Γ₁.PosDef := hΓ.smul (Complex.pos_iff.mpr ⟨inv_pos.mpr ht_pos, rfl⟩)
      have hΓ₁_mem : Γ₁ ∈ K := by
        refine ⟨hΓ₁_pd, ?_, fun i => ?_⟩
        · simp only [Γ₁, hsInnerRe_def, hsInner_smul_left, Complex.star_def, Complex.conj_ofReal,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact inv_mul_cancel₀ (ne_of_gt ht_pos)
        · rw [Matrix.le_iff]
          have hrew : (c : ℂ) • Γ₁ - Γ₁ ⊙ signFilterMat inp i =
              ((t⁻¹ : ℝ) : ℂ) • ((c : ℂ) • Γ - Γ ⊙ signFilterMat inp i) := by
            ext x y; simp [Γ₁, Matrix.hadamard_apply]; ring
          rw [hrew]
          exact (Matrix.le_iff.mp (hfilt i)).smul
            (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr ht_pos)))
      have hΓ₁_inv : Γ₁⁻¹ = (t : ℂ) • Γ⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        have hmul : Γ * Γ⁻¹ = 1 :=
          Matrix.mul_nonsing_inv Γ (Matrix.isUnit_iff_isUnit_det Γ |>.mp
            (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ))
        simp only [Γ₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (ne_of_gt ht_pos), Complex.ofReal_one, one_smul, hmul]
      have hprod_eq : hsInnerRe Γ (distProj μ) *
          hsInnerRe Γ⁻¹ ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) = h W Γ₁ := by
        simp only [h, hΓ₁_inv, hsInnerRe_def, hsInner_smul_left, Complex.star_def,
          Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, t]
      rw [hprod_eq]
      exact Real.sqrt_le_sqrt (csInf_le hK_bdd ⟨Γ₁, hΓ₁_mem, rfl⟩)
  -- Apply Sion's minimax theorem to h on L × K
  have hL_usc : ∀ Γ ∈ K, UpperSemicontinuousOn (fun W => h W Γ) L := fun Γ _ => by
    have hcont : Continuous fun W : Matrix Dom Dom ℂ => h W Γ := by
      simp only [h, hsInnerRe_def, hsInner_eq_sum, Matrix.hadamard_apply, Matrix.smul_apply]
      fun_prop
    exact hcont.continuousOn.upperSemicontinuousOn
  have hL_qc : ∀ Γ ∈ K, QuasiconcaveOn ℝ L (fun W => h W Γ) := fun Γ _ => by
    refine ConcaveOn.quasiconcaveOn ⟨suppWitnessSet_convex f μ, ?_⟩
    intro W₁ _ W₂ _ a b _ _ _
    have hlin : h (a • W₁ + b • W₂) Γ = a * h W₁ Γ + b * h W₂ Γ := by
      have hrew : ((((α⁻¹ : ℝ) : ℂ) • (a • W₁ + b • W₂)) ⊙ distProj μ) =
          (a : ℂ) • ((((α⁻¹ : ℝ) : ℂ) • W₁) ⊙ distProj μ) +
            (b : ℂ) • ((((α⁻¹ : ℝ) : ℂ) • W₂) ⊙ distProj μ) := by
        ext x y; simp [Matrix.hadamard_apply, Complex.real_smul]; ring
      simp only [h, hrew, hsInnerRe_def, hsInner_add_right, hsInner_smul_right, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    dsimp only
    rw [hlin]
    simp [smul_eq_mul]
  have hK_lsc : ∀ W ∈ L, LowerSemicontinuousOn (fun Γ => h W Γ) K := fun W _ => by
    have hcont : ContinuousOn (fun Γ : Matrix Dom Dom ℂ => h W Γ) K := by
      have h1 : Continuous fun M : Matrix Dom Dom ℂ =>
          hsInnerRe M ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) := by
        simp only [hsInnerRe_def, hsInner_eq_sum]; fun_prop
      exact h1.comp_continuousOn
        (continuousOn_matrix_inv_posDef.mono fun Γ hΓ => hΓ.1)
    exact hcont.lowerSemicontinuousOn
  have hK_qx : ∀ W ∈ L, QuasiconvexOn ℝ K (fun Γ => h W Γ) := fun W hW => by
    have hWα_psd : ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ).PosSemidef :=
      ((witnessSet_posSemidef hW.1).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
        |>.hadamard (distProj_posSemidef μ)
    refine ConvexOn.quasiconvexOn ⟨hK_conv, ?_⟩
    intro Γ₁ hΓ₁ Γ₂ hΓ₂ a b ha hb hab
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have ha1 : a ≤ 1 := by linarith
    have hinv_le := posDef_inv_convex hΓ₁.1 hΓ₂.1 ha ha1
    have hcomb_eq : (a : ℂ) • Γ₁ + ((1 - a : ℝ) : ℂ) • Γ₂ = a • Γ₁ + (1 - a) • Γ₂ := by
      ext x y; simp [Complex.real_smul]
    rw [hcomb_eq] at hinv_le
    have hmono := hsInnerRe_mono_left hinv_le hWα_psd
    have hR : hsInnerRe ((a : ℂ) • Γ₁⁻¹ + ((1 - a : ℝ) : ℂ) • Γ₂⁻¹)
        ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) = a * h W Γ₁ + (1 - a) * h W Γ₂ := by
      simp only [h, hsInnerRe_def, hsInner_add_left, hsInner_smul_left, Complex.add_re,
        Complex.mul_re, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    dsimp only [h, smul_eq_mul]
    exact hmono.trans_eq hR
  have hbdd : ∀ W ∈ L, BddBelow (h W '' K) := fun W hW => ⟨0, by
    rintro _ ⟨Γ, hΓ, rfl⟩
    exact hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ.1).posSemidef
      (((witnessSet_posSemidef hW.1).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
        |>.hadamard (distProj_posSemidef μ))⟩
  have hsion := (sion_minimax_real hL_ne (suppWitnessSet_convex f μ)
    (suppWitnessSet_isCompact f hμ) hK_ne hK_conv hL_usc hL_qc hK_lsc hK_qx hbdd).2
  have hLHS_eq : sSup ((fun W : Matrix Dom Dom ℂ =>
      filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
        (signFilterMat inp) ^ 2) '' L) =
      sSup ((fun W => sInf (h W '' K)) '' L) := by
    congr 1; ext v; simp only [Set.mem_image]
    constructor
    · rintro ⟨W, hW, rfl⟩; exact ⟨W, hW, (hF2_eq W hW).symm⟩
    · rintro ⟨W, hW, rfl⟩; exact ⟨W, hW, hF2_eq W hW⟩
  rw [hLHS_eq, hsion]
  refine le_csInf (hK_ne.image _) ?_
  rintro _ ⟨Γ, hΓ, rfl⟩
  -- For this fixed Γ ∈ K, show exp(-V * log c) ≤ sSup_{W ∈ L} h W Γ
  set MΓ : ℝ := sSup ((fun W => h W Γ) '' L)
  have hMΓ_scale : MΓ = α⁻¹ * sSup ((fun W => hsInnerRe Γ⁻¹ (W ⊙ distProj μ)) '' L) := by
    have hsmul : ∀ W : Matrix Dom Dom ℂ, h W Γ = α⁻¹ * hsInnerRe Γ⁻¹ (W ⊙ distProj μ) := fun W => by
      have hrew : ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) = ((α⁻¹ : ℝ) : ℂ) • (W ⊙ distProj μ) := by
        ext x y; simp [Matrix.hadamard_apply, mul_assoc]
      simp only [h, hrew, hsInnerRe_def, hsInner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hcont_hs : Continuous fun W : Matrix Dom Dom ℂ => hsInnerRe Γ⁻¹ (W ⊙ distProj μ) := by
      simp only [hsInnerRe_def, hsInner_eq_sum, Matrix.hadamard_apply]; fun_prop
    have hbdd_hs : BddAbove ((fun W => hsInnerRe Γ⁻¹ (W ⊙ distProj μ)) '' L) :=
      ((suppWitnessSet_isCompact f hμ).image hcont_hs).bddAbove
    have hbdd_h : BddAbove ((fun W => h W Γ) '' L) := by
      obtain ⟨B, hB⟩ := hbdd_hs
      refine ⟨α⁻¹ * B, ?_⟩
      rintro _ ⟨W, hW, rfl⟩
      dsimp only
      rw [hsmul W]
      exact mul_le_mul_of_nonneg_left (hB ⟨W, hW, rfl⟩) (le_of_lt (inv_pos.mpr hα0))
    dsimp only [MΓ]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hL_ne.image _) ?_
      rintro _ ⟨W, hW, rfl⟩
      dsimp only
      rw [hsmul W]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd_hs ⟨W, hW, rfl⟩) (le_of_lt (inv_pos.mpr hα0))
    · have hle : sSup ((fun W => hsInnerRe Γ⁻¹ (W ⊙ distProj μ)) '' L) ≤
          α * sSup ((fun W => h W Γ) '' L) := by
        refine csSup_le (hL_ne.image _) ?_
        rintro _ ⟨W, hW, rfl⟩
        have h1 : α⁻¹ * hsInnerRe Γ⁻¹ (W ⊙ distProj μ) ≤ sSup ((fun W => h W Γ) '' L) := by
          rw [← hsmul W]; exact le_csSup hbdd_h ⟨W, hW, rfl⟩
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hα0)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hα0), one_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left hle (le_of_lt (inv_pos.mpr hα0))
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hα0), one_mul] at h3
  let P : Ω → Matrix Dom Dom ℂ := fun s =>
    Matrix.diagonal fun x =>
      @ite ℂ (x ∈ distSupp μ ∧ s ∈ f x) (Classical.propDecidable _) 1 0
  set m : ℝ := sSup ((fun s : Ω => opNorm (P s * Γ⁻¹ * P s)) '' Set.univ)
  have hm_eq : sSup ((fun W => hsInnerRe Γ⁻¹ (W ⊙ distProj μ)) '' L) = m :=
    sSup_suppWitnessSet_hsInnerRe_eq_max_opNorm hnonempty hμ hΓ.1
  have hMΓ_eq : MΓ = α⁻¹ * m := by rw [hMΓ_scale, hm_eq]
  have hm_pos : 0 < m := by
    rw [← hm_eq]
    have ⟨W₀, hW₀⟩ := hL_ne
    have hW₀_tr : (W₀ ⊙ distProj μ).trace.re = 1 := by
      rw [witnessSet_trace_distProj hW₀.1]; simp
    have hpos := (hsInnerRe_matLog_le_log (posDef_inv hΓ.1)
      ((witnessSet_posSemidef hW₀.1).hadamard (distProj_posSemidef μ)) hW₀_tr).1
    have hbdd_W : BddAbove ((fun W => hsInnerRe Γ⁻¹ (W ⊙ distProj μ)) '' L) := by
      obtain ⟨W_max, _, hmax⟩ := (hL_usc Γ hΓ).exists_isMaxOn hL_ne (suppWitnessSet_isCompact f hμ)
      refine ⟨α * h W_max Γ, ?_⟩
      rintro _ ⟨W, hW, rfl⟩
      have h1 : h W Γ ≤ h W_max Γ := hmax hW
      have hrew : ∀ U : Matrix Dom Dom ℂ, h U Γ = α⁻¹ * hsInnerRe Γ⁻¹ (U ⊙ distProj μ) :=
        fun U => by
        have hr : ((((α⁻¹ : ℝ) : ℂ) • U) ⊙ distProj μ) = ((α⁻¹ : ℝ) : ℂ) • (U ⊙ distProj μ) := by
          ext x y; simp [Matrix.hadamard_apply, mul_assoc]
        simp only [h, hr, hsInnerRe_def, hsInner_smul_right, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hrew W] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hα0)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hα0), one_mul] at hmul
    exact lt_of_lt_of_le hpos (le_csSup hbdd_W ⟨W₀, hW₀, rfl⟩)
  have hMΓ_pos : 0 < MΓ := by rw [hMΓ_eq]; exact mul_pos (inv_pos.mpr hα0) hm_pos
  by_cases hM_ge1 : 1 ≤ MΓ
  · exact (Real.exp_le_one_iff.mpr (by nlinarith [Real.log_pos hc])).trans hM_ge1
  push Not at hM_ge1
  -- Since MΓ < 1, rescale Γ₁ = m • Γ and upgrade via support_restriction_dual_upgrade
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc
  have hdΓ_le : maxSignDmax inp Γ ≤ Real.log c :=
    (maxSignDmax_le_log_iff inp hΓ.1 (le_of_lt hc)).mpr hΓ.2.2
  let Γ₁ : Matrix Dom Dom ℂ := (m : ℂ) • Γ
  have hΓ₁_pd : Γ₁.PosDef := hΓ.1.smul (Complex.pos_iff.mpr ⟨hm_pos, rfl⟩)
  have hΓ₁_dom : ∀ s : Ω, P s ≤ Γ₁ := fun s => by
    refine (@opNorm_diagProj_inv_le_one_iff _ _ _ _ hΓ₁_pd _
      (fun _ => Classical.propDecidable _)).mp ?_
    have hΓ₁_inv : Γ₁⁻¹ = ((m⁻¹ : ℝ) : ℂ) • Γ⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      have hmul : Γ * Γ⁻¹ = 1 :=
        Matrix.mul_nonsing_inv Γ (Matrix.isUnit_iff_isUnit_det Γ |>.mp
          (hΓ.1.posSemidef.posDef_iff_isUnit.mp hΓ.1))
      simp only [Γ₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt hm_pos), Complex.ofReal_one, one_smul, hmul]
    have hscale : P s * Γ₁⁻¹ * P s = ((m⁻¹ : ℝ) : ℂ) • (P s * Γ⁻¹ * P s) := by
      rw [hΓ₁_inv, Matrix.mul_smul, Matrix.smul_mul]
    rw [hscale, opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
    have hle_m : opNorm (P s * Γ⁻¹ * P s) ≤ m :=
      le_csSup ((Set.finite_univ.image _).bddAbove) ⟨s, Set.mem_univ s, rfl⟩
    calc m⁻¹ * opNorm (P s * Γ⁻¹ * P s) ≤ m⁻¹ * m :=
          mul_le_mul_of_nonneg_left hle_m (le_of_lt (inv_pos.mpr hm_pos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hm_pos)
  obtain ⟨Γ', hΓ'_pd, hΓ'_dom, hΓ'_inner, hΓ'_dmax⟩ :=
    support_restriction_dual_upgrade (inp := inp) hμ hΓ₁_pd hΓ₁_dom
  have hΓ₁_inner : hsInnerRe Γ₁ (distProj μ) = m := by
    simp only [Γ₁, hsInnerRe_def, hsInner_smul_left, Complex.star_def, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [show (hsInner Γ (distProj μ)).re = hsInnerRe Γ (distProj μ) from rfl, hΓ.2.1, mul_one]
  rw [hΓ₁_inner] at hΓ'_inner
  rw [maxSignDmax_smul inp hm_pos] at hΓ'_dmax
  -- Show maxSignDmax inp Γ' > 0 (since otherwise Γ' is diagonal and m ≥ 1 ≥ α, contradicting MΓ <
  -- 1)
  have hd'_pos : 0 < maxSignDmax inp Γ' := by
    refine lt_of_le_of_ne (maxSignDmax_nonneg inp hΓ'_pd) ?_
    intro h0
    have hdiag := eq_zero_of_ne_of_maxSignDmax_eq_zero hinj hΓ'_pd h0.symm
    have hdiag_ge1 : ∀ x : Dom, 1 ≤ (Γ' x x).re := fun x => by
      obtain ⟨s, hs⟩ := hnonempty x
      have hq := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (Matrix.le_iff.mp (hΓ'_dom s))).2 (Pi.single x 1))).1
      have heq : star (Pi.single x (1 : ℂ)) ⬝ᵥ ((Γ' - answerProj f s) *ᵥ Pi.single x 1) =
          Γ' x x - 1 := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply, answerProj_apply, hs]
      rw [heq, Complex.sub_re, Complex.one_re] at hq
      linarith
    have hm_ge1 : 1 ≤ m := by
      rw [← hΓ'_inner, hsInnerRe_def, hsInner_def, hΓ'_pd.isHermitian.eq, Matrix.trace,
        Complex.re_sum]
      have hterm : ∀ x : Dom, (∑ y : Dom, Γ' x y * distProj μ y x).re = μ x * (Γ' x x).re := by
        intro x
        rw [Finset.sum_eq_single x]
        · simp only [distProj_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x),
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
        · intro y _ hyx; rw [hdiag x y (Ne.symm hyx), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsum_eq : ∑ x : Dom, ((Γ' * distProj μ).diag x).re = ∑ x : Dom, μ x * (Γ' x x).re :=
        Finset.sum_congr rfl fun x _ => by
          simpa [Matrix.diag_apply, Matrix.mul_apply] using hterm x
      rw [hsum_eq, ← hμ.2]
      exact Finset.sum_le_sum fun x _ => by nlinarith [hμ.1 x, hdiag_ge1 x]
    have h1 : 1 ≤ MΓ := by
      rw [hMΓ_eq]
      have : α ≤ m := hα1.trans hm_ge1
      exact (one_le_div hα0).mpr this |>.trans_eq (div_eq_inv_mul m α)
    linarith
  have hcert := hV_ub Γ' hΓ'_pd hΓ'_dom
  simp only [ne_of_gt hd'_pos, ↓reduceIte, hΓ'_inner] at hcert
  have hnum_pos : 0 < Real.log α - Real.log m := by
    have hlogM : Real.log MΓ = Real.log m - Real.log α := by
      rw [hMΓ_eq, Real.log_mul (ne_of_gt (inv_pos.mpr hα0)) (ne_of_gt hm_pos), Real.log_inv]
      ring
    have hlt0 : Real.log MΓ < 0 := Real.log_neg hMΓ_pos hM_ge1
    linarith
  have hratio_le : (Real.log α - Real.log m) / Real.log c ≤ V := by
    calc (Real.log α - Real.log m) / Real.log c
        ≤ (Real.log α - Real.log m) / maxSignDmax inp Γ' :=
          div_le_div_of_nonneg_left (le_of_lt hnum_pos) hd'_pos (hΓ'_dmax.trans hdΓ_le)
      _ ≤ V := hcert
  have hlog_ge : -V * Real.log c ≤ Real.log MΓ := by
    have hlogM : Real.log MΓ = Real.log m - Real.log α := by
      rw [hMΓ_eq, Real.log_mul (ne_of_gt (inv_pos.mpr hα0)) (ne_of_gt hm_pos), Real.log_inv]
      ring
    have hmul := (div_le_iff₀ hlogc_pos).mp hratio_le
    linarith
  calc Real.exp (-V * Real.log c) ≤ Real.exp (Real.log MΓ) := Real.exp_le_exp.mpr hlog_ge
    _ = MΓ := Real.exp_log hMΓ_pos

/-- Weak duality for Lemma 9.2: any feasible dual certificate `Γ ≻ 0` with
`∀ s, answerProj f s ≤ Γ` lower-bounds `albertiAdv inp f μ α`. -/
lemma le_albertiAdv_of_dual_cert {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef) (hdom : ∀ s : Ω, answerProj f s ≤ Γ) :
    (if maxSignDmax inp Γ = 0 then 0
      else (Real.log α - Real.log (hsInnerRe Γ (distProj μ))) / maxSignDmax inp Γ) ≤
      albertiAdv inp f μ α := by
  classical
  have hDom_ne : Nonempty Dom := by
    by_contra h
    have h0 : ∑ x : Dom, μ x = 0 := Finset.sum_eq_zero fun x _ => (h ⟨x⟩).elim
    linarith [hμ.2]
  by_cases hd0 : maxSignDmax inp Γ = 0
  · simp only [hd0, ↓reduceIte]; exact albertiAdv_nonneg inp f μ hα0
  simp only [hd0, ↓reduceIte]
  have hd_pos : 0 < maxSignDmax inp Γ :=
    lt_of_le_of_ne (maxSignDmax_nonneg inp hΓ) (Ne.symm hd0)
  obtain ⟨W, hW_mem, hW_att⟩ := albertiAdv_attained hinj hnonempty hμ hα0 hα1
  let c : ℝ := Real.exp (maxSignDmax inp Γ)
  have hc_gt1 : 1 < c := Real.one_lt_exp_iff.mpr hd_pos
  have hΓ_filt : ∀ i : ι, Γ ⊙ signFilterMat inp i ≤ (c : ℂ) • Γ :=
    (maxSignDmax_le_log_iff inp hΓ (le_of_lt hc_gt1)).mp (by simp [c])
  have hc_le := (distDelta2_le_coe_iff inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)
    (albertiAdv inp f μ α)).mp (le_of_eq hW_att) c hc_gt1
  dsimp only at hc_le
  have hA1 : allOnes Dom ⊙ distProj μ = distProj μ := by
    ext x y; simp [Matrix.hadamard_apply, allOnes_apply]
  rw [hA1] at hc_le
  have hF_le := filteredFidelity_le_of_posDef (A := distProj μ)
    (B := (((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (P := signFilterMat inp) hΓ hΓ_filt
  have hW_inner_le : hsInnerRe Γ⁻¹ (W ⊙ distProj μ) ≤ 1 := by
    let P : Ω → Matrix Dom Dom ℂ := fun s =>
      Matrix.diagonal fun x =>
        @ite ℂ (x ∈ distSupp μ ∧ s ∈ f x) (Classical.propDecidable _) 1 0
    have hPs_le : ∀ s : Ω, P s ≤ Γ := fun s => by
      refine le_trans ?_ (hdom s)
      rw [Matrix.le_iff]
      have hrew : answerProj f s - P s =
          Matrix.diagonal fun x => if x ∉ distSupp μ ∧ s ∈ f x then (1 : ℂ) else 0 := by
        ext x y; by_cases hxy : x = y
        · subst hxy; by_cases hx : x ∈ distSupp μ <;> by_cases hs : s ∈ f x <;>
            simp [P, answerProj_apply, hx, hs]
        · simp [P, answerProj_apply, hxy]
      rw [hrew, Matrix.posSemidef_diagonal_iff]
      intro x; split_ifs <;> simp
    have hop_le : ∀ s : Ω, opNorm (P s * Γ⁻¹ * P s) ≤ 1 := fun s =>
      (@opNorm_diagProj_inv_le_one_iff _ _ _ _ hΓ _
        (fun _ => Classical.propDecidable _)).mpr (hPs_le s)
    have hsSup_eq := sSup_suppWitnessSet_hsInnerRe_eq_max_opNorm hnonempty hμ hΓ
    have hΩ_ne : Nonempty Ω := by
      obtain ⟨x₀⟩ := hDom_ne; obtain ⟨s₀, _⟩ := hnonempty x₀; exact ⟨s₀⟩
    have hR_ne : ((fun s : Ω => opNorm (P s * Γ⁻¹ * P s)) '' Set.univ).Nonempty := by
      obtain ⟨s₀⟩ := hΩ_ne; exact ⟨_, s₀, Set.mem_univ s₀, rfl⟩
    have hR_le1 : sSup ((fun s : Ω => opNorm (P s * Γ⁻¹ * P s)) '' Set.univ) ≤ 1 :=
      csSup_le hR_ne (by rintro _ ⟨s, _, rfl⟩; exact hop_le s)
    have hL_bdd : BddAbove ((fun U => hsInnerRe Γ⁻¹ (U ⊙ distProj μ)) '' suppWitnessSet f μ) := by
      have hcont : Continuous fun U : Matrix Dom Dom ℂ => hsInnerRe Γ⁻¹ (U ⊙ distProj μ) := by
        simp only [hsInnerRe_def, hsInner_eq_sum, Matrix.hadamard_apply]; fun_prop
      exact ((suppWitnessSet_isCompact f hμ).image hcont).bddAbove
    exact (le_csSup hL_bdd ⟨W, hW_mem, rfl⟩).trans (hsSup_eq.trans_le hR_le1)
  have hWα_inner : hsInnerRe Γ⁻¹ ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) ≤ α⁻¹ := by
    have hrew : ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) = ((α⁻¹ : ℝ) : ℂ) • (W ⊙ distProj μ) := by
      ext x y; simp [Matrix.hadamard_apply, mul_assoc]
    rw [hrew, hsInnerRe_def, hsInner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im,
      zero_mul, sub_zero]
    exact (mul_le_mul_of_nonneg_left hW_inner_le (le_of_lt (inv_pos.mpr hα0))).trans_eq
      (mul_one _)
  have hμ_tr : (distProj μ).trace.re = 1 := by
    simp only [Matrix.trace, Matrix.diag, distProj_apply, Complex.re_sum]
    have h1 : ∑ x : Dom, ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ x) : ℂ)).re = ∑ x : Dom, μ x :=
      Finset.sum_congr rfl fun x _ => by
        rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt (hμ.1 x)]
    rw [h1, hμ.2]
  have hΓμ_pos : 0 < hsInnerRe Γ (distProj μ) :=
    (hsInnerRe_matLog_le_log hΓ (distProj_posSemidef μ) hμ_tr).1
  have hF_pos : 0 < filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
      (signFilterMat inp) :=
    lt_of_le_of_ne (filteredFidelity_nonneg (le_of_lt hc_gt1) _ _
      (signFilterMat_isGramMatrix inp)) (Ne.symm hc_le.1)
  have hF_ub : filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
      (signFilterMat inp) ≤ Real.sqrt (hsInnerRe Γ (distProj μ) * α⁻¹) :=
    hF_le.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hWα_inner (le_of_lt hΓμ_pos)))
  have hlog_le : Real.log (filteredFidelity c (distProj μ)
        ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp)) ≤
      (Real.log (hsInnerRe Γ (distProj μ)) - Real.log α) / 2 := by
    have h := Real.log_le_log hF_pos hF_ub
    rw [Real.log_sqrt (le_of_lt (mul_pos hΓμ_pos (inv_pos.mpr hα0))),
      Real.log_mul (ne_of_gt hΓμ_pos) (ne_of_gt (inv_pos.mpr hα0)), Real.log_inv] at h
    linarith
  have hlogc_eq : Real.log c = maxSignDmax inp Γ := Real.log_exp _
  rw [hlogc_eq] at hc_le
  calc (Real.log α - Real.log (hsInnerRe Γ (distProj μ))) / maxSignDmax inp Γ
      ≤ (-2 * Real.log (filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
          (signFilterMat inp))) / maxSignDmax inp Γ :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hd_pos)
    _ ≤ albertiAdv inp f μ α := hc_le.2

/-- Helper: `F_c(|μ⟩⟨μ|, (α⁻¹ • W) ⊙ |μ⟩⟨μ| | {S_i}) > 0` for `W ∈ suppWitnessSet f μ`, `c > 1`. -/
private lemma aadv_filteredFidelity_pos {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Finite ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {α c : ℝ} (hα0 : 0 < α) (hc : 1 < c)
    {W : Matrix Dom Dom ℂ} (hW : W ∈ suppWitnessSet f μ) :
    0 < filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
      (signFilterMat inp) := by
  have hWα_psd : ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ).PosSemidef :=
    ((witnessSet_posSemidef hW.1).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
      |>.hadamard (distProj_posSemidef μ)
  refine lt_of_le_of_ne (filteredFidelity_nonneg (le_of_lt hc) _ _
    (signFilterMat_isGramMatrix inp)) ?_
  intro h0
  have hdisj : distProj μ ⊙ ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) = 0 :=
    (filteredFidelity_signFilter_eq_zero_iff hinj hc
      (distProj_posSemidef μ) hWα_psd).mp h0.symm
  have htr : ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ).trace = ((α⁻¹ : ℝ) : ℂ) := by
    have hrew : ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) = ((α⁻¹ : ℝ) : ℂ) • (W ⊙ distProj μ) := by
      ext x y; simp [Matrix.hadamard_apply, mul_assoc]
    rw [hrew, Matrix.trace_smul, witnessSet_trace_distProj hW.1, smul_eq_mul, mul_one]
  have htr0 : ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ).trace = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hx : distProj μ x x * ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) x x = 0 := by
      rw [← Matrix.hadamard_apply, hdisj]; rfl
    rcases mul_eq_zero.mp hx with hxA | hxB
    · simp only [distProj_apply] at hxA
      have hx0 : μ x = 0 := by
        have h := mul_self_eq_zero.mp hxA
        have h' : Real.sqrt (μ x) = 0 := Complex.ofReal_eq_zero.mp h
        exact le_antisymm ((Real.sqrt_eq_zero (hμ.1 x)).mp h' ▸ le_rfl) (hμ.1 x)
      simp [Matrix.diag_apply, Matrix.hadamard_apply, distProj_apply, hx0]
    · exact hxB
  rw [htr0] at htr
  exact (inv_ne_zero (ne_of_gt hα0)) (Complex.ofReal_eq_zero.mp htr.symm)

/-- Helper: continuity in `W` of `W ↦ F_c(|μ⟩⟨μ|, (α⁻¹ • W) ⊙ |μ⟩⟨μ| | {S_i})` on
`suppWitnessSet f μ`. -/
private lemma aadv_filteredFidelity_continuousOn_W {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Finite ι] [Fintype Ω]
    {inp : Dom → ι → Bool} {f : Dom → Set Ω} {μ : Dom → ℝ}
    {α c : ℝ} (hα0 : 0 < α) (hc : 1 < c) :
    ContinuousOn (fun W : Matrix Dom Dom ℂ =>
      filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
        (signFilterMat inp)) (suppWitnessSet f μ) := by
  let φ : Matrix Dom Dom ℂ → (Matrix Dom Dom ℂ × Matrix Dom Dom ℂ) × ℝ :=
    fun W => ((distProj μ, (((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ), c)
  have hφ_cont : Continuous φ := by
    refine Continuous.prodMk (Continuous.prodMk continuous_const ?_) continuous_const
    exact continuous_pi fun x => continuous_pi fun y =>
      (continuous_const.mul ((continuous_apply y).comp
        (continuous_apply (A := fun _ : Dom => Dom → ℂ) x))).mul continuous_const
  have hφ_maps : Set.MapsTo φ (suppWitnessSet f μ)
      {p | p.1.1.PosSemidef ∧ p.1.2.PosSemidef ∧ 1 < p.2} :=
    fun W hW => ⟨distProj_posSemidef μ,
      ((witnessSet_posSemidef hW.1).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
        |>.hadamard (distProj_posSemidef μ), hc⟩
  intro W hW
  exact (continuousOn_filteredFidelity (signFilterMat_isGramMatrix inp) (φ W) (hφ_maps hW)).comp
    hφ_cont.continuousWithinAt hφ_maps

/-- Helper: continuity in `r ∈ (0, ∞)` of `r ↦ 2 * r * log F_{exp(1/r)}(...)`. -/
private lemma aadv_payoff_continuousOn_r {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Finite ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {α : ℝ} (hα0 : 0 < α) {W : Matrix Dom Dom ℂ} (hW : W ∈ suppWitnessSet f μ) :
    ContinuousOn (fun r : ℝ => 2 * r * Real.log (filteredFidelity (Real.exp (1 / r))
      (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp)))
      (Set.Ioi (0 : ℝ)) := by
  let φ : ℝ → (Matrix Dom Dom ℂ × Matrix Dom Dom ℂ) × ℝ :=
    fun r => ((distProj μ, (((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ), Real.exp (1 / r))
  have hφ_cont : ContinuousOn φ (Set.Ioi (0 : ℝ)) :=
    ContinuousOn.prodMk continuousOn_const
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun r hr => ne_of_gt hr))
  have hφ_maps : Set.MapsTo φ (Set.Ioi (0 : ℝ))
      {p | p.1.1.PosSemidef ∧ p.1.2.PosSemidef ∧ 1 < p.2} := fun r hr =>
    ⟨distProj_posSemidef μ,
      ((witnessSet_posSemidef hW.1).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
        |>.hadamard (distProj_posSemidef μ), Real.one_lt_exp_iff.mpr (div_pos one_pos hr)⟩
  have hF_cont : ContinuousOn (fun r => filteredFidelity (Real.exp (1 / r)) (distProj μ)
      ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp)) (Set.Ioi (0 : ℝ)) := fun r hr =>
    (continuousOn_filteredFidelity (signFilterMat_isGramMatrix inp) (φ r) (hφ_maps hr)).comp
      (hφ_cont r hr) hφ_maps
  exact (continuousOn_const.mul continuousOn_id).mul
    (hF_cont.log fun r hr => ne_of_gt (aadv_filteredFidelity_pos hinj hμ hα0
      (Real.one_lt_exp_iff.mpr (div_pos one_pos hr)) hW))

/-- Helper: concavity in `W` on `suppWitnessSet f μ` of `W ↦ 2 * r * log F_{exp(1/r)}(...)`. -/
private lemma aadv_payoff_concaveOn_W {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Finite ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {α r : ℝ} (hα0 : 0 < α) (hr : 0 < r) :
    ConcaveOn ℝ (suppWitnessSet f μ) (fun W => 2 * r * Real.log (filteredFidelity
      (Real.exp (1 / r)) (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
      (signFilterMat inp))) := by
  have hc : 1 < Real.exp (1 / r) := Real.one_lt_exp_iff.mpr (by positivity)
  refine ⟨suppWitnessSet_convex f μ, fun W₁ hW₁ W₂ hW₂ a b ha hb hab => ?_⟩
  have hB₁ : ((((α⁻¹ : ℝ) : ℂ) • W₁) ⊙ distProj μ).PosSemidef :=
    ((witnessSet_posSemidef hW₁.1).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
      |>.hadamard (distProj_posSemidef μ)
  have hB₂ : ((((α⁻¹ : ℝ) : ℂ) • W₂) ⊙ distProj μ).PosSemidef :=
    ((witnessSet_posSemidef hW₂.1).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
      |>.hadamard (distProj_posSemidef μ)
  have hF₁_pos := aadv_filteredFidelity_pos hinj hμ hα0 hc hW₁
  have hF₂_pos := aadv_filteredFidelity_pos hinj hμ hα0 hc hW₂
  have hconc := filteredFidelity_joint_concave hc (distProj_posSemidef μ) (distProj_posSemidef μ)
    hB₁ hB₂ (signFilterMat_isGramMatrix inp) ha (by linarith)
  have hb_eq : 1 - a = b := by linarith
  rw [hb_eq] at hconc
  have hA_comb : (a : ℂ) • distProj μ + (b : ℂ) • distProj μ = distProj μ := by
    ext x y; simp [← add_mul, ← Complex.ofReal_add, hab]
  have hB_comb : (a : ℂ) • ((((α⁻¹ : ℝ) : ℂ) • W₁) ⊙ distProj μ) +
      (b : ℂ) • ((((α⁻¹ : ℝ) : ℂ) • W₂) ⊙ distProj μ) =
      (((α⁻¹ : ℝ) : ℂ) • (a • W₁ + b • W₂)) ⊙ distProj μ := by
    ext x y; simp [Matrix.hadamard_apply, Complex.real_smul]; ring
  rw [hA_comb, hB_comb] at hconc
  have hcomb_pos : 0 < a * filteredFidelity (Real.exp (1 / r)) (distProj μ)
      ((((α⁻¹ : ℝ) : ℂ) • W₁) ⊙ distProj μ) (signFilterMat inp) +
      b * filteredFidelity (Real.exp (1 / r)) (distProj μ)
      ((((α⁻¹ : ℝ) : ℂ) • W₂) ⊙ distProj μ) (signFilterMat inp) := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hF₂_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hF₁_pos)
        (mul_nonneg hb (le_of_lt hF₂_pos))
  have hlog_conc : a * Real.log (filteredFidelity (Real.exp (1 / r)) (distProj μ)
        ((((α⁻¹ : ℝ) : ℂ) • W₁) ⊙ distProj μ) (signFilterMat inp)) +
      b * Real.log (filteredFidelity (Real.exp (1 / r)) (distProj μ)
        ((((α⁻¹ : ℝ) : ℂ) • W₂) ⊙ distProj μ) (signFilterMat inp)) ≤
      Real.log (filteredFidelity (Real.exp (1 / r)) (distProj μ)
        ((((α⁻¹ : ℝ) : ℂ) • (a • W₁ + b • W₂)) ⊙ distProj μ) (signFilterMat inp)) := by
    set x := filteredFidelity (Real.exp (1 / r)) (distProj μ)
      ((((α⁻¹ : ℝ) : ℂ) • W₁) ⊙ distProj μ) (signFilterMat inp)
    set y := filteredFidelity (Real.exp (1 / r)) (distProj μ)
      ((((α⁻¹ : ℝ) : ℂ) • W₂) ⊙ distProj μ) (signFilterMat inp)
    set z := a * x + b * y
    have h1 : Real.log x - Real.log z ≤ x / z - 1 := by
      rw [← Real.log_div (ne_of_gt hF₁_pos) (ne_of_gt hcomb_pos)]
      exact Real.log_le_sub_one_of_pos (div_pos hF₁_pos hcomb_pos)
    have h2 : Real.log y - Real.log z ≤ y / z - 1 := by
      rw [← Real.log_div (ne_of_gt hF₂_pos) (ne_of_gt hcomb_pos)]
      exact Real.log_le_sub_one_of_pos (div_pos hF₂_pos hcomb_pos)
    have hsum : a * (x / z - 1) + b * (y / z - 1) = 0 := by
      have hz_ne : z ≠ 0 := ne_of_gt hcomb_pos
      have hnum : a * x + b * y = z := rfl
      calc a * (x / z - 1) + b * (y / z - 1) = (a * x + b * y) / z - (a + b) := by ring
        _ = z / z - 1 := by rw [hnum, hab]
        _ = 0 := by rw [div_self hz_ne, sub_self]
    have hj : a * Real.log x + b * Real.log y ≤ Real.log z := by
      have hm1 := mul_le_mul_of_nonneg_left h1 ha
      have hm2 := mul_le_mul_of_nonneg_left h2 hb
      have hcomb : a * (Real.log x - Real.log z) + b * (Real.log y - Real.log z) ≤ 0 := by
        linarith
      have hrew : a * (Real.log x - Real.log z) + b * (Real.log y - Real.log z) =
          a * Real.log x + b * Real.log y - (a + b) * Real.log z := by ring
      rw [hrew, hab, one_mul] at hcomb
      linarith
    exact hj.trans (Real.log_le_log hcomb_pos hconc)
  dsimp only [smul_eq_mul]
  nlinarith

/-- Helper: convexity in `r ∈ (0, ∞)` of `r ↦ 2 * r * log F_{exp(1/r)}(...)` via log-log
convexity of `F_c` and the perspective trick. -/
private lemma aadv_payoff_convexOn_r {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Finite ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {α : ℝ} (hα0 : 0 < α) {W : Matrix Dom Dom ℂ} (hW : W ∈ suppWitnessSet f μ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun r => 2 * r * Real.log (filteredFidelity
      (Real.exp (1 / r)) (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
      (signFilterMat inp))) := by
  have hB : ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ).PosSemidef :=
    ((witnessSet_posSemidef hW.1).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
      |>.hadamard (distProj_posSemidef μ)
  refine ⟨convex_Ioi 0, fun r₁ hr₁ r₂ hr₂ a b ha hb hab => ?_⟩
  have hr₁_pos : 0 < r₁ := hr₁
  have hr₂_pos : 0 < r₂ := hr₂
  have hr_pos : 0 < a * r₁ + b * r₂ := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hr₂_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hr₁_pos)
        (mul_nonneg hb (le_of_lt hr₂_pos))
  let r : ℝ := a * r₁ + b * r₂
  let lam : ℝ := b * r₂ / r
  have hlam0 : 0 ≤ lam := div_nonneg (mul_nonneg hb (le_of_lt hr₂_pos)) (le_of_lt hr_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hr_pos).mpr (by nlinarith)
  have h1mlam : 1 - lam = a * r₁ / r := by
    dsimp only [lam, r]; have hne : a * r₁ + b * r₂ ≠ 0 := ne_of_gt hr_pos; field_simp; ring
  have hc₁ : 1 < Real.exp (1 / r₁) := Real.one_lt_exp_iff.mpr (by positivity)
  have hc₂ : 1 < Real.exp (1 / r₂) := Real.one_lt_exp_iff.mpr (by positivity)
  have hll := filteredFidelity_log_log_convex hc₁ hc₂ hlam0 hlam1
    (distProj_posSemidef μ) hB (signFilterMat_isGramMatrix inp)
  have hexp_eq : (Real.exp (1 / r₁)) ^ (1 - lam) * (Real.exp (1 / r₂)) ^ lam =
      Real.exp (1 / r) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1; rw [h1mlam]; dsimp only [lam]
    have hr1_ne : r₁ ≠ 0 := ne_of_gt hr₁_pos
    have hr2_ne : r₂ ≠ 0 := ne_of_gt hr₂_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    calc (1 / r₁) * (a * r₁ / r) + (1 / r₂) * (b * r₂ / r) = (a + b) / r := by field_simp
      _ = 1 / r := by rw [hab]
  rw [hexp_eq] at hll
  have hF_pos := aadv_filteredFidelity_pos hinj hμ hα0
    (Real.one_lt_exp_iff.mpr (div_pos one_pos hr_pos)) hW
  have hF₁_pos := aadv_filteredFidelity_pos hinj hμ hα0 hc₁ hW
  have hF₂_pos := aadv_filteredFidelity_pos hinj hμ hα0 hc₂ hW
  have hlog := Real.log_le_log hF_pos hll
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hF₁_pos _))
    (ne_of_gt (Real.rpow_pos_of_pos hF₂_pos _)), Real.log_rpow hF₁_pos, Real.log_rpow hF₂_pos,
    h1mlam] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 2 * r)
  have hsimp : 2 * r * (a * r₁ / r * Real.log (filteredFidelity (Real.exp (1 / r₁)) (distProj μ)
        ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp)) +
      lam * Real.log (filteredFidelity (Real.exp (1 / r₂)) (distProj μ)
        ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp))) =
      a * (2 * r₁ * Real.log (filteredFidelity (Real.exp (1 / r₁)) (distProj μ)
        ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp))) +
      b * (2 * r₂ * Real.log (filteredFidelity (Real.exp (1 / r₂)) (distProj μ)
        ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp))) := by
    dsimp only [lam]; have hr_ne : r ≠ 0 := ne_of_gt hr_pos; field_simp
  dsimp only [smul_eq_mul]
  linarith

/-- Lemma 9.2 (`lem:aadv-universal-hardness-cert`): dual universal hardness certificate
characterization of the Alberti adversary measure. -/
theorem aadv_universal_hardness_cert {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    albertiAdv inp f μ α =
      sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ,
        Γ.PosDef ∧
        (∀ s : Ω, answerProj f s ≤ Γ) ∧
        v = if maxSignDmax inp Γ = 0 then 0
            else (Real.log α - Real.log (hsInnerRe Γ (distProj μ))) / maxSignDmax inp Γ} := by
  have hDom_ne : Nonempty Dom := by
    by_contra h
    have h0 : ∑ x : Dom, μ x = 0 := Finset.sum_eq_zero fun x _ => (h ⟨x⟩).elim
    linarith [hμ.2]
  let Sdual : Set ℝ := {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ,
    Γ.PosDef ∧
    (∀ s : Ω, answerProj f s ≤ Γ) ∧
    v = if maxSignDmax inp Γ = 0 then 0
        else (Real.log α - Real.log (hsInnerRe Γ (distProj μ))) / maxSignDmax inp Γ}
  have h0_mem : (0 : ℝ) ∈ Sdual := by
    classical
    refine ⟨1, Matrix.PosDef.one, fun s => ?_, by simp [maxSignDmax_one]⟩
    rw [Matrix.le_iff]
    have hrew : (1 : Matrix Dom Dom ℂ) - answerProj f s =
        Matrix.diagonal fun x => if s ∉ f x then (1 : ℂ) else 0 := by
      ext x y; by_cases hxy : x = y
      · subst hxy; by_cases hs : s ∈ f x <;> simp [answerProj_apply, hs]
      · simp [answerProj_apply, hxy]
    rw [hrew, Matrix.posSemidef_diagonal_iff]
    intro x; split_ifs <;> simp
  have hSdual_ne : Sdual.Nonempty := ⟨0, h0_mem⟩
  -- Part 1 (Weak duality): every feasible dual certificate is ≤ albertiAdv
  have hweak : ∀ v ∈ Sdual, v ≤ albertiAdv inp f μ α := by
    rintro _ ⟨Γ, hΓ, hdom, rfl⟩
    exact le_albertiAdv_of_dual_cert hinj hnonempty hμ hα0 hα1 hΓ hdom
  have hSdual_bdd : BddAbove Sdual := ⟨albertiAdv inp f μ α, hweak⟩
  set V : ℝ := sSup Sdual
  have hV_le : V ≤ albertiAdv inp f μ α := csSup_le hSdual_ne hweak
  have hV_nn : 0 ≤ V := le_csSup hSdual_bdd h0_mem
  refine le_antisymm ?_ hV_le
  -- Part 2 (Strong duality): compact-truncation Sion minimax + compactness extraction
  let L : Set (Matrix Dom Dom ℂ) := suppWitnessSet f μ
  have hL_ne : L.Nonempty := by
    classical
    exact ⟨(1 : Matrix Dom Dom ℂ) ⊙ subIndicator (distSupp μ),
      hadamard_subIndicator_mem_suppWitnessSet (one_mem_witnessSet hμ hnonempty)⟩
  have hL_conv : Convex ℝ L := suppWitnessSet_convex f μ
  have hL_comp : IsCompact L := suppWitnessSet_isCompact f hμ
  let g : Matrix Dom Dom ℂ → ℝ → ℝ := fun W r =>
    2 * r * Real.log (filteredFidelity (Real.exp (1 / r)) (distProj μ)
      ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ) (signFilterMat inp))
  have hg_cont_W : ∀ r : ℝ, 0 < r → ContinuousOn (fun W => g W r) L := fun r hr => by
    have hc : 1 < Real.exp (1 / r) := Real.one_lt_exp_iff.mpr (by positivity)
    exact continuousOn_const.mul
      ((aadv_filteredFidelity_continuousOn_W (f := f) (μ := μ) hα0 hc).log
        fun W hW => ne_of_gt (aadv_filteredFidelity_pos hinj hμ hα0 hc hW))
  -- Compact-truncation minimax on K_n = [1/(n+1), n+1]
  have hex_Wn : ∀ n : ℕ, ∃ W ∈ L, ∀ r ∈ Set.Icc (1 / (n + 1 : ℝ)) (n + 1 : ℝ),
      -V ≤ g W r := by
    intro n
    let Kn : Set ℝ := Set.Icc (1 / (n + 1 : ℝ)) (n + 1 : ℝ)
    have hKn_sub : Kn ⊆ Set.Ioi (0 : ℝ) := fun r hr =>
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)) hr.1
    have hKn_ne : Kn.Nonempty := ⟨1, by
      refine ⟨?_, by linarith⟩
      rw [div_le_one (by positivity)]; linarith⟩
    have hKn_conv : Convex ℝ Kn := convex_Icc _ _
    have hKn_comp : IsCompact Kn := isCompact_Icc
    have hbdd_n : ∀ W ∈ L, BddBelow (g W '' Kn) := fun W hW =>
      (hKn_comp.image_of_continuousOn
        ((aadv_payoff_continuousOn_r hinj hμ hα0 hW).mono hKn_sub)).bddBelow
    have hsion := sion_minimax_real hL_ne hL_conv hL_comp hKn_ne hKn_conv
      (fun r hr => (hg_cont_W r (hKn_sub hr)).upperSemicontinuousOn)
      (fun r hr => (aadv_payoff_concaveOn_W hinj hμ hα0 (hKn_sub hr)).quasiconcaveOn)
      (fun W hW => ((aadv_payoff_continuousOn_r hinj hμ hα0 hW).mono hKn_sub).lowerSemicontinuousOn)
      (fun W hW => ((aadv_payoff_convexOn_r hinj hμ hα0 hW).subset hKn_sub hKn_conv).quasiconvexOn)
      hbdd_n
    obtain ⟨W₀, hW₀, hW₀_max⟩ := hsion.1
    have hsup_eq : sSup ((fun W => sInf (g W '' Kn)) '' L) = sInf (g W₀ '' Kn) :=
      le_antisymm (csSup_le (hL_ne.image _) (by rintro _ ⟨W, hW, rfl⟩; exact hW₀_max W hW))
        (le_csSup ⟨sInf (g W₀ '' Kn), by rintro _ ⟨W, hW, rfl⟩; exact hW₀_max W hW⟩
          ⟨W₀, hW₀, rfl⟩)
    have hge_negV : -V ≤ sInf (g W₀ '' Kn) := by
      rw [← hsup_eq, hsion.2]
      refine le_csInf (hKn_ne.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      have hr_pos : 0 < r := hKn_sub hr
      let c : ℝ := Real.exp (1 / r)
      have hc : 1 < c := Real.one_lt_exp_iff.mpr (by positivity)
      have hstep := fixed_c_dual_minimax_step hinj hnonempty hμ hα0 hα1 hV_nn
        (fun Γ hΓ hdom => le_csSup hSdual_bdd ⟨Γ, hΓ, hdom, rfl⟩) hc
      have hF2_cont : ContinuousOn (fun W : Matrix Dom Dom ℂ =>
          filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
            (signFilterMat inp) ^ 2) L :=
        (aadv_filteredFidelity_continuousOn_W (f := f) (μ := μ) hα0 hc).pow 2
      obtain ⟨Wr, hWr_mem, hWr_max⟩ := hL_comp.exists_isMaxOn hL_ne hF2_cont
      have hsSup_le : sSup ((fun W : Matrix Dom Dom ℂ =>
          filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ)
            (signFilterMat inp) ^ 2) '' L) ≤
          filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • Wr) ⊙ distProj μ)
            (signFilterMat inp) ^ 2 :=
        csSup_le (hL_ne.image _) (by rintro _ ⟨W, hW, rfl⟩; exact hWr_max hW)
      have hF_ge : Real.exp (-V * Real.log c) ≤
          filteredFidelity c (distProj μ) ((((α⁻¹ : ℝ) : ℂ) • Wr) ⊙ distProj μ)
            (signFilterMat inp) ^ 2 := hstep.trans hsSup_le
      have hlog := Real.log_le_log (Real.exp_pos _) hF_ge
      rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat,
        show Real.log c = 1 / r from Real.log_exp _] at hlog
      have hnegV_le : -V ≤ g Wr r := by
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hr_pos)
        have h1 : r * (-V * (1 / r)) = -V := by have := ne_of_gt hr_pos; field_simp
        dsimp only [g, c] at hmul ⊢
        linarith
      exact hnegV_le.trans (le_csSup ((hL_comp.image_of_continuousOn (hg_cont_W r hr_pos)).bddAbove)
        ⟨Wr, hWr_mem, rfl⟩)
    exact ⟨W₀, hW₀, fun r hr => hge_negV.trans (csInf_le (hbdd_n W₀ hW₀) ⟨r, hr, rfl⟩)⟩
  choose Wn hWn_mem hWn_ge using hex_Wn
  let : FirstCountableTopology (Matrix Dom Dom ℂ) :=
    inferInstanceAs (FirstCountableTopology (Dom → Dom → ℂ))
  obtain ⟨Wstar, hWstar_mem, φ, hφ_mono, hφ_lim⟩ := hL_comp.tendsto_subseq hWn_mem
  have hδ_le_V : distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • Wstar) ≤ (V : EReal) := by
    rw [distDelta2_le_coe_iff]
    intro c hc
    have hA1 : allOnes Dom ⊙ distProj μ = distProj μ := by
      ext x y; simp [Matrix.hadamard_apply, allOnes_apply]
    dsimp only
    rw [hA1]
    refine ⟨ne_of_gt (aadv_filteredFidelity_pos hinj hμ hα0 hc hWstar_mem), ?_⟩
    have hlogc_pos : 0 < Real.log c := Real.log_pos hc
    let r : ℝ := 1 / Real.log c
    have hr_pos : 0 < r := div_pos one_pos hlogc_pos
    have hcexp : Real.exp (1 / r) = c := by
      dsimp only [r]; rw [one_div_one_div, Real.exp_log (by linarith)]
    have hev : ∀ᶠ k : ℕ in atTop, -V ≤ g (Wn (φ k)) r := by
      obtain ⟨N, hN⟩ := exists_nat_gt (max r r⁻¹)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun k hk => hWn_ge (φ k) r ?_⟩
      have hφ_ge : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      have h1 : r ≤ (φ k : ℝ) + 1 := by linarith [le_max_left r r⁻¹]
      have h2 : 1 / ((φ k : ℝ) + 1) ≤ r := by
        rw [div_le_iff₀ (by positivity)]
        have hrinv : r⁻¹ < (φ k : ℝ) + 1 := by linarith [le_max_right r r⁻¹]
        have := mul_lt_mul_of_pos_left hrinv hr_pos
        rw [mul_inv_cancel₀ (ne_of_gt hr_pos)] at this
        exact le_of_lt this
      exact ⟨h2, h1⟩
    have htend : Tendsto (fun k : ℕ => g (Wn (φ k)) r) atTop (𝓝 (g Wstar r)) := by
      have h1 : Tendsto (fun k : ℕ => Wn (φ k)) atTop (𝓝[L] Wstar) :=
        tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Filter.Eventually.of_forall fun k => hWn_mem (φ k)⟩
      exact (hg_cont_W r hr_pos Wstar hWstar_mem).tendsto.comp h1
    have hge_lim : -V ≤ g Wstar r := ge_of_tendsto htend hev
    dsimp only [g] at hge_lim
    rw [hcexp] at hge_lim
    have hrew : 2 * r * Real.log (filteredFidelity c (distProj μ)
          ((((α⁻¹ : ℝ) : ℂ) • Wstar) ⊙ distProj μ) (signFilterMat inp)) =
        2 * Real.log (filteredFidelity c (distProj μ)
          ((((α⁻¹ : ℝ) : ℂ) • Wstar) ⊙ distProj μ) (signFilterMat inp)) / Real.log c := by
      dsimp only [r]; ring
    rw [hrew] at hge_lim
    have hneg : -2 * Real.log (filteredFidelity c (distProj μ)
          ((((α⁻¹ : ℝ) : ℂ) • Wstar) ⊙ distProj μ) (signFilterMat inp)) / Real.log c =
        -(2 * Real.log (filteredFidelity c (distProj μ)
          ((((α⁻¹ : ℝ) : ℂ) • Wstar) ⊙ distProj μ) (signFilterMat inp)) / Real.log c) := by ring
    linarith
  have hle_coe := (coe_albertiAdv_le_distDelta2 hinj hnonempty hμ hα0 hα1 hWstar_mem.1).trans
    hδ_le_V
  exact EReal.coe_le_coe_iff.mp hle_coe

end UniversalHardnessCert

end
end Papers.arxiv_2610_06835
