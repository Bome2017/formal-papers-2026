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

public import Papers.arxiv_2610_06835.MultiplicativeGamma2

/-!
# Section 9.1: Alberti Adversary Measure and Universal Hardness Certificate

This module formalizes Definition 9.1 (`def:aadv`) and Lemma 9.2
(`lem:aadv-universal-hardness-cert`) of arXiv:2610.06835:

- `albertiAdv` (`def:aadv`): the Alberti adversary measure
  `\mathrm{AAdv}_\alpha^\mu(f) := \min_{W \in \mathcal{W}_f^\mu} \bar{\delta}_2^\mu(J, W/\alpha)`.
- `albertiAdv_nonneg`, `albertiAdv_le_card`, `albertiAdv_attained`: finiteness
  `0 ≤ AAdv_α^μ(f) ≤ n` and attainment of the minimum on `suppWitnessSet f μ`.
- `maxRelEntropy`, `maxSignDmax`, `answerProj`: the max-relative entropy `D_max(A ‖ B)`,
  the worst sign-filter divergence `max_i D_max(Γ ⊙ S_i ‖ Γ)`, and the answer subspace projector
  `I_{f⁻¹(s)}`.
- `aadv_universal_hardness_cert` (`lem:aadv-universal-hardness-cert`): dual characterization
  `\mathrm{AAdv}_\alpha^\mu(f) = \sup_{\Gamma \succ 0, \forall s, \Gamma \succeq I_{f^{-1}(s)}}
   (\log \alpha - \log \langle \Gamma, |\mu\rangle\langle\mu| \rangle) /
   \max_i D_{\max}(\Gamma \circ S_i \| \Gamma)`.
-/

namespace Papers.arxiv_2610_06835

open Matrix Cslib.Quantum Filter
open scoped MatrixOrder ComplexOrder Topology

public section

/-! ### Definition 9.1 (`def:aadv`): Alberti adversary measure -/

section AlbertiAdvDef

/-- Definition 9.1 (`def:aadv`): the Alberti adversary measure for search problem `f`,
distribution `μ`, and success parameter `α ∈ (0, 1]`. -/
@[expose] noncomputable def albertiAdv {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype Ω] (inp : Dom → ι → Bool) (f : Dom → Set Ω) (μ : Dom → ℝ) (α : ℝ) : ℝ :=
  (⨅ W ∈ witnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)).toReal

/-- Replacing `witnessSet f μ` by the compact support-restricted set `suppWitnessSet f μ` leaves
the infimum defining `albertiAdv` unchanged. -/
lemma iInf_witnessSet_eq_suppWitnessSet {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype Ω] (inp : Dom → ι → Bool) (f : Dom → Set Ω) (μ : Dom → ℝ) (α : ℝ) :
    (⨅ W ∈ witnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)) =
      (⨅ W ∈ suppWitnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)) := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun W hW => iInf₂_le W hW.1
  · refine le_iInf₂ fun W hW => ?_
    have hWs : W ⊙ subIndicator (distSupp μ) ∈ suppWitnessSet f μ :=
      hadamard_subIndicator_mem_suppWitnessSet hW
    refine (iInf₂_le (W ⊙ subIndicator (distSupp μ)) hWs).trans_eq ?_
    have hhad : (((α⁻¹ : ℝ) : ℂ) • (W ⊙ subIndicator (distSupp μ))) ⊙ distProj μ =
        (((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ := by
      have h1 : (((α⁻¹ : ℝ) : ℂ) • (W ⊙ subIndicator (distSupp μ))) ⊙ distProj μ =
          ((α⁻¹ : ℝ) : ℂ) • ((W ⊙ subIndicator (distSupp μ)) ⊙ distProj μ) := by
        ext x y; simp [Matrix.hadamard_apply, mul_assoc]
      have h2 : (((α⁻¹ : ℝ) : ℂ) • W) ⊙ distProj μ =
          ((α⁻¹ : ℝ) : ℂ) • (W ⊙ distProj μ) := by
        ext x y; simp [Matrix.hadamard_apply, mul_assoc]
      rw [h1, h2, hadamard_subIndicator_distProj]
    simp only [distDelta2_def]
    simp only [hhad]

/-- `albertiAdv` is always nonnegative. -/
theorem albertiAdv_nonneg {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom] [Fintype Ω]
    (inp : Dom → ι → Bool) (f : Dom → Set Ω) (μ : Dom → ℝ) {α : ℝ} (hα0 : 0 < α) :
    0 ≤ albertiAdv inp f μ α := by
  unfold albertiAdv
  refine EReal.toReal_nonneg ?_
  refine le_iInf₂ fun W hW => distDelta2_nonneg inp μ allOnes_posSemidef ?_
  exact (witnessSet_posSemidef hW).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0)))

/-- Upper bound `iInf ≤ Fintype.card ι` in `EReal` for `albertiAdv`. -/
lemma iInf_distDelta2_le_card {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (⨅ W ∈ witnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)) ≤
      (Fintype.card ι : EReal) := by
  classical
  have h1_mem : (1 : Matrix Dom Dom ℂ) ∈ witnessSet f μ := one_mem_witnessSet hμ hnonempty
  refine (iInf₂_le (1 : Matrix Dom Dom ℂ) h1_mem).trans ?_
  have h1_gram : IsGramMatrix (1 : Matrix Dom Dom ℂ) := ⟨Matrix.PosSemidef.one, fun _ => by simp⟩
  have h1_tr : ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ).trace = 1 := witnessSet_trace_distProj h1_mem
  have h1_fid : Real.sqrt α ≤
      rootFidelity ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ) ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ) := by
    have hpsd : ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ).PosSemidef :=
      Matrix.PosSemidef.one.hadamard (distProj_posSemidef μ)
    have hself : rootFidelity ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ)
        ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ) = 1 := by
      unfold rootFidelity
      rw [CFC.sqrt_mul_sqrt_self _ hpsd.nonneg, PosSemidef.traceNorm_eq_trace_re hpsd, h1_tr,
        Complex.one_re]
    rw [hself]
    exact Real.sqrt_le_one.mpr hα1
  exact filtered_delta2_lowerbound hμ Matrix.PosSemidef.one h1_tr hα0 hα1 h1_gram h1_fid
    (canConvert_allOnes_one_of_injective hinj)

/-- `albertiAdv` is bounded above by `Fintype.card ι`. -/
theorem albertiAdv_le_card {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    albertiAdv inp f μ α ≤ (Fintype.card ι : ℝ) := by
  have hle := iInf_distDelta2_le_card hinj hnonempty hμ hα0 hα1
  have hge0 : (0 : EReal) ≤
      ⨅ W ∈ witnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) :=
    le_iInf₂ fun W hW => distDelta2_nonneg inp μ allOnes_posSemidef
      ((witnessSet_posSemidef hW).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
  have hntop : (⨅ W ∈ witnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top (Fintype.card ι : ℝ)))
  have hnbot : (⨅ W ∈ witnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hge0)
  unfold albertiAdv
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hntop hnbot]
  exact hle

/-- The infimum defining `albertiAdv` equals `(albertiAdv inp f μ α : EReal)`. -/
lemma iInf_distDelta2_eq_coe_albertiAdv {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Finite ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (⨅ W ∈ witnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)) =
      (albertiAdv inp f μ α : EReal) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hle := iInf_distDelta2_le_card hinj hnonempty hμ hα0 hα1
  have hge0 : (0 : EReal) ≤
      ⨅ W ∈ witnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) :=
    le_iInf₂ fun W hW => distDelta2_nonneg inp μ allOnes_posSemidef
      ((witnessSet_posSemidef hW).smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0))))
  have hntop : (⨅ W ∈ witnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top (Fintype.card ι : ℝ)))
  have hnbot : (⨅ W ∈ witnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hge0)
  exact (EReal.coe_toReal hntop hnbot).symm

/-- For every `W ∈ witnessSet f μ`, `(albertiAdv inp f μ α : EReal) ≤ distDelta2(J, W / α)`. -/
lemma coe_albertiAdv_le_distDelta2 {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Finite ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {W : Matrix Dom Dom ℂ} (hW : W ∈ witnessSet f μ) :
    (albertiAdv inp f μ α : EReal) ≤ distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) := by
  rw [← iInf_distDelta2_eq_coe_albertiAdv hinj hnonempty hμ hα0 hα1]
  exact iInf₂_le W hW

/-- The minimum in Definition 9.1 is attained on `suppWitnessSet f μ`. -/
theorem albertiAdv_attained {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Finite ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ W ∈ suppWitnessSet f μ,
      distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) = (albertiAdv inp f μ α : EReal) := by
  have hinf_eq : (⨅ W ∈ suppWitnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)) =
      (albertiAdv inp f μ α : EReal) := by
    rw [← iInf_witnessSet_eq_suppWitnessSet, iInf_distDelta2_eq_coe_albertiAdv hinj hnonempty hμ
      hα0 hα1]
  -- Pick minimizing sequence W_n ∈ suppWitnessSet f μ with distDelta2 ≤ albertiAdv + 1/(n+1)
  have hex : ∀ n : ℕ, ∃ W ∈ suppWitnessSet f μ,
      distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) <
        ((albertiAdv inp f μ α + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
    intro n
    have hlt : (⨅ W ∈ suppWitnessSet f μ, distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)) <
        ((albertiAdv inp f μ α + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
      rw [hinf_eq, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    obtain ⟨W, hW_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hW, hlt'⟩ := iInf_lt_iff.mp hW_lt
    exact ⟨W, hW, hlt'⟩
  choose W hW_mem hW_lt using hex
  let : FirstCountableTopology (Matrix Dom Dom ℂ) :=
    inferInstanceAs (FirstCountableTopology (Dom → Dom → ℂ))
  obtain ⟨W₀, hW₀_mem, φ, hφ_mono, hφ_lim⟩ := (suppWitnessSet_isCompact f hμ).tendsto_subseq hW_mem
  refine ⟨W₀, hW₀_mem, le_antisymm ?_ (coe_albertiAdv_le_distDelta2 hinj hnonempty hμ hα0 hα1
    hW₀_mem.1)⟩
  -- Lower semicontinuity gives distDelta2(J, W₀ / α) ≤ albertiAdv
  by_contra hgt
  rw [not_le] at hgt
  -- Pick r ∈ ℝ strictly between albertiAdv and distDelta2(J, W₀ / α)
  have hex_r : ∃ r : ℝ, albertiAdv inp f μ α < r ∧
      (r : EReal) < distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W₀) := by
    induction hW₀_val : distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W₀) using EReal.rec with
    | bot => rw [hW₀_val] at hgt; exact absurd hgt (not_lt_of_ge bot_le)
    | coe v =>
      rw [hW₀_val, EReal.coe_lt_coe_iff] at hgt
      exact ⟨(albertiAdv inp f μ α + v) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨albertiAdv inp f μ α + 1, by linarith, EReal.coe_lt_top _⟩
  obtain ⟨r, hr_gt, hr_lt⟩ := hex_r
  let S : Set (Matrix Dom Dom ℂ × Matrix Dom Dom ℂ) := {p | p.1.PosSemidef ∧ p.2.PosSemidef}
  have hlsc := distDelta2_lowerSemicontinuousOn inp μ
    (allOnes Dom, ((α⁻¹ : ℝ) : ℂ) • W₀)
    ⟨allOnes_posSemidef, (witnessSet_posSemidef hW₀_mem.1).smul
      (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0)))⟩
    (r : EReal) hr_lt
  have hpair_tendsto : Tendsto (fun k : ℕ => (allOnes Dom, ((α⁻¹ : ℝ) : ℂ) • W (φ k)))
      atTop (𝓝[S] (allOnes Dom, ((α⁻¹ : ℝ) : ℂ) • W₀)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.smul hφ_lim),
      Filter.Eventually.of_forall fun k => ⟨allOnes_posSemidef,
        (witnessSet_posSemidef (hW_mem (φ k)).1).smul
          (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0)))⟩⟩
  have hev1 : ∀ᶠ k : ℕ in atTop,
      (r : EReal) < distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W (φ k)) :=
    hpair_tendsto.eventually hlsc
  have hev2 : ∀ᶠ k : ℕ in atTop,
      albertiAdv inp f μ α + 1 / (φ k + 1 : ℝ) < r := by
    have hinv : Tendsto (fun k : ℕ => 1 / (φ k + 1 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1.comp hφ_mono.tendsto_atTop
    have hadd : Tendsto (fun k : ℕ => albertiAdv inp f μ α + 1 / (φ k + 1 : ℝ)) atTop
        (𝓝 (albertiAdv inp f μ α)) := by
      simpa using tendsto_const_nhds.add hinv
    exact hadd.eventually (gt_mem_nhds hr_gt)
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hlt_k := hW_lt (φ k)
  have hle_r : ((albertiAdv inp f μ α + 1 / (φ k + 1 : ℝ) : ℝ) : EReal) < (r : EReal) :=
    EReal.coe_lt_coe_iff.mpr hk2
  exact not_lt_of_ge (le_of_lt (hlt_k.trans hle_r)) hk1

end AlbertiAdvDef

/-! ### Max-relative entropy, answer projectors, and matrix inversion helpers -/

section MaxRelEntropyHelpers

/-- Max-relative entropy `D_max(A ‖ B) := log (inf {c > 0 | A ≤ c • B})`. -/
@[expose] noncomputable def maxRelEntropy {Dom : Type*}
    (A B : Matrix Dom Dom ℂ) : ℝ :=
  Real.log (sInf {c : ℝ | 0 < c ∧ A ≤ (c : ℂ) • B})

/-- Worst sign-filter max-relative entropy `max_{i ∈ ι} D_max(Γ ⊙ S_i ‖ Γ)` (0 if `ι` is empty). -/
@[expose] noncomputable def maxSignDmax {Dom ι : Type*}
    [Fintype ι] (inp : Dom → ι → Bool) (Γ : Matrix Dom Dom ℂ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h fun i => maxRelEntropy (Γ ⊙ signFilterMat inp i) Γ
  else 0

/-- Diagonal answer projector `I_{f⁻¹(s)} = ∑_{x : s ∈ f(x)} |x⟩⟨x|`. -/
@[expose] noncomputable def answerProj {Dom Ω : Type*} [DecidableEq Dom]
    (f : Dom → Set Ω) (s : Ω) : Matrix Dom Dom ℂ :=
  Matrix.diagonal fun x => @ite ℂ (s ∈ f x) (Classical.propDecidable _) 1 0

lemma answerProj_def {Dom Ω : Type*} [DecidableEq Dom] (f : Dom → Set Ω) (s : Ω) :
    answerProj f s = Matrix.diagonal fun x => @ite ℂ (s ∈ f x) (Classical.propDecidable _) 1 0 :=
      rfl

lemma answerProj_apply {Dom Ω : Type*} [DecidableEq Dom] (f : Dom → Set Ω) (s : Ω)
    (x y : Dom) [Decidable (s ∈ f x)] :
    answerProj f s x y = if x = y then (if s ∈ f x then 1 else 0) else 0 := by
  unfold answerProj; simp only [Matrix.diagonal_apply]; split_ifs <;> rfl

/-- For `Γ ≻ 0` and any `i`, there exists `c ≥ 1` with `Γ ⊙ S_i ≤ c • Γ`. -/
lemma exists_ge_one_hadamard_signFilter_le {Dom ι : Type*} [Finite Dom]
    (inp : Dom → ι → Bool) (i : ι) {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef) :
    ∃ c : ℝ, 1 ≤ c ∧ Γ ⊙ signFilterMat inp i ≤ (c : ℂ) • Γ := by
  classical
  have : Fintype Dom := Fintype.ofFinite Dom
  by_cases hne : Nonempty Dom
  · have hne' : (Finset.univ : Finset Dom).Nonempty := Finset.univ_nonempty
    let lamMin : ℝ := Finset.univ.inf' hne' fun j => hΓ.isHermitian.eigenvalues j
    have hlam_pos : 0 < lamMin := by
      rw [Finset.lt_inf'_iff]; intro j _; exact hΓ.eigenvalues_pos j
    have hlam_le_Γ : (lamMin : ℂ) • (1 : Matrix Dom Dom ℂ) ≤ Γ := by
      let U : Matrix Dom Dom ℂ := (hΓ.isHermitian.eigenvectorUnitary : Matrix Dom Dom ℂ)
      have hU : U ∈ unitaryGroup Dom ℂ := hΓ.isHermitian.eigenvectorUnitary.2
      have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
      have hΓ_eq : Γ = U * Matrix.diagonal (fun j => (hΓ.isHermitian.eigenvalues j : ℂ)) * Uᴴ :=
        isHermitian_eq_unitary_diag hΓ.isHermitian
      have h1_eq : (lamMin : ℂ) • (1 : Matrix Dom Dom ℂ) =
          U * Matrix.diagonal (fun _ : Dom => (lamMin : ℂ)) * Uᴴ := by
        have h1 : (1 : Matrix Dom Dom ℂ) = U * Matrix.diagonal (fun _ : Dom => (1 : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
        conv_lhs => rw [h1]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext x y; by_cases hxy : x = y <;> simp [hxy]
      rw [Matrix.le_iff, hΓ_eq, h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hd_psd : (Matrix.diagonal (fun j => (hΓ.isHermitian.eigenvalues j : ℂ)) -
          Matrix.diagonal (fun _ : Dom => (lamMin : ℂ))).PosSemidef := by
        have hrew : Matrix.diagonal (fun j => (hΓ.isHermitian.eigenvalues j : ℂ)) -
            Matrix.diagonal (fun _ : Dom => (lamMin : ℂ)) =
            Matrix.diagonal (fun j => (((hΓ.isHermitian.eigenvalues j - lamMin : ℝ) : ℂ))) := by
          ext x y; by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy]
        rw [hrew, Matrix.posSemidef_diagonal_iff]
        intro j
        exact Complex.zero_le_real.mpr (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ j)))
      have hUconj : U * (Matrix.diagonal (fun j => (hΓ.isHermitian.eigenvalues j : ℂ)) -
            Matrix.diagonal (fun _ : Dom => (lamMin : ℂ))) * Uᴴ =
          (Uᴴ)ᴴ * (Matrix.diagonal (fun j => (hΓ.isHermitian.eigenvalues j : ℂ)) -
            Matrix.diagonal (fun _ : Dom => (lamMin : ℂ))) * Uᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
      rw [hUconj]; exact hd_psd.conjTranspose_mul_mul_same Uᴴ
    have hΓS_herm : (Γ ⊙ signFilterMat inp i).IsHermitian := by
      rw [hadamard_signFilterMat_eq_conj]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        signDiagMat_conjTranspose, hΓ.isHermitian.eq, Matrix.mul_assoc]
    let c : ℝ := max 1 (opNorm (Γ ⊙ signFilterMat inp i) / lamMin)
    refine ⟨c, le_max_left _ _, ?_⟩
    have h1 : Γ ⊙ signFilterMat inp i ≤
        (opNorm (Γ ⊙ signFilterMat inp i) : ℂ) • (1 : Matrix Dom Dom ℂ) :=
      ((opNorm_le_iff_loewner hΓS_herm (opNorm_nonneg _)).mp le_rfl).2
    have h2 : (opNorm (Γ ⊙ signFilterMat inp i) : ℂ) • (1 : Matrix Dom Dom ℂ) ≤
        ((c * lamMin : ℝ) : ℂ) • (1 : Matrix Dom Dom ℂ) := by
      rw [Matrix.le_iff]
      have hrew : ((c * lamMin : ℝ) : ℂ) • (1 : Matrix Dom Dom ℂ) -
          (opNorm (Γ ⊙ signFilterMat inp i) : ℂ) • (1 : Matrix Dom Dom ℂ) =
          (((c * lamMin - opNorm (Γ ⊙ signFilterMat inp i) : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ) := by
        ext x y; by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      rw [hrew]
      have hc_ge : opNorm (Γ ⊙ signFilterMat inp i) / lamMin ≤ c := le_max_right _ _
      exact Matrix.PosSemidef.one.smul
        (Complex.zero_le_real.mpr (by linarith [(div_le_iff₀ hlam_pos).mp hc_ge]))
    have h3 : ((c * lamMin : ℝ) : ℂ) • (1 : Matrix Dom Dom ℂ) ≤ (c : ℂ) • Γ := by
      have hc_nn : 0 ≤ c := le_trans zero_le_one (le_max_left _ _)
      have hsc := (Matrix.le_iff.mp hlam_le_Γ).smul (Complex.zero_le_real.mpr hc_nn)
      rw [Matrix.le_iff]
      have hrew : (c : ℂ) • (Γ - (lamMin : ℂ) • (1 : Matrix Dom Dom ℂ)) =
          (c : ℂ) • Γ - ((c * lamMin : ℝ) : ℂ) • (1 : Matrix Dom Dom ℂ) := by
        rw [smul_sub, smul_smul, Complex.ofReal_mul]
      rwa [hrew] at hsc
    exact h1.trans (h2.trans h3)
  · refine ⟨1, le_rfl, ?_⟩
    have hEq : Γ ⊙ signFilterMat inp i = ((1 : ℝ) : ℂ) • Γ := by
      ext x; exact (hne ⟨x⟩).elim
    rw [hEq]

/-- For `Γ ≻ 0` on a nonempty domain, any `c > 0` with `Γ ⊙ S_i ≤ c • Γ` satisfies `1 ≤ c`. -/
lemma one_le_of_hadamard_signFilter_le {Dom ι : Type*} [Finite Dom]
    [Nonempty Dom] (inp : Dom → ι → Bool) (i : ι) {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef)
    {c : ℝ} (hle : Γ ⊙ signFilterMat inp i ≤ (c : ℂ) • Γ) : 1 ≤ c := by
  classical
  have : Fintype Dom := Fintype.ofFinite Dom
  have htr_pos : 0 < Γ.trace.re := by
    have x₀ : Dom := Classical.arbitrary Dom
    have hdiag_pos : ∀ x : Dom, 0 < (Γ x x).re := fun x => by
      have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hΓ).2 (x := Pi.single x (1 : ℂ)) (by
        intro h; have := congr_fun h x; simp at this)
      have heq : star (Pi.single x (1 : ℂ)) ⬝ᵥ (Γ *ᵥ Pi.single x 1) = Γ x x := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [heq] at hq
      exact (Complex.pos_iff.mp hq).1
    rw [Matrix.trace, Complex.re_sum]
    exact lt_of_lt_of_le (hdiag_pos x₀)
      (Finset.single_le_sum (fun x _ => le_of_lt (hdiag_pos x)) (Finset.mem_univ x₀))
  have htr_le : (Γ ⊙ signFilterMat inp i).trace.re ≤ ((c : ℂ) • Γ).trace.re := by
    have h := hsInnerRe_mono_left hle Matrix.PosSemidef.one
    simpa [hsInnerRe_def, hsInner_def] using h
  have htr_eq : (Γ ⊙ signFilterMat inp i).trace = Γ.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, signFilterMat_apply,
      ↓reduceIte, mul_one]
  rw [htr_eq, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at htr_le
  nlinarith

/-- Characterization of `maxRelEntropy (Γ ⊙ S_i) Γ`: attainment at `exp(D_max)`, nonnegativity,
and equivalence with Loewner bound `Γ ⊙ S_i ≤ c • Γ`. -/
lemma maxRelEntropy_signFilter_le_iff {Dom ι : Type*} [Finite Dom]
    [Nonempty Dom] (inp : Dom → ι → Bool) (i : ι) {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef)
    {c : ℝ} (hc : 0 < c) :
    maxRelEntropy (Γ ⊙ signFilterMat inp i) Γ ≤ Real.log c ↔
      Γ ⊙ signFilterMat inp i ≤ (c : ℂ) • Γ := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ Γ ⊙ signFilterMat inp i ≤ (r : ℂ) • Γ}
  have hSne : S.Nonempty := by
    obtain ⟨r, hr1, hrle⟩ := exists_ge_one_hadamard_signFilter_le inp i hΓ
    exact ⟨r, by linarith, hrle⟩
  have hS_ge1 : ∀ r ∈ S, 1 ≤ r := fun r hr => one_le_of_hadamard_signFilter_le inp i hΓ hr.2
  have hSbdd : BddBelow S := ⟨1, hS_ge1⟩
  have hsInf_ge1 : 1 ≤ sInf S := le_csInf hSne hS_ge1
  have hsInf_pos : 0 < sInf S := by linarith
  have hsInf_mem : sInf S ∈ S := by
    refine ⟨hsInf_pos, ?_⟩
    have hclosed : IsClosed {r : ℝ | Γ ⊙ signFilterMat inp i ≤ (r : ℂ) • Γ} := by
      have hcont : Continuous fun r : ℝ => (r : ℂ) • Γ - Γ ⊙ signFilterMat inp i :=
        ((Complex.continuous_ofReal.smul continuous_const).sub continuous_const)
      have hset : {r : ℝ | Γ ⊙ signFilterMat inp i ≤ (r : ℂ) • Γ} =
          (fun r : ℝ => (r : ℂ) • Γ - Γ ⊙ signFilterMat inp i) ⁻¹' {M | M.PosSemidef} := by
        ext r; simp [Matrix.le_iff]
      rw [hset]
      exact isClosed_posSemidef.preimage hcont
    have hsub : S ⊆ {r : ℝ | Γ ⊙ signFilterMat inp i ≤ (r : ℂ) • Γ} := fun r hr => hr.2
    exact hclosed.closure_subset (closure_mono hsub (csInf_mem_closure hSne hSbdd))
  unfold maxRelEntropy
  change Real.log (sInf S) ≤ Real.log c ↔ Γ ⊙ signFilterMat inp i ≤ (c : ℂ) • Γ
  rw [Real.log_le_log_iff hsInf_pos hc]
  constructor
  · intro hle
    refine hsInf_mem.2.trans ?_
    rw [Matrix.le_iff]
    have hrew : (c : ℂ) • Γ - ((sInf S : ℝ) : ℂ) • Γ = ((c - sInf S : ℝ) : ℂ) • Γ := by
      rw [← sub_smul, Complex.ofReal_sub]
    rw [hrew]
    exact hΓ.posSemidef.smul (Complex.zero_le_real.mpr (by linarith))
  · intro hle
    exact csInf_le hSbdd ⟨hc, hle⟩

lemma maxRelEntropy_signFilter_nonneg {Dom ι : Type*} [Finite Dom]
    [Nonempty Dom] (inp : Dom → ι → Bool) (i : ι) {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef) :
    0 ≤ maxRelEntropy (Γ ⊙ signFilterMat inp i) Γ := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ Γ ⊙ signFilterMat inp i ≤ (r : ℂ) • Γ}
  have hSne : S.Nonempty := by
    obtain ⟨r, hr1, hrle⟩ := exists_ge_one_hadamard_signFilter_le inp i hΓ
    exact ⟨r, by linarith, hrle⟩
  have hsInf_ge1 : 1 ≤ sInf S :=
    le_csInf hSne fun r hr => one_le_of_hadamard_signFilter_le inp i hΓ hr.2
  exact Real.log_nonneg hsInf_ge1

lemma maxSignDmax_nonneg {Dom ι : Type*} [Finite Dom] [Nonempty Dom]
    [Fintype ι] (inp : Dom → ι → Bool) {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef) :
    0 ≤ maxSignDmax inp Γ := by
  unfold maxSignDmax
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (maxRelEntropy_signFilter_nonneg inp i hΓ).trans
      (Finset.le_sup' (f := fun j => maxRelEntropy (Γ ⊙ signFilterMat inp j) Γ) hi)
  · exact le_rfl

lemma maxSignDmax_le_log_iff {Dom ι : Type*} [Finite Dom] [Nonempty Dom]
    [Fintype ι] (inp : Dom → ι → Bool) {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef)
    {c : ℝ} (hc : 1 ≤ c) :
    maxSignDmax inp Γ ≤ Real.log c ↔ ∀ i : ι, Γ ⊙ signFilterMat inp i ≤ (c : ℂ) • Γ := by
  have hc_pos : 0 < c := by linarith
  unfold maxSignDmax
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    constructor
    · intro hall i
      exact (maxRelEntropy_signFilter_le_iff inp i hΓ hc_pos).mp (hall i (Finset.mem_univ i))
    · intro hall i _
      exact (maxRelEntropy_signFilter_le_iff inp i hΓ hc_pos).mpr (hall i)
  · constructor
    · intro _ i; exact (h ⟨i, Finset.mem_univ i⟩).elim
    · intro _; exact Real.log_nonneg hc

lemma maxSignDmax_smul {Dom ι : Type*}
    [Fintype ι] (inp : Dom → ι → Bool) {Γ : Matrix Dom Dom ℂ} {m : ℝ} (hm : 0 < m) :
    maxSignDmax inp ((m : ℂ) • Γ) = maxSignDmax inp Γ := by
  have h1 : ∀ i : ι,
      maxRelEntropy (((m : ℂ) • Γ) ⊙ signFilterMat inp i) ((m : ℂ) • Γ) =
        maxRelEntropy (Γ ⊙ signFilterMat inp i) Γ := fun i => by
    unfold maxRelEntropy
    congr 2
    ext c
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    have hhad : ((m : ℂ) • Γ) ⊙ signFilterMat inp i = (m : ℂ) • (Γ ⊙ signFilterMat inp i) := by
      ext x y; simp [Matrix.hadamard_apply, mul_assoc]
    rw [hhad, smul_comm (c : ℂ) (m : ℂ) Γ]
    constructor
    · intro hle
      have hsc := (Matrix.le_iff.mp hle).smul
        (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hm)))
      rw [Matrix.le_iff]
      have hrew : ((m⁻¹ : ℝ) : ℂ) • ((m : ℂ) • ((c : ℂ) • Γ) -
        (m : ℂ) • (Γ ⊙ signFilterMat inp i)) =
          (c : ℂ) • Γ - Γ ⊙ signFilterMat inp i := by
        ext x y
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.ofReal_inv]
        have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm)
        field_simp
      rwa [hrew] at hsc
    · intro hle
      have hsc := (Matrix.le_iff.mp hle).smul (Complex.zero_le_real.mpr (le_of_lt hm))
      rw [Matrix.le_iff]
      rwa [smul_sub] at hsc
  unfold maxSignDmax
  split_ifs with h
  · refine Finset.sup'_congr h rfl fun i _ => h1 i
  · rfl

lemma maxSignDmax_one {Dom ι : Type*} [Finite Dom] [DecidableEq Dom] [Nonempty Dom]
    [Fintype ι] (inp : Dom → ι → Bool) :
    maxSignDmax inp (1 : Matrix Dom Dom ℂ) = 0 := by
  refine le_antisymm ?_ (maxSignDmax_nonneg inp Matrix.PosDef.one)
  rw [← Real.log_one, maxSignDmax_le_log_iff inp Matrix.PosDef.one le_rfl]
  intro i
  have h1 : (1 : Matrix Dom Dom ℂ) ⊙ signFilterMat inp i =
      ((1 : ℝ) : ℂ) • (1 : Matrix Dom Dom ℂ) := by
    ext x y; by_cases hxy : x = y
    · subst hxy; simp [signFilterMat_apply]
    · simp [Matrix.hadamard_apply, hxy]
  rw [h1]

/-- If `maxSignDmax inp Γ = 0` for `Γ ≻ 0` and injective `inp`, then `Γ` is diagonal. -/
lemma eq_zero_of_ne_of_maxSignDmax_eq_zero {Dom ι : Type*} [Finite Dom]
    [Nonempty Dom] [Fintype ι] {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef) (h0 : maxSignDmax inp Γ = 0) :
    ∀ x y : Dom, x ≠ y → Γ x y = 0 := by
  classical
  have : Fintype Dom := Fintype.ofFinite Dom
  have hle1 : ∀ i : ι, Γ ⊙ signFilterMat inp i ≤ Γ := by
    have h := (maxSignDmax_le_log_iff inp hΓ le_rfl).mp (by rw [h0, Real.log_one])
    simpa using h
  have heq : ∀ i : ι, Γ ⊙ signFilterMat inp i = Γ := fun i => by
    refine le_antisymm (hle1 i) ?_
    let D := signDiagMat inp i
    have hDD : D * D = 1 := signDiagMat_mul_self inp i
    have hDh : Dᴴ = D := signDiagMat_conjTranspose inp i
    have hconj := (Matrix.le_iff.mp (hle1 i)).conjTranspose_mul_mul_same D
    rw [Matrix.le_iff]
    have hrew : Dᴴ * (Γ - Γ ⊙ signFilterMat inp i) * D = Γ ⊙ signFilterMat inp i - Γ := by
      rw [hadamard_signFilterMat_eq_conj, hDh, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      calc D * (D * Γ * D) * D = (D * D) * Γ * (D * D) := by simp only [Matrix.mul_assoc]
        _ = Γ := by rw [hDD, Matrix.one_mul, Matrix.mul_one]
    rwa [hrew] at hconj
  intro x y hxy
  have hne_fun : inp x ≠ inp y := fun h => hxy (hinj h)
  have hex : ∃ i : ι, inp x i ≠ inp y i := by
    by_contra hall; push Not at hall; exact hne_fun (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hij := congr_fun (congr_fun (heq i) x) y
  simp only [Matrix.hadamard_apply, signFilterMat_apply, hi, ↓reduceIte,
    mul_neg_one]
    at hij
  have h2 : (2 : ℂ) * Γ x y = 0 := by linear_combination -hij
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Continuity of `Γ ↦ Γ⁻¹` on positive definite matrices (via `det` and `adjugate`). -/
lemma continuousOn_matrix_inv_posDef {Dom : Type*} [Fintype Dom] [DecidableEq Dom] :
    ContinuousOn (fun Γ : Matrix Dom Dom ℂ => Γ⁻¹) {Γ : Matrix Dom Dom ℂ | Γ.PosDef} := by
  have hdet_cont : Continuous (fun Γ : Matrix Dom Dom ℂ => Γ.det) := by
    have h : (fun Γ : Matrix Dom Dom ℂ => Γ.det) =
        fun Γ => ∑ σ : Equiv.Perm Dom, (Equiv.Perm.sign σ : ℂ) * ∏ i : Dom, Γ (σ i) i := by
      funext Γ; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_; simp [Units.smul_def, zsmul_eq_mul]
    rw [h]
    fun_prop
  have hadj_cont : Continuous (fun Γ : Matrix Dom Dom ℂ => Γ.adjugate) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h : (fun Γ : Matrix Dom Dom ℂ => Γ.adjugate i j) =
        fun Γ => (Γ.updateRow j (Pi.single i 1)).det := by
      funext Γ; exact Matrix.adjugate_apply Γ i j
    rw [h]
    refine hdet_cont.comp (continuous_pi fun r => continuous_pi fun c => ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne hr]
      exact (continuous_apply c).comp (continuous_apply r)
  have hdet_ne : ∀ Γ ∈ {Γ : Matrix Dom Dom ℂ | Γ.PosDef}, Γ.det ≠ 0 := fun Γ hΓ => by
    have hunit : IsUnit Γ := hΓ.posSemidef.posDef_iff_isUnit.mp hΓ
    exact (Matrix.isUnit_iff_isUnit_det Γ).mp hunit |>.ne_zero
  have hinv_eq : ∀ Γ ∈ {Γ : Matrix Dom Dom ℂ | Γ.PosDef}, Γ⁻¹ = (Γ.det)⁻¹ • Γ.adjugate :=
    fun Γ _ => by simp [Matrix.inv_def, Ring.inverse_eq_inv']
  refine ContinuousOn.congr ?_ hinv_eq
  exact (hdet_cont.continuousOn.inv₀ hdet_ne).smul hadj_cont.continuousOn

/-- Key Loewner/spectral-norm equivalence for any diagonal 0-1 projector `P` and `Γ ≻ 0`:
`opNorm (P * Γ⁻¹ * P) ≤ 1 ↔ P ≤ Γ`. -/
lemma opNorm_diagProj_inv_le_one_iff {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef) (p : Dom → Prop) [DecidablePred p] :
    let P : Matrix Dom Dom ℂ := Matrix.diagonal fun x => if p x then (1 : ℂ) else 0
    opNorm (P * Γ⁻¹ * P) ≤ 1 ↔ P ≤ Γ := by
  intro P
  have hP_herm : Pᴴ = P := by
    ext x y; by_cases hxy : x = y
    · subst hxy; by_cases hx : p x <;> simp [P, hx]
    · simp [P, hxy, Ne.symm hxy]
  have hP_idem : P * P = P := by
    ext x y; simp only [P, Matrix.diagonal_mul_diagonal]
    by_cases hxy : x = y
    · subst hxy; by_cases hx : p x <;> simp [hx]
    · simp [hxy]
  have hA_psd : (P * Γ⁻¹ * P).PosSemidef := by
    have h := (posDef_inv hΓ).posSemidef.conjTranspose_mul_mul_same P
    rwa [hP_herm] at h
  have hΓ_inv_mul : Γ * Γ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Γ (Matrix.isUnit_iff_isUnit_det Γ |>.mp
      (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ))
  have hΓ_mul_inv : Γ⁻¹ * Γ = 1 :=
    Matrix.nonsing_inv_mul Γ (Matrix.isUnit_iff_isUnit_det Γ |>.mp
      (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ))
  have hop_iff : opNorm (P * Γ⁻¹ * P) ≤ 1 ↔ P * Γ⁻¹ * P ≤ (1 : Matrix Dom Dom ℂ) := by
    rw [opNorm_le_iff_loewner hA_psd.isHermitian zero_le_one]
    simp only [Complex.ofReal_one, one_smul]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [Matrix.le_iff, sub_neg_eq_add]
    exact hA_psd.add Matrix.PosSemidef.one
  rw [hop_iff]
  constructor
  · intro hle
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : (Γ - P).IsHermitian := hΓ.isHermitian.sub hP_herm
    refine ⟨hH, fun u => ?_⟩
    have him : (star u ⬝ᵥ ((Γ - P) *ᵥ u)).im = 0 := by
      have hconj : star (star u ⬝ᵥ ((Γ - P) *ᵥ u)) = star u ⬝ᵥ ((Γ - P) *ᵥ u) := by
        calc star (star u ⬝ᵥ ((Γ - P) *ᵥ u))
            = star ((Γ - P) *ᵥ u) ⬝ᵥ u := by rw [star_dotProduct, star_star, dotProduct_comm]
          _ = (star u ᵥ* (Γ - P)ᴴ) ⬝ᵥ u := by rw [Matrix.star_mulVec]
          _ = star u ⬝ᵥ ((Γ - P) *ᵥ u) := by rw [hH.eq, dotProduct_mulVec]
      have h := congr_arg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    let w : Dom → ℂ := Γ⁻¹ *ᵥ (P *ᵥ u)
    let z : Dom → ℂ := u - w
    have hΓw : Γ *ᵥ w = P *ᵥ u := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, hΓ_inv_mul, Matrix.one_mulVec]
    have hq_nn : 0 ≤ (star z ⬝ᵥ (Γ *ᵥ z)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        hΓ.posSemidef).2 z)).1
    have hstar_w_Γu : star w ⬝ᵥ (Γ *ᵥ u) = star u ⬝ᵥ (P *ᵥ u) := by
      calc star w ⬝ᵥ (Γ *ᵥ u)
          = (star (P *ᵥ u) ᵥ* (Γ⁻¹)ᴴ) ⬝ᵥ (Γ *ᵥ u) := by rw [Matrix.star_mulVec]
        _ = star (P *ᵥ u) ⬝ᵥ (Γ⁻¹ *ᵥ (Γ *ᵥ u)) := by
            rw [(posDef_inv hΓ).isHermitian.eq, ← dotProduct_mulVec]
        _ = star (P *ᵥ u) ⬝ᵥ u := by
            rw [Matrix.mulVec_mulVec, hΓ_mul_inv, Matrix.one_mulVec]
        _ = (star u ᵥ* Pᴴ) ⬝ᵥ u := by rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ (P *ᵥ u) := by rw [hP_herm, ← dotProduct_mulVec]
    have hstar_w_Pu : star w ⬝ᵥ (P *ᵥ u) = star (P *ᵥ u) ⬝ᵥ ((P * Γ⁻¹ * P) *ᵥ (P *ᵥ u)) := by
      have h1 : (P * Γ⁻¹ * P) *ᵥ (P *ᵥ u) = P *ᵥ w := by
        simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc, hP_idem]
      rw [h1]
      calc star w ⬝ᵥ (P *ᵥ u)
          = (star (P *ᵥ u) ᵥ* (Γ⁻¹)ᴴ) ⬝ᵥ (P *ᵥ u) := by rw [Matrix.star_mulVec]
        _ = star (P *ᵥ u) ⬝ᵥ w := by
            rw [(posDef_inv hΓ).isHermitian.eq, ← dotProduct_mulVec]
        _ = star (P *ᵥ (P *ᵥ u)) ⬝ᵥ w := by rw [Matrix.mulVec_mulVec, hP_idem]
        _ = (star (P *ᵥ u) ᵥ* Pᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
        _ = star (P *ᵥ u) ⬝ᵥ (P *ᵥ w) := by rw [hP_herm, ← dotProduct_mulVec]
    have hbound : (star w ⬝ᵥ (P *ᵥ u)).re ≤ (star u ⬝ᵥ (P *ᵥ u)).re := by
      have hdiff := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (Matrix.le_iff.mp hle)).2 (P *ᵥ u))).1
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, Complex.sub_re] at hdiff
      have hPP : star (P *ᵥ u) ⬝ᵥ (P *ᵥ u) = star u ⬝ᵥ (P *ᵥ u) := by
        calc star (P *ᵥ u) ⬝ᵥ (P *ᵥ u)
            = (star u ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ u) := by rw [Matrix.star_mulVec]
          _ = star u ⬝ᵥ (P *ᵥ (P *ᵥ u)) := by rw [hP_herm, ← dotProduct_mulVec]
          _ = star u ⬝ᵥ (P *ᵥ u) := by rw [Matrix.mulVec_mulVec, hP_idem]
      rw [hPP, ← hstar_w_Pu] at hdiff
      linarith
    have hexpand : star z ⬝ᵥ (Γ *ᵥ z) =
        star u ⬝ᵥ (Γ *ᵥ u) - star u ⬝ᵥ (P *ᵥ u) - star u ⬝ᵥ (P *ᵥ u) + star w ⬝ᵥ (P *ᵥ u) := by
      dsimp only [z]
      rw [Matrix.mulVec_sub, hΓw, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hstar_w_Γu]
      ring
    rw [hexpand, Complex.add_re, Complex.sub_re, Complex.sub_re] at hq_nn
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    linarith
  · intro hle
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : ((1 : Matrix Dom Dom ℂ) - P * Γ⁻¹ * P).IsHermitian :=
      Matrix.isHermitian_one.sub hA_psd.isHermitian
    refine ⟨hH, fun v => ?_⟩
    have him : (star v ⬝ᵥ (((1 : Matrix Dom Dom ℂ) - P * Γ⁻¹ * P) *ᵥ v)).im = 0 := by
      have hconj : star (star v ⬝ᵥ (((1 : Matrix Dom Dom ℂ) - P * Γ⁻¹ * P) *ᵥ v)) =
          star v ⬝ᵥ (((1 : Matrix Dom Dom ℂ) - P * Γ⁻¹ * P) *ᵥ v) := by
        calc star (star v ⬝ᵥ (((1 : Matrix Dom Dom ℂ) - P * Γ⁻¹ * P) *ᵥ v))
            = star (((1 : Matrix Dom Dom ℂ) - P * Γ⁻¹ * P) *ᵥ v) ⬝ᵥ v := by
                rw [star_dotProduct, star_star, dotProduct_comm]
          _ = (star v ᵥ* ((1 : Matrix Dom Dom ℂ) - P * Γ⁻¹ * P)ᴴ) ⬝ᵥ v := by
                rw [Matrix.star_mulVec]
          _ = star v ⬝ᵥ (((1 : Matrix Dom Dom ℂ) - P * Γ⁻¹ * P) *ᵥ v) := by
                rw [hH.eq, ← dotProduct_mulVec]
      have h := congr_arg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    let w : Dom → ℂ := Γ⁻¹ *ᵥ (P *ᵥ v)
    let z : Dom → ℂ := v - P *ᵥ w
    have hq_nn : 0 ≤ (star z ⬝ᵥ z).re := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp Matrix.PosSemidef.one).2 z
      simpa [Matrix.one_mulVec] using (Complex.nonneg_iff.mp h).1
    have hquadA : star v ⬝ᵥ ((P * Γ⁻¹ * P) *ᵥ v) = star w ⬝ᵥ (Γ *ᵥ w) := by
      have hΓw : Γ *ᵥ w = P *ᵥ v := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, hΓ_inv_mul, Matrix.one_mulVec]
      calc star v ⬝ᵥ ((P * Γ⁻¹ * P) *ᵥ v)
          = star v ⬝ᵥ (P *ᵥ w) := by simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star v ᵥ* Pᴴ) ⬝ᵥ w := by rw [hP_herm, dotProduct_mulVec]
        _ = star (P *ᵥ v) ⬝ᵥ w := by rw [Matrix.star_mulVec]
        _ = star (Γ *ᵥ w) ⬝ᵥ w := by rw [hΓw]
        _ = (star w ᵥ* Γᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
        _ = star w ⬝ᵥ (Γ *ᵥ w) := by rw [hΓ.isHermitian.eq, ← dotProduct_mulVec]
    have hvPw : star v ⬝ᵥ (P *ᵥ w) = star w ⬝ᵥ (Γ *ᵥ w) := by
      rw [← hquadA]; simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hPwv : star (P *ᵥ w) ⬝ᵥ v = star w ⬝ᵥ (Γ *ᵥ w) := by
      have hconj : star (star v ⬝ᵥ (P *ᵥ w)) = star (P *ᵥ w) ⬝ᵥ v := by
        rw [star_dotProduct, star_star, dotProduct_comm]
      rw [← hconj, hvPw]
      have hreal : star (star w ⬝ᵥ (Γ *ᵥ w)) = star w ⬝ᵥ (Γ *ᵥ w) := by
        calc star (star w ⬝ᵥ (Γ *ᵥ w))
            = star (Γ *ᵥ w) ⬝ᵥ w := by rw [star_dotProduct, star_star, dotProduct_comm]
          _ = (star w ᵥ* Γᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
          _ = star w ⬝ᵥ (Γ *ᵥ w) := by rw [hΓ.isHermitian.eq, ← dotProduct_mulVec]
      exact hreal
    have hPwPw : (star (P *ᵥ w) ⬝ᵥ (P *ᵥ w)).re ≤ (star w ⬝ᵥ (Γ *ᵥ w)).re := by
      have h1 : star (P *ᵥ w) ⬝ᵥ (P *ᵥ w) = star w ⬝ᵥ (P *ᵥ w) := by
        calc star (P *ᵥ w) ⬝ᵥ (P *ᵥ w)
            = (star w ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ w) := by rw [Matrix.star_mulVec]
          _ = star w ⬝ᵥ (P *ᵥ (P *ᵥ w)) := by rw [hP_herm, ← dotProduct_mulVec]
          _ = star w ⬝ᵥ (P *ᵥ w) := by rw [Matrix.mulVec_mulVec, hP_idem]
      have hdiff := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (Matrix.le_iff.mp hle)).2 w)).1
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hdiff
      rw [h1]; linarith
    have hexpand : star z ⬝ᵥ z =
        star v ⬝ᵥ v - star w ⬝ᵥ (Γ *ᵥ w) - star w ⬝ᵥ (Γ *ᵥ w) + star (P *ᵥ w) ⬝ᵥ (P *ᵥ w) := by
      dsimp only [z]
      rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hvPw, hPwv]
      ring
    rw [hexpand, Complex.add_re, Complex.sub_re, Complex.sub_re] at hq_nn
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hquadA, Complex.sub_re]
    linarith

/-- Step 4 of Lemma 9.2: for every `Γ ≻ 0`,
`sSup_{W ∈ suppWitnessSet f μ} ⟨Γ⁻¹, W ⊙ |μ⟩⟨μ|⟩ = max_{s ∈ Ω} opNorm (P_s * Γ⁻¹ * P_s)`,
where `P_s` is the diagonal projector onto `supp(μ) ∩ f⁻¹(s)`. -/
lemma sSup_suppWitnessSet_hsInnerRe_eq_max_opNorm {Dom Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype Ω] {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ) {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef) :
    let P : Ω → Matrix Dom Dom ℂ := fun s =>
      Matrix.diagonal fun x =>
        @ite ℂ (x ∈ distSupp μ ∧ s ∈ f x) (Classical.propDecidable _) 1 0
    sSup ((fun W => hsInnerRe Γ⁻¹ (W ⊙ distProj μ)) '' suppWitnessSet f μ) =
      sSup ((fun s : Ω => opNorm (P s * Γ⁻¹ * P s)) '' Set.univ) := by
  classical
  intro P
  have hL_ne : (suppWitnessSet f μ).Nonempty :=
    ⟨(1 : Matrix Dom Dom ℂ) ⊙ subIndicator (distSupp μ),
      hadamard_subIndicator_mem_suppWitnessSet (one_mem_witnessSet hμ hnonempty)⟩
  have hDom_ne : Nonempty Dom := by
    by_contra h
    have h0 : ∑ x : Dom, μ x = 0 := Finset.sum_eq_zero fun x _ => (h ⟨x⟩).elim
    linarith [hμ.2]
  have hΩ_ne : Nonempty Ω := by
    obtain ⟨x₀⟩ := hDom_ne
    obtain ⟨s₀, _⟩ := hnonempty x₀
    exact ⟨s₀⟩
  have hR_ne : ((fun s : Ω => opNorm (P s * Γ⁻¹ * P s)) '' Set.univ).Nonempty := by
    obtain ⟨s₀⟩ := hΩ_ne
    exact ⟨_, s₀, Set.mem_univ s₀, rfl⟩
  have hR_bdd : BddAbove ((fun s : Ω => opNorm (P s * Γ⁻¹ * P s)) '' Set.univ) :=
    (Set.finite_univ.image _).bddAbove
  have hP_herm : ∀ s : Ω, (P s)ᴴ = P s := fun s => by
    ext x y; by_cases hxy : x = y
    · subst hxy; by_cases h : x ∈ distSupp μ ∧ s ∈ f x <;> simp [P, h]
    · simp [P, hxy, Ne.symm hxy]
  have hP_idem : ∀ s : Ω, P s * P s = P s := fun s => by
    ext x y; simp only [P, Matrix.diagonal_mul_diagonal]
    by_cases hxy : x = y
    · subst hxy; by_cases h : x ∈ distSupp μ ∧ s ∈ f x <;> simp [h]
    · simp [hxy]
  -- Helper: any PSD matrix with diagonal 0 at x has row/col x equal to 0
  have hpsd_zero_row : ∀ {A : Matrix Dom Dom ℂ}, A.PosSemidef →
      ∀ x y : Dom, A x x = 0 → A x y = 0 := by
    intro A hA x y hx
    by_contra hne
    -- Test on vector v = t e_x + A x y e_y? Simpler: star v · A v ≥ 0 for v = c e_x + e_y
    let z : ℂ := A x y
    let v : Dom → ℂ := fun k => (if k = x then -star z else 0) + (if k = y then (1 : ℂ) else 0)
    -- Better: scale e_x by t * (-star z)
    have hforall : ∀ t : ℝ, 0 ≤ -2 * t * ‖z‖ ^ 2 + (A y y).re := fun t => by
      let vt : Dom → ℂ := -((t : ℂ) * z) • Pi.single x 1 + Pi.single y 1
      have hq := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 vt)).1
      have hxy_ne : x ≠ y := by intro h; subst h; exact hne hx
      have hAx : A y x = star z := by
        have h := congr_fun (congr_fun hA.isHermitian.eq y) x
        simpa [Matrix.conjTranspose_apply, z] using h.symm
      have hcalc : star vt ⬝ᵥ (A *ᵥ vt) =
          -(t : ℂ) * (star z * z) - (t : ℂ) * (z * star z) + A y y := by
        have he : ∀ a b : Dom, star (Pi.single a (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single b 1) = A a b := by
          intro a b; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        dsimp only [vt]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, add_dotProduct,
          dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_smul, he x x, he x y, he y x, he y y, hx, hAx]
        simp only [star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, smul_eq_mul, z]
        ring
      rw [hcalc] at hq
      have hz1 : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hz2 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hz1]
      rw [hz1, hz2] at hq
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hq
      linarith
    have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hbad := hforall ((|(A y y).re| + 1) / (2 * ‖z‖ ^ 2))
    have hsimp : -2 * ((|(A y y).re| + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 = -(|(A y y).re| + 1) := by
      have hne0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      field_simp
    rw [hsimp] at hbad
    linarith [le_abs_self (A y y).re]
  have hupper : ∀ W ∈ suppWitnessSet f μ,
      hsInnerRe Γ⁻¹ (W ⊙ distProj μ) ≤
        sSup ((fun s : Ω => opNorm (P s * Γ⁻¹ * P s)) '' Set.univ) := by
    intro W hW
    rcases hW.1 with ⟨W', hW'_psd, hW'_zero, hW'_sum, hW_tr⟩
    let X : Ω → Matrix Dom Dom ℂ := fun s => W' s ⊙ distProj μ
    have hX_psd : ∀ s : Ω, (X s).PosSemidef := fun s => (hW'_psd s).hadamard (distProj_posSemidef μ)
    have hX_sum : ∑ s : Ω, X s = W ⊙ distProj μ := by
      ext x y; simp only [X, ← hW'_sum, Matrix.sum_apply, Matrix.hadamard_apply, Finset.sum_mul]
    have hX_supp : ∀ s : Ω, P s * X s * P s = X s := fun s => by
      ext x y
      simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : (x ∈ distSupp μ ∧ s ∈ f x) ∧ (y ∈ distSupp μ ∧ s ∈ f y)
      · simp [h.1, h.2]
      · have hzero : X s x y = 0 := by
          by_cases hx : x ∈ distSupp μ ∧ s ∈ f x
          · have hy : ¬ (y ∈ distSupp μ ∧ s ∈ f y) := fun hy => h ⟨hx, hy⟩
            have hXyy : X s y y = 0 := by
              by_cases hyμ : y ∈ distSupp μ
              · have hsy : s ∉ f y := fun hsy => hy ⟨hyμ, hsy⟩
                simp [X, Matrix.hadamard_apply, hW'_zero y s hsy]
              · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hyμ) (hμ.1 y)
                simp [X, Matrix.hadamard_apply, distProj_apply, hy0]
            have hconj := congr_fun (congr_fun (hX_psd s).isHermitian.eq x) y
            simp only [Matrix.conjTranspose_apply] at hconj
            rw [← hconj, hpsd_zero_row (hX_psd s) y x hXyy, star_zero]
          · have hXxx : X s x x = 0 := by
              by_cases hxμ : x ∈ distSupp μ
              · have hsx : s ∉ f x := fun hsx => hx ⟨hxμ, hsx⟩
                simp [X, Matrix.hadamard_apply, hW'_zero x s hsx]
              · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hxμ) (hμ.1 x)
                simp [X, Matrix.hadamard_apply, distProj_apply, hx0]
            exact hpsd_zero_row (hX_psd s) x y hXxx
        split_ifs <;> simp [hzero]
    have hX_inner : ∀ s : Ω, hsInnerRe Γ⁻¹ (X s) ≤ opNorm (P s * Γ⁻¹ * P s) * (X s).trace.re := by
      intro s
      have h1 : hsInnerRe Γ⁻¹ (X s) = hsInnerRe (P s * Γ⁻¹ * P s) (X s) := by
        conv_lhs => rw [← hX_supp s]
        rw [hsInnerRe_def, hsInnerRe_def, hsInner_def, hsInner_def]
        congr 1
        rw [(posDef_inv hΓ).isHermitian.eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hP_herm s, (posDef_inv hΓ).isHermitian.eq]
        calc (Γ⁻¹ * (P s * X s * P s)).trace
            = ((Γ⁻¹ * (P s * X s)) * P s).trace := by simp only [Matrix.mul_assoc]
          _ = (P s * (Γ⁻¹ * (P s * X s))).trace := Matrix.trace_mul_comm _ _
          _ = (P s * (Γ⁻¹ * P s) * X s).trace := by simp only [Matrix.mul_assoc]
      rw [h1]
      have hA_psd : (P s * Γ⁻¹ * P s).PosSemidef := by
        have h := (posDef_inv hΓ).posSemidef.conjTranspose_mul_mul_same (P s)
        rwa [hP_herm s] at h
      have hA_le : P s * Γ⁻¹ * P s ≤ (opNorm (P s * Γ⁻¹ * P s) : ℂ) • (1 : Matrix Dom Dom ℂ) :=
        ((opNorm_le_iff_loewner hA_psd.isHermitian (opNorm_nonneg _)).mp le_rfl).2
      have h2 := hsInnerRe_mono_left hA_le (hX_psd s)
      simpa [hsInnerRe_def, hsInner_def, Complex.mul_re, Complex.star_def,
        Complex.conj_ofReal] using h2
    have htr_sum : ∑ s : Ω, (X s).trace.re = 1 := by
      have h1 : (∑ s : Ω, X s).trace = 1 := by rw [hX_sum, hW_tr]
      rw [Matrix.trace_sum] at h1
      have := congr_arg Complex.re h1
      simpa [Complex.re_sum] using this
    have hsum_inner : hsInnerRe Γ⁻¹ (W ⊙ distProj μ) = ∑ s : Ω, hsInnerRe Γ⁻¹ (X s) := by
      rw [← hX_sum, hsInnerRe_def, hsInner_def, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rfl
    rw [hsum_inner]
    set M := sSup ((fun s : Ω => opNorm (P s * Γ⁻¹ * P s)) '' Set.univ)
    calc ∑ s : Ω, hsInnerRe Γ⁻¹ (X s)
        ≤ ∑ s : Ω, opNorm (P s * Γ⁻¹ * P s) * (X s).trace.re :=
          Finset.sum_le_sum fun s _ => hX_inner s
      _ ≤ ∑ s : Ω, M * (X s).trace.re := Finset.sum_le_sum fun s _ => by
          have htr_nn : 0 ≤ (X s).trace.re := by
            simpa [hsInnerRe_def,
              hsInner_def] using hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one
              (hX_psd s)
          exact mul_le_mul_of_nonneg_right (le_csSup hR_bdd ⟨s, Set.mem_univ s, rfl⟩) htr_nn
      _ = M := by rw [← Finset.mul_sum, htr_sum, mul_one]
  have hL_bdd : BddAbove ((fun W => hsInnerRe Γ⁻¹ (W ⊙ distProj μ)) '' suppWitnessSet f μ) :=
    ⟨_, by rintro _ ⟨W, hW, rfl⟩; exact hupper W hW⟩
  refine le_antisymm (csSup_le (hL_ne.image _) (by rintro _ ⟨W, hW, rfl⟩; exact hupper W hW)) ?_
  refine csSup_le hR_ne ?_
  rintro _ ⟨s, _, rfl⟩
  dsimp only
  let A : Matrix Dom Dom ℂ := P s * Γ⁻¹ * P s
  change opNorm A ≤ _
  have hA_psd : A.PosSemidef := by
    have h := (posDef_inv hΓ).posSemidef.conjTranspose_mul_mul_same (P s)
    rwa [hP_herm s] at h
  by_cases hA0 : opNorm A = 0
  · rw [hA0]
    obtain ⟨W₀, hW₀⟩ := hL_ne
    exact (hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ).posSemidef
      ((witnessSet_posSemidef hW₀.1).hadamard (distProj_posSemidef μ))).trans
      (le_csSup hL_bdd ⟨W₀, hW₀, rfl⟩)
  have hA_pos : 0 < opNorm A := lt_of_le_of_ne (opNorm_nonneg A) (Ne.symm hA0)
  -- Pick eigenvector v of A for eigenvalue opNorm A
  have hex_eig : ∃ i₀ : Dom, hA_psd.isHermitian.eigenvalues i₀ = opNorm A := by
    let eMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => hA_psd.isHermitian.eigenvalues i
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => hA_psd.isHermitian.eigenvalues i)
    refine ⟨i₀, le_antisymm ?_ ?_⟩
    · rw [opNorm_conj_eigenvalues hA_psd.isHermitian]
      have hnn : 0 ≤ hA_psd.isHermitian.eigenvalues i₀ := hA_psd.eigenvalues_nonneg i₀
      have hle : ‖(hA_psd.isHermitian.eigenvalues i₀ : ℂ)‖₊ ≤
          Finset.univ.sup fun i => ‖(hA_psd.isHermitian.eigenvalues i : ℂ)‖₊ :=
        Finset.le_sup (f := fun i => ‖(hA_psd.isHermitian.eigenvalues i : ℂ)‖₊)
          (Finset.mem_univ i₀)
      have hle' : (‖(hA_psd.isHermitian.eigenvalues i₀ : ℂ)‖₊ : ℝ) ≤
          ((Finset.univ.sup fun i => ‖(hA_psd.isHermitian.eigenvalues i : ℂ)‖₊ : NNReal) : ℝ) := by
        exact_mod_cast hle
      simpa [Complex.norm_real, abs_of_nonneg hnn] using hle'
    · -- opNorm A ≤ eMax since 0 ≤ A ≤ eMax • 1
      have he_nn : 0 ≤ eMax := (hA_psd.eigenvalues_nonneg i₀).trans (hi₀ ▸ le_rfl)
      rw [← hi₀]
      change opNorm A ≤ eMax
      rw [opNorm_le_iff_loewner hA_psd.isHermitian he_nn]
      refine ⟨?_, ?_⟩
      · rw [Matrix.le_iff, sub_neg_eq_add]
        exact hA_psd.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr he_nn))
      · let U : Matrix Dom Dom ℂ := (hA_psd.isHermitian.eigenvectorUnitary : Matrix Dom Dom ℂ)
        have hU : U ∈ unitaryGroup Dom ℂ := hA_psd.isHermitian.eigenvectorUnitary.2
        have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
        have hA_eq : A = U * Matrix.diagonal (fun i => (hA_psd.isHermitian.eigenvalues i : ℂ)) *
            Uᴴ := isHermitian_eq_unitary_diag hA_psd.isHermitian
        have he_eq : (eMax : ℂ) • (1 : Matrix Dom Dom ℂ) =
            U * Matrix.diagonal (fun _ : Dom => (eMax : ℂ)) * Uᴴ := by
          have h1 : (1 : Matrix Dom Dom ℂ) = U * Matrix.diagonal (fun _ : Dom => (1 : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
          conv_lhs => rw [h1]
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2; ext x y; by_cases hxy : x = y <;> simp [hxy]
        rw [Matrix.le_iff, hA_eq, he_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
        have hd_psd : (Matrix.diagonal (fun _ : Dom => (eMax : ℂ)) -
            Matrix.diagonal (fun i => (hA_psd.isHermitian.eigenvalues i : ℂ))).PosSemidef := by
          have hrew : Matrix.diagonal (fun _ : Dom => (eMax : ℂ)) -
              Matrix.diagonal (fun i => (hA_psd.isHermitian.eigenvalues i : ℂ)) =
              Matrix.diagonal (fun i => (((eMax - hA_psd.isHermitian.eigenvalues i : ℝ) : ℂ))) := by
            ext x y; by_cases hxy : x = y
            · subst hxy; simp
            · simp [hxy]
          rw [hrew, Matrix.posSemidef_diagonal_iff]
          intro i
          exact Complex.zero_le_real.mpr (sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ i)))
        have hUconj : U * (Matrix.diagonal (fun _ : Dom => (eMax : ℂ)) -
              Matrix.diagonal (fun i => (hA_psd.isHermitian.eigenvalues i : ℂ))) * Uᴴ =
            (Uᴴ)ᴴ * (Matrix.diagonal (fun _ : Dom => (eMax : ℂ)) -
              Matrix.diagonal (fun i => (hA_psd.isHermitian.eigenvalues i : ℂ))) * Uᴴ := by
          rw [Matrix.conjTranspose_conjTranspose]
        rw [hUconj]; exact hd_psd.conjTranspose_mul_mul_same Uᴴ
  obtain ⟨i₀, hi₀⟩ := hex_eig
  let v : Dom → ℂ := (hA_psd.isHermitian.eigenvectorBasis i₀).ofLp
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have h1 := hA_psd.isHermitian.eigenvectorBasis.orthonormal.1 i₀
    have hsq : (star v ⬝ᵥ v).re = 1 := by
      have heuc : (star v ⬝ᵥ v).re = ‖hA_psd.isHermitian.eigenvectorBasis i₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [v, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [heuc, h1, one_pow]
    have him : (star v ⬝ᵥ v).im = 0 := by
      rw [dotProduct, Complex.im_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_im]
    exact Complex.ext (by simpa using hsq) (by simpa using him)
  have hAv : A *ᵥ v = (opNorm A : ℂ) • v := by
    ext x
    have h := congr_fun (hA_psd.isHermitian.mulVec_eigenvectorBasis i₀) x
    simpa [v, hi₀, Complex.real_smul] using h
  have hPv : P s *ᵥ v = v := by
    have h1 : P s *ᵥ (A *ᵥ v) = A *ᵥ v := by
      simp only [A, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP_idem s]
    rw [hAv, Matrix.mulVec_smul] at h1
    have hne : (opNorm A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hA_pos)
    exact smul_right_injective _ hne h1
  have hv_zero : ∀ x : Dom, ¬ (x ∈ distSupp μ ∧ s ∈ f x) → v x = 0 := fun x hx => by
    have h := congr_fun hPv x
    simp only [P, Matrix.mulVec_diagonal, hx, ↓reduceIte, zero_mul] at h
    exact h.symm
  let w : Dom → ℂ := fun x => if x ∈ distSupp μ then v x / (Real.sqrt (μ x) : ℂ) else 0
  let W : Matrix Dom Dom ℂ := Matrix.vecMulVec w (star w)
  have hW_psd : W.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u => ?_⟩
    · ext x y; simp [W, Matrix.vecMulVec_apply, mul_comm]
    · have hq : star u ⬝ᵥ (W *ᵥ u) = star (star w ⬝ᵥ u) * (star w ⬝ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec, W, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      exact Complex.zero_le_real.mpr (sq_nonneg _)
  have hW_had : W ⊙ distProj μ = Matrix.vecMulVec v (star v) := by
    ext x y
    simp only [W, Matrix.hadamard_apply, Matrix.vecMulVec_apply, distProj_apply, w, Pi.star_apply]
    by_cases hx : x ∈ distSupp μ
    · by_cases hy : y ∈ distSupp μ
      · have hsx : (Real.sqrt (μ x) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hx))
        have hsy : (Real.sqrt (μ y) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hy))
        simp only [hx, hy, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal]
        field_simp
      · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ.1 y)
        have hvy : v y = 0 := hv_zero y (fun h => hy h.1)
        simp [hx, hy, hy0, hvy]
    · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
      have hvx : v x = 0 := hv_zero x (fun h => hx h.1)
      simp [hx, hx0, hvx]
  have hW_mem : W ∈ suppWitnessSet f μ := by
    refine ⟨⟨fun t => if t = s then W else 0, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro t; dsimp only; split_ifs
      · exact hW_psd
      · exact Matrix.PosSemidef.zero
    · intro x t ht
      dsimp only; split_ifs with hts
      · subst hts
        have hvx : v x = 0 := hv_zero x (fun h => ht h.2)
        simp [W, Matrix.vecMulVec_apply, w, hvx]
      · simp
    · simp
    · rw [hW_had, Matrix.trace]
      have hsum : ∑ x : Dom, (Matrix.vecMulVec v (star v)).diag x = star v ⬝ᵥ v := by
        simp only [dotProduct, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hsum, hv_norm]
    · ext x y
      simp only [W, Matrix.hadamard_apply, subIndicator_apply,
        Matrix.vecMulVec_apply, w]
      by_cases hx : x ∈ distSupp μ
      · by_cases hy : y ∈ distSupp μ <;> simp [hx, hy]
      · simp [hx]
  have hW_val : hsInnerRe Γ⁻¹ (W ⊙ distProj μ) = opNorm A := by
    rw [hW_had, hsInnerRe_def, hsInner_def, (posDef_inv hΓ).isHermitian.eq]
    have htr : (Γ⁻¹ * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ (Γ⁻¹ *ᵥ v) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hq : star v ⬝ᵥ (Γ⁻¹ *ᵥ v) = (opNorm A : ℂ) := by
      calc star v ⬝ᵥ (Γ⁻¹ *ᵥ v)
          = star (P s *ᵥ v) ⬝ᵥ (Γ⁻¹ *ᵥ (P s *ᵥ v)) := by rw [hPv]
        _ = (star v ᵥ* (P s)ᴴ) ⬝ᵥ (Γ⁻¹ *ᵥ (P s *ᵥ v)) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (A *ᵥ v) := by
            rw [hP_herm s, ← dotProduct_mulVec]
            simp only [A, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (opNorm A : ℂ) := by rw [hAv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    rw [htr, hq, Complex.ofReal_re]
  rw [← hW_val]
  exact le_csSup hL_bdd ⟨W, hW_mem, rfl⟩

end MaxRelEntropyHelpers

end

end Papers.arxiv_2610_06835
