module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Nengkun Yu, Tianrun Zhao, "The
   Low-Individual-Degree Test Without the Diagonal-Lines Test Is Not Quantum-Sound",
   arXiv:2609.12346, https://arxiv.org/abs/2609.12346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12346.WeylMeasurements
import CslibFrontier.Probability.PMF.Uniform

/-!
# Perfect Acceptance of the Constructed Strategy

This module formalizes Section 5 of `arXiv:2609.12346` (`FormalLargeQ.tex`), proving perfect
self-consistency acceptance, refinement of point measurements by axis-parallel line measurements
(Lemma 10), perfect acceptance in both orientations of the axis-parallel lines test, and winning
probability `1` on the reduced low-individual-degree test.

## Main results

* `selfConsistencyProb_eq_zero_of_ne`, `quantumWinProb_selfConsistencyTest` (`FormalLargeQ.tex`,
  Section 5.1, perfect self-consistency).
* `pointProj_eq_sum_lineProj`, `lineProj_le_pointProj`, `pointProj_mul_lineProj_eq_zero_of_ne`
  (`FormalLargeQ.tex`, Lemma 10, `lem:line-refinement`, and lines 1209–1220).
* `axisParallelProb_eq_zero_of_ne`, `axisParallelRevProb_eq_zero_of_ne`,
  `quantumWinProb_axisParallelLinesTest`, `quantumWinProb_reducedLowIndividualDegreeTest`
  (`FormalLargeQ.tex`, Section 5.2, perfect axis-parallel and reduced-test acceptance).
-/

public section

namespace Papers.arxiv_2609_12346

open Cslib.PCP Cslib.PCP.LowIndividualDegree Cslib.Quantum Matrix Finset
open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators Kronecker MatrixOrder ComplexOrder

/-! ### General helper for perfect acceptance of a `QuantumStrategy` -/

/-- A `QuantumStrategy` wins a finite `TwoProverGame` with probability `1` whenever every rejected
answer pair on every positive-probability question pair has Born probability `0`. -/
theorem quantumWinProb_eq_one_of_reject_prob_eq_zero {X Y A B ι κ : Type*}
    [Finite X] [Finite Y] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (G : TwoProverGame X Y A B)
    (S : QuantumStrategy X Y A B ι κ)
    (hrej : ∀ x y a b, (x, y) ∈ G.questions.support → ¬ G.accepts x y a b →
      S.prob x y a b = 0) :
    G.quantumWinProb S = 1 := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  rw [G.quantumWinProb_eq_sum S]
  have hterm (x : X) (y : Y) :
      (G.questions (x, y)).toReal *
        (∑ a, ∑ b, if G.accepts x y a b then
          (star S.state.ofLp ⬝ᵥ (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ
            S.state.ofLp)).re else 0) =
        (G.questions (x, y)).toReal := by
    by_cases hxy : (x, y) ∈ G.questions.support
    · have hinner :
          (∑ a, ∑ b, if G.accepts x y a b then
            (star S.state.ofLp ⬝ᵥ (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ
              S.state.ofLp)).re else 0) =
          ∑ a, ∑ b, S.prob x y a b := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← S.prob_eq]
        split_ifs with hacc
        · rfl
        · exact (hrej x y a b hxy hacc).symm
      rw [hinner, S.sum_prob, mul_one]
    · have hz : G.questions (x, y) = 0 := (G.questions.apply_eq_zero_iff (x, y)).mpr hxy
      simp [hz]
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  have hsum : ∑ p : X × Y, G.questions p = 1 := by
    simpa [tsum_fintype] using G.questions.tsum_coe
  have htop : ∀ p ∈ (Finset.univ : Finset (X × Y)), G.questions p ≠ ⊤ :=
    fun p _ ↦ G.questions.apply_ne_top p
  rw [← ENNReal.toReal_sum htop, hsum, ENNReal.toReal_one]

/-- The winning probability in `reducedLowIndividualDegreeTest` is the equal-weight average of the
winning probabilities in `axisParallelLinesTest` and `selfConsistencyTest`
(`FormalLargeQ.tex:414-418`, Definition 3). -/
theorem quantumWinProb_reducedLowIndividualDegreeTest_eq {F ι κ : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (n d : ℕ)
    (S : QuantumStrategy (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) ι κ) :
    (reducedLowIndividualDegreeTest F n d).quantumWinProb S =
      ((axisParallelLinesTest F n d).quantumWinProb S +
        (selfConsistencyTest F n d).quantumWinProb S) / 2 := by
  classical
  simp only [TwoProverGame.quantumWinProb_eq_sum, reducedLowIndividualDegreeTest_questions,
    reducedLowIndividualDegreeTest_accepts, axisParallelLinesTest_questions,
    axisParallelLinesTest_accepts, selfConsistencyTest_questions, selfConsistencyTest_accepts,
    reducedLowIndividualDegreeQuestions_toReal]
  have hlin (x : Question F (n + 1)) :
      (∑ y : Question F (n + 1),
        ((axisQuestions (F := F) n (x, y)).toReal +
          (consistencyQuestions (F := F) (m := n + 1) (x, y)).toReal) / 2 *
          ∑ a, ∑ b, if accepts d x y a b then
            (star S.state.ofLp ⬝ᵥ (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ
              S.state.ofLp)).re else 0) =
      ((∑ y, (axisQuestions (F := F) n (x, y)).toReal *
          ∑ a, ∑ b, if accepts d x y a b then
            (star S.state.ofLp ⬝ᵥ (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ
              S.state.ofLp)).re else 0) +
       (∑ y, (consistencyQuestions (F := F) (m := n + 1) (x, y)).toReal *
          ∑ a, ∑ b, if accepts d x y a b then
            (star S.state.ofLp ⬝ᵥ (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ
              S.state.ofLp)).re else 0)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [hlin, ← Finset.sum_div, Finset.sum_add_distrib]

/-! ### Section 5.1: Perfect self-consistency -/

/-- Joint Born amplitude `p_self(a, b) = ⟨Φ| A_a^u ⊗ (A_b^u)ᵀ |Φ⟩` on same-point queries
(`FormalLargeQ.tex:1079`). -/
noncomputable def selfConsistencyProb {q : ℕ} [NeZero q] (u : Point (ZMod q) 2)
    (a b : ZMod q) : ℂ :=
  star (maxEntangledState q).ofLp ⬝ᵥ
    (((pointProj u a ⊗ₖ (pointProj u b)ᵀ) *ᵥ (maxEntangledState q).ofLp))

/-- Exact evaluation of `p_self(a, b)` (`FormalLargeQ.tex:1103-1109`). -/
theorem selfConsistencyProb_eq {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) (a b : ZMod q) :
    selfConsistencyProb u a b =
      if a = b then (Fintype.card (BasisIdx q) : ℂ)⁻¹ * (pointProj u a).trace else 0 := by
  rw [selfConsistencyProb, maxEntangledState_kronecker_eq_trace, Matrix.transpose_transpose,
    pointProj_mul_pointProj hq]
  split_ifs <;> simp

/-- Distinct answers at the same point have probability `0` (`FormalLargeQ.tex:1111`):
`p_self(a, b) = 0` whenever `a ≠ b`. -/
theorem selfConsistencyProb_eq_zero_of_ne {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) {a b : ZMod q} (hab : a ≠ b) :
    selfConsistencyProb u a b = 0 := by
  rw [selfConsistencyProb_eq hq]
  simp [hab]

/-- **Perfect self-consistency** (`FormalLargeQ.tex:1111-1113`): the constructed strategy passes
the self-consistency test with probability `1`. -/
theorem quantumWinProb_selfConsistencyTest {q : ℕ} [Fact q.Prime] (hq : Odd q) :
    (selfConsistencyTest (ZMod q) 1 2).quantumWinProb
      (constructedStrategy q hq).toQuantumStrategy = 1 := by
  refine quantumWinProb_eq_one_of_reject_prob_eq_zero _ _ fun x y ansA ansB hxy hrej ↦ ?_
  simp only [selfConsistencyTest_questions, consistencyQuestions, PMF.support_map, Set.mem_image,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at hxy
  obtain ⟨u, hxy⟩ := hxy
  injection hxy with hx hy
  subst hx hy
  rw [selfConsistencyTest_accepts] at hrej
  cases ansA with
  | inr g =>
    rw [QuantumStrategy.prob_eq, ProjectiveStrategy.toQuantumStrategy_alice_point_effect_inr]
    simp
  | inl a =>
    cases ansB with
    | inr g =>
      rw [QuantumStrategy.prob_eq, ProjectiveStrategy.toQuantumStrategy_bob_point_effect_inr]
      simp
    | inl b =>
      have hab : a ≠ b := fun h ↦ hrej (by simp [accepts, acceptsWithDiagonalCap, h])
      rw [QuantumStrategy.prob_eq, ProjectiveStrategy.toQuantumStrategy_alice_point_effect,
        ProjectiveStrategy.toQuantumStrategy_bob_point_effect,
        ProjectiveStrategy.toQuantumStrategy_state, constructedStrategy_state,
        constructedStrategy_alicePoint_effect, constructedStrategy_bobPoint_effect]
      change (selfConsistencyProb u a b).re = 0
      rw [selfConsistencyProb_eq_zero_of_ne hq u hab, Complex.zero_re]

/-! ### Lemma 10 and Section 5.2: Line refinement and perfect axis-parallel acceptance -/

/-- Character-sum identity on fibers `{λ ∈ S_ℓ^* : λ(w(u)) = a}` (`FormalLargeQ.tex:1143-1148`). -/
theorem sum_lineDual_fiber_stdAddChar {q : ℕ} [Fact q.Prime]
    {ℓ : Finset (Point (ZMod q) 2)} {u : Point (ZMod q) 2} (hu : u ∈ ℓ)
    (a : ZMod q) (v : lineLabelSubspace ℓ) :
    (∑ lam ∈ lineDualFinset ℓ with inducedLineAnswer lam ⟨u, hu⟩ = a,
        ZMod.stdAddChar (-lam v)) =
      (q : ℂ)⁻¹ * (Nat.card (lineLabelSubspace ℓ) : ℂ) *
        ∑ t : ZMod q, if v.val = t • pointLabel u then ZMod.stdAddChar (-(t * a)) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  let wu : lineLabelSubspace ℓ := ⟨pointLabel u, pointLabel_mem_lineLabelSubspace hu⟩
  have hind (lam : LineDual ℓ) :
      (if inducedLineAnswer lam ⟨u, hu⟩ = a then ZMod.stdAddChar (-lam v) else 0) =
        (q : ℂ)⁻¹ * ∑ t : ZMod q,
          ZMod.stdAddChar (-(t * a)) * ZMod.stdAddChar (lam (t • wu - v)) := by
    have horth := sum_stdAddChar_mul (q := q) (lam wu - a)
    have hrew : (∑ t : ZMod q,
          ZMod.stdAddChar (-(t * a)) * ZMod.stdAddChar (lam (t • wu - v))) =
        (∑ t : ZMod q, ZMod.stdAddChar (t * (lam wu - a))) * ZMod.stdAddChar (-lam v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← ZMod.stdAddChar.map_add_eq_mul, ← ZMod.stdAddChar.map_add_eq_mul]
      congr 1
      simp only [map_sub, map_smul, smul_eq_mul]
      ring
    rw [hrew, horth, inducedLineAnswer_apply]
    by_cases h : lam wu = a
    · simp [wu, h, ← mul_assoc, inv_mul_cancel₀ hq0]
    · have hsub : lam wu - a ≠ 0 := sub_ne_zero.mpr h
      simp [wu, h, hsub]
  rw [Finset.sum_filter]
  simp_rw [hind, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, mul_assoc]
  congr 1
  have hterm (t : ZMod q) :
      ZMod.stdAddChar (-(t * a)) *
        (∑ lam ∈ lineDualFinset ℓ, ZMod.stdAddChar (lam (t • wu - v))) =
      (Nat.card (lineLabelSubspace ℓ) : ℂ) *
        (if v.val = t • pointLabel u then ZMod.stdAddChar (-(t * a)) else 0) := by
    rw [sum_lineDual_stdAddChar (t • wu - v)]
    have hiff : t • wu - v = 0 ↔ v.val = t • pointLabel u := by
      rw [sub_eq_zero, eq_comm, Subtype.ext_iff]
      rfl
    by_cases hv : v.val = t • pointLabel u
    · have hv0 : t • wu - v = 0 := hiff.mpr hv
      simp [hv0, hv, mul_comm]
    · have hv0 : t • wu - v ≠ 0 := mt hiff.mp hv
      simp [hv0, hv]
  simp_rw [hterm, ← Finset.mul_sum]

/-- **Line measurements refine point measurements** (`FormalLargeQ.tex:1120-1127`, Lemma 10):
for every axis-parallel line `ℓ`, `u ∈ ℓ`, and `a ∈ 𝔽_q`,
`A_a^u = ∑_{g : g(u) = a} B_g^ℓ`. -/
theorem pointProj_eq_sum_lineProj {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (hℓ : IsAxisParallelLine 2 ℓ)
    {u : Point (ZMod q) 2} (hu : u ∈ ℓ) (a : ZMod q) :
    pointProj u a =
      ∑ g : LinePoly (ZMod q) ℓ 2 with g ⟨u, hu⟩ = a, lineProj g.toFun := by
  classical
  have hcard0 : (Nat.card (lineLabelSubspace ℓ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have happ (lam : LineDual ℓ) :
      inducedLinePoly hq hℓ lam ⟨u, hu⟩ = inducedLineAnswer lam ⟨u, hu⟩ :=
    congrFun ((LinePoly.toFun_eq_coe _).symm.trans (inducedLinePoly_toFun hq hℓ lam)) ⟨u, hu⟩
  -- Step 1: ungroup LinePoly fibers back to LineDual fibers
  have hungroup :
      (∑ g : LinePoly (ZMod q) ℓ 2 with g ⟨u, hu⟩ = a, lineProj g.toFun) =
      ∑ lam ∈ lineDualFinset ℓ with inducedLineAnswer lam ⟨u, hu⟩ = a, lineDualProj ℓ lam := by
    have hfilter (g : LinePoly (ZMod q) ℓ 2) :
        lineProj g.toFun =
          ∑ lam ∈ lineDualFinset ℓ with inducedLinePoly hq hℓ lam = g, lineDualProj ℓ lam := by
      rw [lineProj_eq_sum]
      refine Finset.sum_congr (by
        ext lam
        simp only [Finset.mem_filter]
        rw [← inducedLinePoly_toFun hq hℓ lam, ← LinePoly.ext_iff]) fun _ _ ↦ rfl
    simp_rw [hfilter]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext lam
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_lineDualFinset]
      exact ⟨fun ⟨g, hgu, hlg⟩ ↦ by rw [← hlg, happ] at hgu; exact hgu,
        fun hlu ↦ ⟨inducedLinePoly hq hℓ lam, by rw [happ]; exact hlu, rfl⟩⟩
    · intro g₁ _ g₂ _ hne
      exact Finset.disjoint_left.mpr fun lam h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hungroup]
  -- Step 2: expand lineDualProj, swap sums, and apply the fiber character-sum identity
  simp_rw [lineDualProj_eq_sum, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner (v : lineLabelSubspace ℓ) :
      (∑ x ∈ (lineDualFinset ℓ).filter (fun lam ↦ inducedLineAnswer lam ⟨u, hu⟩ = a),
        ZMod.stdAddChar (-x v) • weylOp v.val) =
      ((q : ℂ)⁻¹ * (Nat.card (lineLabelSubspace ℓ) : ℂ)) •
        ∑ t : ZMod q,
          if v.val = t • pointLabel u then ZMod.stdAddChar (-(t * a)) • weylOp v.val else 0 := by
    rw [← Finset.sum_smul, sum_lineDual_fiber_stdAddChar hu a v, mul_smul]
    congr 1
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hinner, ← Finset.smul_sum, smul_smul]
  have hcancel : (Nat.card (lineLabelSubspace ℓ) : ℂ)⁻¹ *
      ((q : ℂ)⁻¹ * (Nat.card (lineLabelSubspace ℓ) : ℂ)) = (q : ℂ)⁻¹ := by
    rw [mul_comm (q : ℂ)⁻¹, ← mul_assoc, inv_mul_cancel₀ hcard0, one_mul]
  rw [hcancel, Finset.sum_comm, pointProj_eq_sum]
  -- Step 3: for each t, only v = ⟨t • pointLabel u, ...⟩ contributes
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let vt : lineLabelSubspace ℓ :=
    ⟨t • pointLabel u, Submodule.smul_mem _ t (pointLabel_mem_lineLabelSubspace hu)⟩
  rw [Finset.sum_eq_single vt]
  · simp [vt]
  · intro v _ hne
    have hval : v.val ≠ t • pointLabel u := fun hv ↦ hne (Subtype.ext hv)
    simp [hval]
  · intro hnot
    exact absurd (mem_lineSubspaceFinset vt) hnot

/-- Loewner-order dominance `B_g^ℓ ≤ A^u_{g(u)}` (`FormalLargeQ.tex:1209-1211`). -/
theorem lineProj_le_pointProj {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (hℓ : IsAxisParallelLine 2 ℓ)
    {u : Point (ZMod q) 2} (hu : u ∈ ℓ) (g : LinePoly (ZMod q) ℓ 2) :
    lineProj g.toFun ≤ pointProj u (g ⟨u, hu⟩) := by
  let s : Finset (LinePoly (ZMod q) ℓ 2) :=
    Finset.univ.filter fun f ↦ f ⟨u, hu⟩ = g ⟨u, hu⟩
  have hg : g ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ g, rfl⟩
  rw [pointProj_eq_sum_lineProj hq hℓ hu (g ⟨u, hu⟩)]
  change lineProj g.toFun ≤ ∑ f ∈ s, lineProj f.toFun
  rw [← Finset.add_sum_erase s _ hg, Matrix.le_iff, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ fun f _ ↦
    posSemidef_of_hermitian_idempotent (lineProj_conjTranspose hq f.toFun)
      (by simpa using lineProj_mul_lineProj hq hℓ f.toFun f.toFun)

/-- Orthogonality of disagreeing point and line projectors (`FormalLargeQ.tex:1217-1220`):
`A_a^u B_g^ℓ = 0` whenever `a ≠ g(u)`. -/
theorem pointProj_mul_lineProj_eq_zero_of_ne {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (hℓ : IsAxisParallelLine 2 ℓ)
    {u : Point (ZMod q) 2} (hu : u ∈ ℓ) (g : LinePoly (ZMod q) ℓ 2) {a : ZMod q}
    (hne : a ≠ g ⟨u, hu⟩) :
    pointProj u a * lineProj g.toFun = 0 := by
  rw [pointProj_eq_sum_lineProj hq hℓ hu a, Finset.sum_mul]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  have hfg : f ≠ g := fun heq ↦ hne ((Finset.mem_filter.mp hf).2.symm.trans (by rw [heq]))
  rw [lineProj_mul_lineProj hq hℓ f.toFun g.toFun]
  simp [hfg]

/-- Reverse-order orthogonality `B_g^ℓ A_a^u = 0` whenever `a ≠ g(u)`
(`FormalLargeQ.tex:1239-1244`). -/
theorem lineProj_mul_pointProj_eq_zero_of_ne {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (hℓ : IsAxisParallelLine 2 ℓ)
    {u : Point (ZMod q) 2} (hu : u ∈ ℓ) (g : LinePoly (ZMod q) ℓ 2) {a : ZMod q}
    (hne : a ≠ g ⟨u, hu⟩) :
    lineProj g.toFun * pointProj u a = 0 := by
  rw [pointProj_eq_sum_lineProj hq hℓ hu a, Finset.mul_sum]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  have hgf : g ≠ f := fun heq ↦ hne ((Finset.mem_filter.mp hf).2.symm.trans (by rw [heq]))
  rw [lineProj_mul_lineProj hq hℓ g.toFun f.toFun]
  simp [hgf]

/-- Point-Alice / Line-Bob Born amplitude `p_axis(a, g) = ⟨Φ| A_a^u ⊗ (B_g^ℓ)ᵀ |Φ⟩`
(`FormalLargeQ.tex:1117`). -/
noncomputable def axisParallelProb {q : ℕ} [Fact q.Prime] {ℓ : Finset (Point (ZMod q) 2)}
    (u : Point (ZMod q) 2) (a : ZMod q) (g : LinePoly (ZMod q) ℓ 2) : ℂ :=
  star (maxEntangledState q).ofLp ⬝ᵥ
    (((pointProj u a ⊗ₖ (lineProj g.toFun)ᵀ) *ᵥ (maxEntangledState q).ofLp))

/-- Line-Alice / Point-Bob Born amplitude `p_axis^rev(g, a) = ⟨Φ| B_g^ℓ ⊗ (A_a^u)ᵀ |Φ⟩`
(`FormalLargeQ.tex:1237`). -/
noncomputable def axisParallelRevProb {q : ℕ} [Fact q.Prime] {ℓ : Finset (Point (ZMod q) 2)}
    (u : Point (ZMod q) 2) (g : LinePoly (ZMod q) ℓ 2) (a : ZMod q) : ℂ :=
  star (maxEntangledState q).ofLp ⬝ᵥ
    (((lineProj g.toFun ⊗ₖ (pointProj u a)ᵀ) *ᵥ (maxEntangledState q).ofLp))

/-- `p_axis(a, g) = 0` whenever `a ≠ g(u)` (`FormalLargeQ.tex:1224-1229`). -/
theorem axisParallelProb_eq_zero_of_ne {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (hℓ : IsAxisParallelLine 2 ℓ)
    {u : Point (ZMod q) 2} (hu : u ∈ ℓ) (g : LinePoly (ZMod q) ℓ 2) {a : ZMod q}
    (hne : a ≠ g ⟨u, hu⟩) :
    axisParallelProb u a g = 0 := by
  rw [axisParallelProb, maxEntangledState_kronecker_eq_trace, Matrix.transpose_transpose,
    pointProj_mul_lineProj_eq_zero_of_ne hq hℓ hu g hne, Matrix.trace_zero, mul_zero]

/-- `p_axis^rev(g, a) = 0` whenever `a ≠ g(u)` (`FormalLargeQ.tex:1237-1244`). -/
theorem axisParallelRevProb_eq_zero_of_ne {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (hℓ : IsAxisParallelLine 2 ℓ)
    {u : Point (ZMod q) 2} (hu : u ∈ ℓ) (g : LinePoly (ZMod q) ℓ 2) {a : ZMod q}
    (hne : a ≠ g ⟨u, hu⟩) :
    axisParallelRevProb u g a = 0 := by
  rw [axisParallelRevProb, maxEntangledState_kronecker_eq_trace, Matrix.transpose_transpose,
    lineProj_mul_pointProj_eq_zero_of_ne hq hℓ hu g hne, Matrix.trace_zero, mul_zero]

/-- **Perfect axis-parallel acceptance** (`FormalLargeQ.tex:1246-1247`): the constructed strategy
passes both orientations of the axis-parallel lines test with probability `1`. -/
theorem quantumWinProb_axisParallelLinesTest {q : ℕ} [Fact q.Prime] (hq : Odd q) :
    (axisParallelLinesTest (ZMod q) 1 2).quantumWinProb
      (constructedStrategy q hq).toQuantumStrategy = 1 := by
  refine quantumWinProb_eq_one_of_reject_prob_eq_zero _ _ fun x y ansA ansB hxy hrej ↦ ?_
  simp only [axisParallelLinesTest_questions, axisQuestions, PMF.mem_support_bind_iff,
    assignLineRoles, PMF.support_map, Set.mem_image,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at hxy
  rw [axisParallelLinesTest_accepts] at hrej
  obtain ⟨u, i, role, hrole⟩ := hxy
  set ℓpts : Finset (Point (ZMod q) 2) := linePoints u (Pi.single i (1 : ZMod q))
  have hℓ : IsAxisParallelLine 2 ℓpts := isAxisParallelLine_linePoints u i
  let ℓ : AxisParallelLine (ZMod q) 2 := ⟨ℓpts, hℓ⟩
  have hu : u ∈ ℓpts := by simpa [ℓpts] using mem_linePoints u (Pi.single i (1 : ZMod q)) 0
  cases role with
  | true =>
    injection hrole with hx hy
    subst hx hy
    cases ansB with
    | inr gB =>
      rw [QuantumStrategy.prob_eq, ProjectiveStrategy.toQuantumStrategy_bob_point_effect_inr]
      simp
    | inl a =>
      rw [QuantumStrategy.prob_eq,
        ProjectiveStrategy.toQuantumStrategy_alice_axis_effect _ ℓ ansA,
        ProjectiveStrategy.toQuantumStrategy_bob_point_effect,
        ProjectiveStrategy.toQuantumStrategy_state, constructedStrategy_state,
        constructedStrategy_bobPoint_effect]
      have hsum0 :
          (∑ f : LinePoly (ZMod q) ℓ.points 2 with
              (Sum.inr ⟨ℓ.points, f.toFun⟩ : Answer (ZMod q) 2) = ansA,
              ((constructedStrategy q hq).aliceLine ℓ).effect f) ⊗ₖ
            (pointProj u a)ᵀ =
          ∑ f : LinePoly (ZMod q) ℓ.points 2 with
              (Sum.inr ⟨ℓ.points, f.toFun⟩ : Answer (ZMod q) 2) = ansA,
              (lineProj f.toFun ⊗ₖ (pointProj u a)ᵀ) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp [Matrix.sum_apply, Finset.sum_mul]
      rw [hsum0, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hansA : (Sum.inr ⟨ℓpts, f.toFun⟩ : Answer (ZMod q) 2) = ansA :=
        (Finset.mem_filter.mp hf).2
      have hne : a ≠ f ⟨u, hu⟩ := by
        intro heq
        apply hrej
        rw [← hansA]
        exact ⟨rfl, f.hasDegree, hu, heq.symm⟩
      change (axisParallelRevProb u f a).re = 0
      rw [axisParallelRevProb_eq_zero_of_ne hq hℓ hu f hne, Complex.zero_re]
  | false =>
    injection hrole with hx hy
    subst hx hy
    cases ansA with
    | inr gA =>
      rw [QuantumStrategy.prob_eq, ProjectiveStrategy.toQuantumStrategy_alice_point_effect_inr]
      simp
    | inl a =>
      rw [QuantumStrategy.prob_eq, ProjectiveStrategy.toQuantumStrategy_alice_point_effect,
        ProjectiveStrategy.toQuantumStrategy_bob_axis_effect _ ℓ ansB,
        ProjectiveStrategy.toQuantumStrategy_state, constructedStrategy_state,
        constructedStrategy_alicePoint_effect]
      have hsum0 :
          pointProj u a ⊗ₖ
            (∑ f : LinePoly (ZMod q) ℓ.points 2 with
              (Sum.inr ⟨ℓ.points, f.toFun⟩ : Answer (ZMod q) 2) = ansB,
              ((constructedStrategy q hq).bobLine ℓ).effect f) =
          ∑ f : LinePoly (ZMod q) ℓ.points 2 with
              (Sum.inr ⟨ℓ.points, f.toFun⟩ : Answer (ZMod q) 2) = ansB,
              (pointProj u a ⊗ₖ (lineProj f.toFun)ᵀ) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp [Matrix.sum_apply, Finset.mul_sum]
      rw [hsum0, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hansB : (Sum.inr ⟨ℓpts, f.toFun⟩ : Answer (ZMod q) 2) = ansB :=
        (Finset.mem_filter.mp hf).2
      have hne : a ≠ f ⟨u, hu⟩ := by
        intro heq
        apply hrej
        rw [← hansB]
        exact ⟨rfl, f.hasDegree, hu, heq.symm⟩
      change (axisParallelProb u a f).re = 0
      rw [axisParallelProb_eq_zero_of_ne hq hℓ hu f hne, Complex.zero_re]

/-- **Perfect acceptance on the reduced low-individual-degree test** (`FormalLargeQ.tex:474-476`,
Section 5): the constructed strategy is accepted by `reducedLowIndividualDegreeTest (ZMod q) 1 2`
with probability `1`. -/
theorem quantumWinProb_reducedLowIndividualDegreeTest {q : ℕ} [Fact q.Prime] (hq : Odd q) :
    (reducedLowIndividualDegreeTest (ZMod q) 1 2).quantumWinProb
      (constructedStrategy q hq).toQuantumStrategy = 1 := by
  rw [quantumWinProb_reducedLowIndividualDegreeTest_eq,
    quantumWinProb_axisParallelLinesTest hq, quantumWinProb_selfConsistencyTest hq]
  norm_num

end Papers.arxiv_2609_12346
