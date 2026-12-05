module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.WeaklyInteractingConvergence
public import Papers.arxiv_2610_25249.ResponseTheoryBasic

/-!
# Uniform Exponential Local Indistinguishability and Rapid Ground-State Convergence

This module completes the unconditional proof (under standard Lean axioms) of:

- **Uniform exponential local indistinguishability (`weaklyInteracting_hasUniformExponentialLI`,
  `\cite[Theorem~2.3]{AHLW25}`)**:
  applies Kotecký–Preiss and spatial-decay ratio bounds from
  `PaperLib.Probability.StatisticalMechanics.PolymerExpansion` at slice step
  `τ = β / ⌊β / τ₀⌋ ∈ [τ₀, 2 τ₀)`.
- **Theorem 4.1 (`\label{thm:Yarconv}`, `rapid_ground_state_convergence`)**:
  combines `weaklyInteracting_hasUniformExponentialLI` with `(CLEDOS)` (`β > τ₀`) and the trace
  bound (`0 < β ≤ τ₀`) to prove uniform exponential convergence of Gibbs states to the unique
  gapped ground state for all `β > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-- Local decidable equality instance for space-time cells. -/
local instance instDecidableEqSpaceTimeCellRGSC {D : ℕ} (Λ : Finset (Fin D → ℤ)) (M : ℕ) :
    DecidableEq (SpaceTimeCell Λ M) :=
  inferInstanceAs (DecidableEq ((Fin M × Λ) ⊕ (Fin M × Λ)))

/-! ### 1. Kotecký–Preiss Verification and Uniform Exponential Local Indistinguishability -/

section UniformExponentialLI

private lemma exists_mem_setDist_eq {α : Type*}
    (G : SimpleGraph α) {X Y : Finset α} (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ Y, setDist G X Y = graphDist G x y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨y₀, hy₀⟩ := hY
  let S : Finset ℝ := (X ×ˢ Y).image fun p => graphDist G p.1 p.2
  have hS_ne : S.Nonempty := ⟨graphDist G x₀ y₀,
    Finset.mem_image.mpr ⟨(x₀, y₀), Finset.mem_product.mpr ⟨hx₀, hy₀⟩, rfl⟩⟩
  obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
  refine ⟨p.1, hx, p.2, hy, le_antisymm (QuantumSpin.setDist_le_dist G hx hy) ?_⟩
  rw [hp_eq]
  change S.min' hS_ne ≤ QuantumSpin.setDist G X Y
  rw [QuantumSpin.setDist_def]
  exact le_csInf ⟨graphDist G x₀ y₀, x₀, hx₀, y₀, hy₀, rfl⟩ (by
    rintro d ⟨u, hu, v, hv, rfl⟩
    exact Finset.min'_le S _
      (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩))

private lemma setDist_le_of_supp_mem {D R M : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) {Y : Finset Λ}
    {η : Finset (SpaceTimeCell Λ M)}
    (hη_conn : ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected)
    {A : Finset Λ} {z z' : Λ} (hzη : z ∈ polymerSupp Λ R η) (hz'A : z' ∈ A)
    (hcompl : (Finset.univ \ Y).Nonempty) {c : ℝ}
    (hzz' : graphDist (latticeInducedGraph Λ) z' z ≤ c) :
    setDist (latticeInducedGraph Λ) A (Finset.univ \ Y) ≤
      c + 2 * (R : ℝ) * (η.card : ℝ) +
        setDist (latticeInducedGraph Λ) (polymerSupp Λ R η) (Finset.univ \ Y) := by
  obtain ⟨y, hyη, v, hvY, hyv⟩ := exists_mem_setDist_eq (latticeInducedGraph Λ) ⟨z, hzη⟩ hcompl
  have hdiam := (QuantumSpin.dist_le_subsetDiam (latticeInducedGraph Λ) hzη hyη).trans
    (finsetDiam_polymerSupp_le hΛ R hη_conn)
  have htri := (graphDist_triangle (latticeInducedGraph Λ) hΛ z' z v).trans
    (add_le_add hzz' (graphDist_triangle (latticeInducedGraph Λ) hΛ z y v))
  rw [hyv]
  exact (QuantumSpin.setDist_le_dist (latticeInducedGraph Λ) hz'A hvY).trans (by linarith)

private lemma setDist_triangle_supp_incompat {D R M : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) {Y : Finset Λ}
    {γ η : Finset (SpaceTimeCell Λ M)}
    (hη_conn : ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected)
    (hinc : polymerIncompat Λ R M γ η) (hcompl : (Finset.univ \ Y).Nonempty) :
    setDist (latticeInducedGraph Λ) (polymerSupp Λ R γ) (Finset.univ \ Y) ≤
      2 * (R : ℝ) * (η.card : ℝ) +
        setDist (latticeInducedGraph Λ) (polymerSupp Λ R η) (Finset.univ \ Y) := by
  classical
  rcases (polymerIncompat_def Λ R M γ η).mp hinc with ⟨c₁, hc₁, c₂, hc₂, hinc_c⟩
  rcases (cellIncompat_def Λ R M c₁ c₂).mp hinc_c with ⟨hdisj, _⟩
  obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp hdisj
  have h0 := setDist_le_of_supp_mem hΛ hη_conn
    ((polymerSupp_def Λ R η).symm ▸ Finset.mem_biUnion.mpr ⟨c₂, hc₂, hz₂⟩)
    ((polymerSupp_def Λ R γ).symm ▸ Finset.mem_biUnion.mpr ⟨c₁, hc₁, hz₁⟩)
    hcompl (by rw [graphDist_self (latticeInducedGraph Λ) z])
  simpa only [zero_add] using h0

private lemma setDist_compl_eq_zero_of_not_subset {D R M : ℕ} {Λ : Finset (Fin D → ℤ)}
    {Y : Finset Λ} {η : Finset (SpaceTimeCell Λ M)} (hnot : ¬ polymerSupp Λ R η ⊆ Y) :
    setDist (latticeInducedGraph Λ) (polymerSupp Λ R η) (Finset.univ \ Y) = 0 := by
  obtain ⟨z, hz_η, hz_notY⟩ := Finset.not_subset.mp hnot
  have h0 := QuantumSpin.setDist_le_dist (latticeInducedGraph Λ) hz_η
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notY⟩)
  rw [SimpleGraph.dist_self, Nat.cast_zero] at h0
  exact le_antisymm h0 (QuantumSpin.setDist_nonneg (latticeInducedGraph Λ) _ _)

private lemma touchesBoundary_sub_supp_inter {D R M : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hM : 0 < M) {X : Finset Λ} {η : Finset (SpaceTimeCell Λ M)}
    (htb : touchesBoundary Λ R hM X η) : ¬ Disjoint (polymerSupp Λ R η) X := by
  rcases (touchesBoundary_def Λ R hM X η).mp htb with ⟨c, hc, _, hnd⟩
  obtain ⟨z, hzc, hzX⟩ := Finset.not_disjoint_iff.mp hnd
  exact Finset.not_disjoint_iff.mpr ⟨z, (polymerSupp_def Λ R η).symm ▸
    Finset.mem_biUnion.mpr ⟨c, hc, hzc⟩, hzX⟩

private lemma setDist_le_of_touchesBoundary {D R M : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) (hM : 0 < M)
    {X Y : Finset Λ} (hcompl : (Finset.univ \ Y).Nonempty) {η : Finset (SpaceTimeCell Λ M)}
    (hη_conn : ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected)
    (htb : touchesBoundary Λ R hM X η) :
    setDist (latticeInducedGraph Λ) X (Finset.univ \ Y) ≤
      2 * (R : ℝ) * (η.card : ℝ) +
        setDist (latticeInducedGraph Λ) (polymerSupp Λ R η) (Finset.univ \ Y) := by
  obtain ⟨z, hzη, hzX⟩ := Finset.not_disjoint_iff.mp (touchesBoundary_sub_supp_inter hM htb)
  have h0 := setDist_le_of_supp_mem hΛ hη_conn hzη hzX hcompl
    (by rw [graphDist_self (latticeInducedGraph Λ) z])
  simpa only [zero_add] using h0

private lemma setDist_le_of_incompat_touchesBoundary {D R M : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) (hM : 0 < M)
    {X Y : Finset Λ} (hcompl : (Finset.univ \ Y).Nonempty)
    {Γ_X : Finset (Finset (SpaceTimeCell Λ M))} (hΓ_X_bd : ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ)
    (hΓ_X_conn : ∀ γ ∈ Γ_X,
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (γ : Set _)).Connected)
    {η : Finset (SpaceTimeCell Λ M)}
    (hη_conn : ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected)
    (hinc : ∃ γ ∈ Γ_X, polymerIncompat Λ R M γ η) :
    setDist (latticeInducedGraph Λ) X (Finset.univ \ Y) ≤
      2 * (R : ℝ) * ((∑ γ ∈ Γ_X, (γ.card : ℝ)) + (η.card : ℝ)) +
        setDist (latticeInducedGraph Λ) (polymerSupp Λ R η) (Finset.univ \ Y) := by
  obtain ⟨γ, hγ, hγ_inc⟩ := hinc
  rcases (polymerIncompat_def Λ R M γ η).mp hγ_inc with ⟨c₁, hc₁, c₂, hc₂, hinc_c⟩
  rcases (cellIncompat_def Λ R M c₁ c₂).mp hinc_c with ⟨hdisj, _⟩
  obtain ⟨w, hwc₁, hwc₂⟩ := Finset.not_disjoint_iff.mp hdisj
  obtain ⟨z, hzγ, hzX⟩ := Finset.not_disjoint_iff.mp
    (touchesBoundary_sub_supp_inter hM (hΓ_X_bd γ hγ))
  have hd_γ := (QuantumSpin.dist_le_subsetDiam (latticeInducedGraph Λ) hzγ
    ((polymerSupp_def Λ R γ).symm ▸ Finset.mem_biUnion.mpr ⟨c₁, hc₁, hwc₁⟩)).trans
    (finsetDiam_polymerSupp_le hΛ R (hΓ_X_conn γ hγ))
  have hsum_le : (γ.card : ℝ) ≤ ∑ γ' ∈ Γ_X, (γ'.card : ℝ) :=
    Finset.single_le_sum (fun γ' _ => Nat.cast_nonneg _) hγ
  have hstep := setDist_le_of_supp_mem hΛ hη_conn
    ((polymerSupp_def Λ R η).symm ▸ Finset.mem_biUnion.mpr ⟨c₂, hc₂, hwc₂⟩) hzX hcompl hd_γ
  nlinarith [show 0 ≤ (R : ℝ) by positivity]

private lemma nat_le_exp (n : ℕ) : (n : ℝ) ≤ Real.exp (n : ℝ) := by
  have h := Real.add_one_le_exp (n : ℝ); linarith

private lemma inv_fourR_mul_twoR {R : ℕ} (hR : 1 ≤ R) (x : ℝ) :
    (1 / (4 * (R : ℝ))) * (2 * (R : ℝ) * x) = (1 / 2 : ℝ) * x := by
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hR0]; ring

private lemma ratio_sdiff_le {P : Type*} [DecidableEq P] (incompat : P → P → Prop)
    [DecidableRel incompat] (w : P → ℂ) (a : P → ℝ) {U : Finset P}
    (hZ : ∀ V ⊆ U, ProbabilityTheory.polymerPartitionZ incompat w V ≠ 0)
    (hratio : ∀ V ⊆ U, ∀ η ∈ V, ‖ProbabilityTheory.polymerPartitionZ incompat w (V.erase η) /
      ProbabilityTheory.polymerPartitionZ incompat w V‖ ≤ Real.exp (a η)) :
    ∀ K ⊆ U, ‖ProbabilityTheory.polymerPartitionZ incompat w (U \ K) /
      ProbabilityTheory.polymerPartitionZ incompat w U‖ ≤ Real.exp (∑ η ∈ K, a η) := by
  intro K; induction K using Finset.induction_on with
  | empty => intro _; simp [hZ U Subset.rfl]
  | insert η K' hη ih =>
    intro hsub
    rw [show U \ insert η K' = (U \ K').erase η by ext x; simp; tauto,
      ← div_mul_div_cancel₀ (a := ProbabilityTheory.polymerPartitionZ incompat w ((U \ K').erase η))
        (hZ (U \ K') Finset.sdiff_subset), norm_mul, Finset.sum_insert hη, Real.exp_add]
    exact mul_le_mul (hratio (U \ K') Finset.sdiff_subset η
      (Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_self _ _), hη⟩))
      (ih (Subset.trans (Finset.subset_insert _ _) hsub)) (norm_nonneg _) (Real.exp_pos _).le

private lemma ratio_sdiff_diff_one_le {P : Type*} [DecidableEq P] (incompat : P → P → Prop)
    [DecidableRel incompat] (w : P → ℂ) (a : P → ℝ) {U : Finset P} (ha0 : ∀ η ∈ U, 0 ≤ a η)
    (hZ : ∀ V ⊆ U, ProbabilityTheory.polymerPartitionZ incompat w V ≠ 0)
    (hratio : ∀ V ⊆ U, ∀ η ∈ V, ‖ProbabilityTheory.polymerPartitionZ incompat w (V.erase η) /
      ProbabilityTheory.polymerPartitionZ incompat w V‖ ≤ Real.exp (a η))
    (hdiff1 : ∀ V ⊆ U, ∀ η ∈ V, ‖1 - ProbabilityTheory.polymerPartitionZ incompat w (V.erase η) /
      ProbabilityTheory.polymerPartitionZ incompat w V‖ ≤ 2 * a η) :
    ∀ K ⊆ U, ‖ProbabilityTheory.polymerPartitionZ incompat w (U \ K) /
      ProbabilityTheory.polymerPartitionZ incompat w U - 1‖ ≤
      2 * Real.exp (∑ η ∈ K, a η) * ∑ η ∈ K, a η := by
  intro K; induction K using Finset.induction_on with
  | empty => intro _; simp [hZ U Subset.rfl]
  | insert η K' hη ih =>
    intro hsub; have hK' : K' ⊆ U := Subset.trans (Finset.subset_insert _ _) hsub
    have hηU : η ∈ U := hsub (Finset.mem_insert_self _ _)
    let Z := ProbabilityTheory.polymerPartitionZ incompat w
    let r := Z ((U \ K').erase η) / Z (U \ K'); let p := Z (U \ K') / Z U
    have hLHS : Z (U \ insert η K') / Z U = r * p := by
      rw [show U \ insert η K' = (U \ K').erase η by ext x; simp; tauto]
      exact (div_mul_div_cancel₀ (hZ (U \ K') Finset.sdiff_subset)).symm
    have hp_b := ratio_sdiff_le incompat w a hZ hratio K' hK'
    have hr_1 : ‖r - 1‖ ≤ 2 * a η := by
      rw [norm_sub_rev]
      exact hdiff1 (U \ K') Finset.sdiff_subset η (Finset.mem_sdiff.mpr ⟨hηU, hη⟩)
    change ‖Z (U \ insert η K') / Z U - 1‖ ≤ _
    rw [hLHS, show r * p - 1 = (r - 1) * p + (p - 1) by ring]
    have haη_nn : 0 ≤ a η := ha0 η hηU
    have hK_nn : 0 ≤ ∑ x ∈ K', a x := Finset.sum_nonneg fun x hx => ha0 x (hK' hx)
    have hexp := Real.exp_le_exp.mpr (by linarith : ∑ x ∈ K', a x ≤ a η + ∑ x ∈ K', a x)
    have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 * a η)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp zero_le_two) hK_nn
    exact ((norm_add_le ((r - 1) * p) (p - 1)).trans_eq
      (congrArg (· + ‖p - 1‖) (norm_mul (r - 1) p))).trans
      ((add_le_add (mul_le_mul hr_1 hp_b (norm_nonneg _) (by positivity)) (ih hK')).trans
        (by rw [Finset.sum_insert hη]; linarith))

private lemma nat_add_mul_le_exp_mul_add_one {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ Real.exp x) (h1x : 1 ≤ Real.exp x) (hy : 0 ≤ y) :
    a * x + b * y ≤ (a + b) * Real.exp x * (y + 1) := by
  have h1 : a * x ≤ a * Real.exp x * (y + 1) := (mul_le_mul_of_nonneg_left hx ha).trans
    (le_mul_of_one_le_right (mul_nonneg ha (Real.exp_pos _).le) (by linarith : 1 ≤ y + 1))
  have h2 : b * y ≤ b * Real.exp x * (y + 1) :=
    (mul_le_mul_of_nonneg_left ((show y ≤ y + 1 by linarith).trans
      (le_mul_of_one_le_left (by linarith : 0 ≤ y + 1) h1x)) hb).trans_eq (by ring)
  linarith only [h1, h2]

private lemma polymers_subset_univ' {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) (Y : Finset Λ) :
    Polymers Λ R M Y ⊆ Polymers Λ R M Finset.univ := fun γ hγ => by
  have hm := (mem_Polymers_iff Λ R M Y γ).mp hγ
  refine (mem_Polymers_iff Λ R M Finset.univ γ).mpr ⟨fun c hc => ?_, hm.2⟩
  have hcv := hm.1 hc; rw [validCells_def] at hcv ⊢
  rcases Finset.mem_union.mp hcv with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
      ⟨Finset.mem_univ _, (mem_bulkSites_iff Λ R Finset.univ p.2).mpr ⟨Finset.mem_univ _,
        ((mem_bulkSites_iff Λ R Y p.2).mp (Finset.mem_product.mp hp).2).2.1,
        Finset.subset_univ _⟩⟩, rfl⟩)
  · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)

private lemma sum_compat_polymerKernel_bound {D q R M : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 0 < Cint)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ)
    (hM : 0 < M)
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {τ : ℝ} (hτ : 0 ≤ τ)
    {Y : Finset Λ} (X : Finset Λ) (A : LocalAlg (Fin q) X)
    (f : Finset (Finset (SpaceTimeCell Λ M)) → ℝ) (hf_nn : ∀ Γ_X, 0 ≤ f Γ_X)
    {C_w : ℝ} (_hC_w : 0 ≤ C_w)
    (hw_le : (q : ℝ) ^ cellVolBound D R * max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ)) ≤ C_w)
    (hf_le : ∀ Γ_X ∈ (compatPolymerSets Λ R M Y).filter
        (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ),
      f Γ_X * ∏ γ ∈ Γ_X, C_w ^ γ.card ≤
        ((∑ γ ∈ Γ_X, (γ.card : ℝ)) + 1) *
          ∏ γ ∈ Γ_X, Real.exp (-(Real.log (cellDegBound D R + 1 : ℝ) + 2) * (γ.card : ℝ))) :
    (∑ Γ_X ∈ (compatPolymerSets Λ R M Y).filter
        (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ),
      ‖polymerKernel sys τ A Γ_X‖ * f Γ_X) ≤
      ‖A‖ * (q : ℝ) ^ X.card * (2 * (1 + cellVolBound D R : ℝ) * (X.card : ℝ) + 1) *
        Real.exp (2 * (1 + cellVolBound D R : ℝ) * Real.exp (-1) * (X.card : ℝ)) := by
  let S := Polymers Λ R M Finset.univ
  let μ₀ := Real.log (cellDegBound D R + 1 : ℝ) + 1
  let B_pol := S.filter (touchesBoundary Λ R hM X)
  have hS_valid : ∀ η ∈ S, η ⊆ validCells Λ R M Finset.univ ∧
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected := fun η hη =>
    let hm := (mem_Polymers_iff Λ R M Finset.univ η).mp hη; ⟨hm.1, hm.2.2.1⟩
  have hsum_bd1 := sum_boundary_polymers_le hD hR hΛ hM zero_le_one hS_valid X
  have hsum_bd0 : (∑ γ ∈ B_pol, Real.exp (-(μ₀ + 0) * (γ.card : ℝ))) ≤
      2 * (1 + cellVolBound D R : ℝ) * (X.card : ℝ) := by
    simpa only [neg_zero, Real.exp_zero, mul_one] using
      sum_boundary_polymers_le hD hR hΛ hM le_rfl hS_valid X
  have hterm : ∀ Γ_X ∈ (compatPolymerSets Λ R M Y).filter
      (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ),
      ‖polymerKernel sys τ A Γ_X‖ * f Γ_X ≤ ‖A‖ * (q : ℝ) ^ X.card *
        (((∑ γ ∈ Γ_X, (γ.card : ℝ)) + 1) * ∏ γ ∈ Γ_X, Real.exp (-(μ₀ + 1) * (γ.card : ℝ))) := by
    intro Γ_X hΓ_X
    rcases (mem_compatPolymerSets_iff Λ R M Y Γ_X).mp (Finset.mem_filter.mp hΓ_X).1 with
      ⟨hΓ_sub, hΓ_inc⟩
    have hkern := (norm_polymerKernel_le hD hq hR hCint.le ha hΛ sys hτ A
      (hΓ_sub.trans (polymers_subset_univ' Λ R M Y)) hΓ_inc).trans
      (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity)
        fun _ _ => pow_le_pow_left₀ (by positivity) hw_le _) (by positivity))
    have h1 : ‖polymerKernel sys τ A Γ_X‖ * f Γ_X ≤
        ‖A‖ * (q : ℝ) ^ X.card * (f Γ_X * ∏ γ ∈ Γ_X, C_w ^ γ.card) :=
      (mul_le_mul_of_nonneg_right hkern (hf_nn Γ_X)).trans_eq (by ring)
    exact (h1.trans (mul_le_mul_of_nonneg_left (hf_le Γ_X hΓ_X) (by positivity))).trans_eq
      (congrArg (fun p => ‖A‖ * (q : ℝ) ^ X.card * (((∑ γ ∈ Γ_X, (γ.card : ℝ)) + 1) * p))
        (Finset.prod_congr rfl fun γ _ => by dsimp only [μ₀]; congr 1; ring))
  have hsub_pow : (compatPolymerSets Λ R M Y).filter
      (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ) ⊆ B_pol.powerset := fun Γ_X hΓ_X => by
    rcases Finset.mem_filter.mp hΓ_X with ⟨hΓ_comp, hΓ_bd⟩
    exact Finset.mem_powerset.mpr fun γ hγ => Finset.mem_filter.mpr
      ⟨polymers_subset_univ' Λ R M Y
        (((mem_compatPolymerSets_iff Λ R M Y Γ_X).mp hΓ_comp).1 hγ), hΓ_bd γ hγ⟩
  let g : Finset (SpaceTimeCell Λ M) → ℝ := fun γ => Real.exp (-(μ₀ + 1) * (γ.card : ℝ))
  have hg_nn : ∀ γ, 0 ≤ g γ := fun _ => (Real.exp_pos _).le
  have hprod_le : (∏ γ ∈ B_pol, (1 + g γ)) ≤ Real.exp (∑ γ ∈ B_pol, g γ) :=
    (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun γ _ =>
      by linarith [Real.add_one_le_exp (g γ)]).trans_eq (Real.exp_sum _ _).symm
  have hswap : (∑ Γ_X ∈ B_pol.powerset, (∑ γ ∈ Γ_X, (γ.card : ℝ)) * ∏ γ ∈ Γ_X, g γ) =
      ∑ γ ∈ B_pol, (γ.card : ℝ) * g γ * ∑ Δ ∈ (B_pol.erase γ).powerset, ∏ η ∈ Δ, g η := by
    simp_rw [Finset.sum_mul]
    have h1 : (∑ Γ_X ∈ B_pol.powerset, ∑ γ ∈ Γ_X, (γ.card : ℝ) * ∏ η ∈ Γ_X, g η) =
        ∑ γ ∈ B_pol, ∑ Γ_X ∈ B_pol.powerset.filter (fun Γ_X => γ ∈ Γ_X),
          (γ.card : ℝ) * ∏ η ∈ Γ_X, g η := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Γ_X hΓ_X => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hΓ_X)]
    rw [h1]; refine Finset.sum_congr rfl fun γ hγ => ?_; rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun Δ _ => insert γ Δ) ?_ ?_ ?_ ?_).symm
    · exact fun Δ hΔ => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset hγ ((Finset.mem_powerset.mp hΔ).trans
          (Finset.erase_subset _ _))), Finset.mem_insert_self _ _⟩
    · intro Δ₁ h₁ Δ₂ h₂ heq
      simpa [Finset.erase_insert (fun h => (Finset.mem_erase.mp
        (Finset.mem_powerset.mp h₁ h)).1 rfl), Finset.erase_insert (fun h =>
        (Finset.mem_erase.mp (Finset.mem_powerset.mp h₂ h)).1 rfl)] using
        congrArg (·.erase γ) heq
    · exact fun Γ hΓ => ⟨Γ.erase γ, Finset.mem_powerset.mpr (Finset.erase_subset_erase γ
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1)),
        Finset.insert_erase (Finset.mem_filter.mp hΓ).2⟩
    · intro Δ hΔ
      rw [Finset.prod_insert (fun h => (Finset.mem_erase.mp
        (Finset.mem_powerset.mp hΔ h)).1 rfl)]; ring
  have h_card_sum : (∑ Γ_X ∈ B_pol.powerset, (∑ γ ∈ Γ_X, (γ.card : ℝ)) * ∏ γ ∈ Γ_X, g γ) ≤
      (∑ γ ∈ B_pol, (γ.card : ℝ) * g γ) * Real.exp (∑ γ ∈ B_pol, g γ) := by
    rw [hswap, Finset.sum_mul]
    refine Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left ?_ (by positivity [hg_nn γ])
    rw [(Finset.prod_one_add (B_pol.erase γ)).symm]
    exact (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
      (fun η _ => by linarith [hg_nn η]) fun η _ _ => by linarith [hg_nn η]).trans hprod_le
  have h_card_bd : (∑ γ ∈ B_pol, (γ.card : ℝ) * g γ) ≤
      2 * (1 + cellVolBound D R : ℝ) * (X.card : ℝ) :=
    (Finset.sum_le_sum fun γ _ => (mul_le_mul_of_nonneg_right (nat_le_exp γ.card)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)).trans hsum_bd0
  have hsum_split : (∑ Γ_X ∈ B_pol.powerset, ((∑ γ ∈ Γ_X, (γ.card : ℝ)) + 1) * ∏ γ ∈ Γ_X, g γ) ≤
      (2 * (1 + cellVolBound D R : ℝ) * (X.card : ℝ) + 1) *
        Real.exp (2 * (1 + cellVolBound D R : ℝ) * Real.exp (-1) * (X.card : ℝ)) := by
    have h1 : (∑ Γ_X ∈ B_pol.powerset, ((∑ γ ∈ Γ_X, (γ.card : ℝ)) + 1) * ∏ γ ∈ Γ_X, g γ) =
        (∑ Γ_X ∈ B_pol.powerset, (∑ γ ∈ Γ_X, (γ.card : ℝ)) * ∏ γ ∈ Γ_X, g γ) +
          (∑ Γ_X ∈ B_pol.powerset, ∏ γ ∈ Γ_X, g γ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Γ_X _ => by ring
    have h2 : (∑ Γ_X ∈ B_pol.powerset, ∏ γ ∈ Γ_X, g γ) ≤ Real.exp (∑ γ ∈ B_pol, g γ) := by
      rw [← Finset.prod_one_add]; exact hprod_le
    exact (by linarith [h_card_sum, h2] : _ ≤ ((∑ γ ∈ B_pol, (γ.card : ℝ) * g γ) + 1) *
      Real.exp (∑ γ ∈ B_pol, g γ)).trans (mul_le_mul (by linarith [h_card_bd])
      (Real.exp_le_exp.mpr hsum_bd1) (Real.exp_pos _).le (by positivity))
  exact (((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_pow fun Γ _ _ =>
      mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) zero_le_one)
        (Finset.prod_nonneg fun _ _ => hg_nn _)) (by positivity))).trans
    ((mul_le_mul_of_nonneg_left hsum_split (by positivity)).trans_eq (by ring))

private lemma kotecky_preiss_decay_check {D R M : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ)
    (hM : 0 < M) {N₀ μ₀ E_const C_w : ℝ} (hN₀ : 1 ≤ N₀)
    (hμ₀ : μ₀ = Real.log N₀ + 1) (hN₀_eq : N₀ = (cellDegBound D R : ℝ) + 1)
    (hE : E_const = 2 * μ₀ + 6 + N₀) (hCw : C_w = Real.exp (-E_const))
    {w : Finset (SpaceTimeCell Λ M) → ℂ}
    (hw_le_S : ∀ γ ∈ Polymers Λ R M Finset.univ, ‖w γ‖ ≤ C_w ^ γ.card) :
    let S := Polymers Λ R M Finset.univ
    let a_kp : Finset (SpaceTimeCell Λ M) → ℝ := fun γ =>
      (1 / 2 : ℝ) * Real.exp (-(μ₀ + 2) * (γ.card : ℝ))
    let cost : Finset (SpaceTimeCell Λ M) → ℝ := fun γ => (γ.card : ℝ)
    (∀ γ ∈ S, 0 ≤ a_kp γ) ∧
    (∀ γ ∈ S, a_kp γ ≤ 1 / 2) ∧
    (∀ γ ∈ S, ‖w γ‖ * Real.exp (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
      a_kp η) ≤ a_kp γ / 2) ∧
    (∀ γ ∈ S,
      Real.exp (2 * a_kp γ + cost γ) * ‖w γ‖ *
        Real.exp (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), a_kp η) *
        (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
          a_kp η * Real.exp (cost η)) ≤
        (1 / 2 : ℝ) * Real.exp (-(μ₀ + 2) * (γ.card : ℝ))) := by
  intro S a_kp cost
  have hS_valid : ∀ η ∈ S, η ⊆ validCells Λ R M Finset.univ ∧
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected := fun η hη =>
    let hm := (mem_Polymers_iff Λ R M Finset.univ η).mp hη; ⟨hm.1, hm.2.2.1⟩
  have hγ_ge1 : ∀ γ ∈ S, (1 : ℝ) ≤ (γ.card : ℝ) := fun γ hγ =>
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ((mem_Polymers_iff Λ R M Finset.univ γ).mp hγ).2.1)
  have ha0 : ∀ γ ∈ S, 0 ≤ a_kp γ := fun _ _ => by dsimp [a_kp]; positivity
  have hμ₀_ge1 : 1 ≤ μ₀ := by rw [hμ₀]; linarith [Real.log_nonneg hN₀]
  have ha1 : ∀ γ ∈ S, a_kp γ ≤ 1 / 2 := fun γ _ => by
    dsimp [a_kp]
    exact (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))).trans_eq (by ring)
  have he1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 zero_le_two (Real.exp_pos _).le
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hN_sum1 : ∀ γ ∈ S,
      (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
        a_kp η * Real.exp (cost η)) ≤
        (1 / 2 : ℝ) * N₀ * Real.exp (-1) * (γ.card : ℝ) := fun γ hγ => by
    have hrew : (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
          a_kp η * Real.exp (cost η)) =
        (1 / 2 : ℝ) * ∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
          Real.exp (-(μ₀ + 1) * (η.card : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => ?_
      dsimp only [a_kp, cost]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hsum : (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
          Real.exp (-(μ₀ + 1) * (η.card : ℝ))) ≤ N₀ * Real.exp (-1) * (γ.card : ℝ) := by
      have hsi := sum_incompat_polymers_le hD hR hΛ hM zero_le_one hS_valid hγ
      dsimp only at hsi; rw [Finset.filter_congr_decidable] at hsi
      simpa only [← hμ₀, ← hN₀_eq] using hsi
    rw [hrew]; exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring)
  have hN_sum0 : ∀ γ ∈ S,
      (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), a_kp η) ≤
        N₀ * (γ.card : ℝ) := fun γ hγ => by
    have h1 : (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), a_kp η) ≤
        ∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
          a_kp η * Real.exp (cost η) :=
      Finset.sum_le_sum fun η hη => le_mul_of_one_le_right
        (ha0 η (Finset.mem_filter.mp hη).1) (Real.one_le_exp (Nat.cast_nonneg _))
    have hnn : 0 ≤ N₀ * (γ.card : ℝ) := by positivity
    nlinarith only [h1, hN_sum1 γ hγ, he1, hnn]
  have hCw_pow : ∀ γ : Finset (SpaceTimeCell Λ M),
      C_w ^ γ.card = Real.exp (-E_const * (γ.card : ℝ)) := fun γ => by
    rw [hCw, ← Real.exp_nat_mul]; congr 1; ring
  have hkp : ∀ γ ∈ S,
      ‖w γ‖ * Real.exp (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
        a_kp η) ≤ a_kp γ / 2 := fun γ hγ => by
    have hcard_ge1 := hγ_ge1 γ hγ
    have hprod := mul_le_mul ((hw_le_S γ hγ).trans_eq (hCw_pow γ))
      (Real.exp_le_exp.mpr (hN_sum0 γ hγ)) (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add] at hprod
    have h_exp : Real.exp 2 * Real.exp (-E_const * (γ.card : ℝ) + N₀ * (γ.card : ℝ)) ≤
        Real.exp (-(μ₀ + 2) * (γ.card : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by rw [hE]; nlinarith [hμ₀_ge1, hcard_ge1])
    dsimp only [a_kp]; nlinarith [h4, Real.exp_pos (-E_const * (γ.card : ℝ) + N₀ * (γ.card : ℝ))]
  refine ⟨ha0, ha1, hkp, fun γ hγ => ?_⟩
  have hcard_ge1 := hγ_ge1 γ hγ
  have h2a_le : 2 * a_kp γ + cost γ ≤ 1 + (γ.card : ℝ) := by
    have := ha1 γ hγ; dsimp [cost]; linarith
  have hexp_N := Real.exp_le_exp.mpr (hN_sum0 γ hγ)
  have hsum_bd : (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
        a_kp η * Real.exp (cost η)) ≤ (1 / 2 : ℝ) * N₀ * (γ.card : ℝ) := by
    have := hN_sum1 γ hγ; have hnn : 0 ≤ (1 / 2 : ℝ) * N₀ * (γ.card : ℝ) := by positivity
    nlinarith only [this, he1, hnn]
  have hexp3 : Real.exp 2 * Real.exp (2 * a_kp γ + cost γ) * ‖w γ‖ *
      Real.exp (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), a_kp η) ≤
      Real.exp (-(2 * μ₀ + 2) * (γ.card : ℝ)) := by
    have hstep1 : Real.exp 2 * Real.exp (2 * a_kp γ + cost γ) * ‖w γ‖ *
        Real.exp (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), a_kp η) ≤
        Real.exp 2 * Real.exp (1 + (γ.card : ℝ)) * Real.exp (-E_const * (γ.card : ℝ)) *
          Real.exp (N₀ * (γ.card : ℝ)) := by
      gcongr; exact (hw_le_S γ hγ).trans_eq (hCw_pow γ)
    refine hstep1.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by rw [hE]; nlinarith [hμ₀_ge1, hcard_ge1])
  have hN0_exp : N₀ ≤ Real.exp (Real.log N₀) := (Real.exp_log (by positivity)).ge
  have hsum_le2 : 4 * (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
      a_kp η * Real.exp (cost η)) ≤ Real.exp 2 * Real.exp (Real.log N₀ + (γ.card : ℝ)) := by
    have hprod_all := mul_le_mul (by linarith only [h4] : (4 : ℝ) * (1 / 2 : ℝ) ≤ Real.exp 2)
      (mul_le_mul hN0_exp (nat_le_exp γ.card) (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (by positivity) (Real.exp_pos _).le
    rw [Real.exp_add]; nlinarith only [hprod_all, hsum_bd]
  have hexp_comb : Real.exp (-(2 * μ₀ + 2) * (γ.card : ℝ)) *
      (Real.exp 2 * Real.exp (Real.log N₀ + (γ.card : ℝ))) ≤
      Real.exp 2 * Real.exp (-(μ₀ + 2) * (γ.card : ℝ)) := by
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hlog_nn : 0 ≤ Real.log N₀ * ((γ.card : ℝ) - 1) :=
      mul_nonneg (Real.log_nonneg hN₀) (by linarith only [hcard_ge1])
    rw [hμ₀]; linarith only [hlog_nn]
  have hfin := (mul_le_mul hexp3 hsum_le2 (by positivity) (Real.exp_pos _).le).trans hexp_comb
  have hcancel : 4 * (Real.exp (2 * a_kp γ + cost γ) * ‖w γ‖ *
      Real.exp (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), a_kp η) *
      ∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
        a_kp η * Real.exp (cost η)) ≤ Real.exp (-(μ₀ + 2) * (γ.card : ℝ)) :=
    le_of_mul_le_mul_left ((by ring : Real.exp 2 * (4 * (Real.exp (2 * a_kp γ + cost γ) * ‖w γ‖ *
      Real.exp (∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), a_kp η) *
      ∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η),
        a_kp η * Real.exp (cost η))) = _).le.trans hfin) (Real.exp_pos 2)
  change _ ≤ (1 / 2 : ℝ) * Real.exp (-(μ₀ + 2) * (γ.card : ℝ))
  linarith only [hcancel, Real.exp_pos (-(μ₀ + 2) * (γ.card : ℝ))]

private lemma akp_forbidden_sum_le {D R M : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ)
    (hM : 0 < M)
    {X : Finset Λ} {Γ_X : Finset (Finset (SpaceTimeCell Λ M))}
    (hΓ_sub : ∀ γ ∈ Γ_X, γ ∈ Polymers Λ R M Finset.univ)
    (hΓ_bd : ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ)
    {K : Finset (Finset (SpaceTimeCell Λ M))} (hKF : K ⊆ forbiddenPolymers Λ R M hM X Γ_X) :
    let N₀ : ℝ := (cellDegBound D R : ℝ) + 1
    let μ₀ : ℝ := Real.log N₀ + 1
    let C_bd : ℝ := 2 * (1 + cellVolBound D R : ℝ)
    (∑ η ∈ K, (1 / 2 : ℝ) * Real.exp (-(μ₀ + 1) * (η.card : ℝ))) ≤
      (1 / 2 : ℝ) * (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)) := by
  intro N₀ μ₀ C_bd
  let S := Polymers Λ R M Finset.univ
  have hS_valid : ∀ η ∈ S, η ⊆ validCells Λ R M Finset.univ ∧
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected := fun η hη =>
    let hm := (mem_Polymers_iff Λ R M Finset.univ η).mp hη; ⟨hm.1, hm.2.2.1⟩
  have hK_sub_pol : K ⊆ S.filter (touchesBoundary Λ R hM X) ∪
      Γ_X.biUnion fun γ => S.filter fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η := by
    intro η hη; have hηF := hKF hη; rw [forbiddenPolymers_def] at hηF
    rcases Finset.mem_filter.mp hηF with ⟨hηS, htb | ⟨γ, hγ, hinc⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hηS, htb⟩)
    · by_cases heq : η = γ
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hηS, heq ▸ hΓ_bd γ hγ⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨γ, hγ, Finset.mem_filter.mpr ⟨hηS, heq, hinc⟩⟩)
  let f : Finset (SpaceTimeCell Λ M) → ℝ := fun η => Real.exp (-(μ₀ + 1) * (η.card : ℝ))
  have hf_nn : ∀ η, 0 ≤ f η := fun η => (Real.exp_pos _).le
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hK_sub_pol fun η _ _ => hf_nn η
  have h2 := Finset.sum_union_inter (s₁ := S.filter (touchesBoundary Λ R hM X))
    (s₂ := Γ_X.biUnion fun γ => S.filter fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η) (f := f)
  have hnn : 0 ≤ ∑ η ∈ (S.filter (touchesBoundary Λ R hM X)) ∩
      (Γ_X.biUnion fun γ => S.filter fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), f η :=
    Finset.sum_nonneg fun η _ => hf_nn η
  have h3 : ∀ Δ : Finset (Finset (SpaceTimeCell Λ M)),
      (∑ η ∈ Δ.biUnion fun γ => S.filter fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η, f η) ≤
      ∑ γ ∈ Δ, ∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), f η := by
    intro Δ; induction Δ using Finset.induction_on with
    | empty => simp
    | insert γ₀ Γ₀ hγ₀ ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hγ₀]
      have hu := Finset.sum_union_inter
        (s₁ := S.filter fun η => η ≠ γ₀ ∧ polymerIncompat Λ R M γ₀ η)
        (s₂ := Γ₀.biUnion fun γ => S.filter fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η) (f := f)
      have hnn' : 0 ≤ ∑ η ∈ (S.filter fun η => η ≠ γ₀ ∧ polymerIncompat Λ R M γ₀ η) ∩
          (Γ₀.biUnion fun γ => S.filter fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), f η :=
        Finset.sum_nonneg fun η _ => hf_nn η
      linarith only [hu, hnn', ih]
  have he1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hsb' : (∑ η ∈ S.filter (touchesBoundary Λ R hM X), f η) ≤ C_bd * (X.card : ℝ) := by
    have hsb := sum_boundary_polymers_le hD hR hΛ hM zero_le_one hS_valid X
    nlinarith [show 0 ≤ C_bd * (X.card : ℝ) by positivity]
  have hsi' : (∑ γ ∈ Γ_X, ∑ η ∈ S.filter (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η), f η) ≤
      N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
    have hsi := sum_incompat_polymers_le hD hR hΛ hM zero_le_one hS_valid (hΓ_sub γ hγ)
    dsimp only at hsi; rw [Finset.filter_congr_decidable] at hsi
    nlinarith [show 0 ≤ N₀ * (γ.card : ℝ) by positivity]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [h1, h2, hnn, h3 Γ_X, hsb', hsi']) (by norm_num)

private lemma cw_prod_absorb {α : Type*} (Γ : Finset α) (card : α → ℕ)
    {c E_const C_w E_exp : ℝ} (hCw : C_w = Real.exp (-E_const)) (hle : c - E_const ≤ -E_exp) :
    Real.exp (c * ∑ γ ∈ Γ, (card γ : ℝ)) * ∏ γ ∈ Γ, C_w ^ card γ ≤
      ∏ γ ∈ Γ, Real.exp (-E_exp * (card γ : ℝ)) := by
  have hL : Real.exp (c * ∑ γ ∈ Γ, (card γ : ℝ)) * ∏ γ ∈ Γ, C_w ^ card γ =
      ∏ γ ∈ Γ, Real.exp ((c - E_const) * (card γ : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun γ _ => by
      rw [hCw, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hL]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun γ _ =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

private lemma compat_polymer_sum_bound_core {D q R M : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 0 < Cint)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ)
    (hM : 0 < M)
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {τ : ℝ} (hτ : 0 ≤ τ)
    {Y : Finset Λ} (X : Finset Λ) (A : LocalAlg (Fin q) X)
    {C_w scale : ℝ} (hscale_pos : 0 < scale)
    (hw_le : (q : ℝ) ^ cellVolBound D R * max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ)) ≤ C_w)
    (hCw_nn : 0 ≤ C_w) {g_val : Finset (Finset (SpaceTimeCell Λ M)) → ℂ}
    {K_sub : Finset (Finset (Finset (SpaceTimeCell Λ M)))}
    (hK_sub : K_sub ⊆ (compatPolymerSets Λ R M Y).filter
      (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ))
    (hg_bd : ∀ Γ_X ∈ K_sub, ‖g_val Γ_X‖ * ∏ γ ∈ Γ_X, C_w ^ γ.card ≤
      scale * (((∑ γ ∈ Γ_X, (γ.card : ℝ)) + 1) *
        ∏ γ ∈ Γ_X, Real.exp (-(Real.log (cellDegBound D R + 1 : ℝ) + 2) * (γ.card : ℝ)))) :
    ‖∑ Γ_X ∈ K_sub, polymerKernel sys τ A Γ_X * g_val Γ_X‖ ≤
      ‖A‖ * (q : ℝ) ^ X.card * (2 * (1 + cellVolBound D R : ℝ) * (X.card : ℝ) + 1) *
        Real.exp (2 * (1 + cellVolBound D R : ℝ) * Real.exp (-1) * (X.card : ℝ)) * scale := by
  classical
  let K_all := (compatPolymerSets Λ R M Y).filter (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ)
  let f : Finset (Finset (SpaceTimeCell Λ M)) → ℝ := fun Γ_X =>
    if Γ_X ∈ K_sub then ‖g_val Γ_X‖ / scale else 0
  have hf_nn : ∀ Γ_X, 0 ≤ f Γ_X := fun Γ_X => by
    dsimp only [f]; split_ifs; exacts [div_nonneg (norm_nonneg _) hscale_pos.le, le_rfl]
  have hf_le : ∀ Γ_X ∈ K_all, f Γ_X * ∏ γ ∈ Γ_X, C_w ^ γ.card ≤
      ((∑ γ ∈ Γ_X, (γ.card : ℝ)) + 1) *
        ∏ γ ∈ Γ_X, Real.exp (-(Real.log (cellDegBound D R + 1 : ℝ) + 2) * (γ.card : ℝ)) := by
    intro Γ_X _; dsimp only [f]; split_ifs with h
    · rw [div_mul_eq_mul_div, div_le_iff₀ hscale_pos]; exact (hg_bd Γ_X h).trans_eq (mul_comm _ _)
    · rw [zero_mul]; exact mul_nonneg
        (add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) zero_le_one)
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have h1 : ‖∑ Γ_X ∈ K_sub, polymerKernel sys τ A Γ_X * g_val Γ_X‖ ≤
      (∑ Γ_X ∈ K_sub, ‖polymerKernel sys τ A Γ_X‖ * f Γ_X) * scale := by
    refine (norm_sum_le _ _).trans_eq ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Γ_X hΓ_X => ?_; dsimp only [f]
    rw [show (if Γ_X ∈ K_sub then ‖g_val Γ_X‖ / scale else 0) = ‖g_val Γ_X‖ / scale from by
      split_ifs; rfl, norm_mul, mul_assoc, div_mul_cancel₀ _ hscale_pos.ne']
  exact (h1.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hK_sub
    fun Γ_X _ _ => mul_nonneg (norm_nonneg _) (hf_nn Γ_X)) hscale_pos.le)).trans
    (mul_le_mul_of_nonneg_right (sum_compat_polymerKernel_bound hD hq hR hCint ha hΛ hM sys hτ
      X A f hf_nn hCw_nn hw_le hf_le) hscale_pos.le)

private lemma d_le_zero_of_not_sub {D R M : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hR : 1 ≤ R) {Λ' : Finset Λ} {η : Finset (SpaceTimeCell Λ M)}
    (hηS : η ∈ Polymers Λ R M Finset.univ) (hnot : η ∉ Polymers Λ R M Λ') :
    (1 / (4 * (R : ℝ))) *
      (setDist (latticeInducedGraph Λ) (polymerSupp Λ R η) (Finset.univ \ Λ') -
        2 * (R : ℝ) * (η.card : ℝ)) ≤ 0 := by
  have hsub : ¬ polymerSupp Λ R η ⊆ Λ' := fun h => hnot ((mem_polymers_sub_iff Λ R M hηS).mpr h)
  rw [setDist_compl_eq_zero_of_not_subset hsub]
  nlinarith [one_div_pos.mpr (by positivity : (0 : ℝ) < 4 * (R : ℝ)),
    show 0 ≤ 2 * (R : ℝ) * (η.card : ℝ) by positivity]

private lemma forbidden_akp_exp_d_sum_le {D R M : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ)
    (hM : 0 < M)
    {Λ' X : Finset Λ} (hcompl : (Finset.univ \ Λ').Nonempty)
    {Γ_X : Finset (Finset (SpaceTimeCell Λ M))}
    (hΓ_univ : ∀ γ ∈ Γ_X, γ ∈ Polymers Λ R M Finset.univ)
    (hΓ_bd : ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ)
    {K : Finset (Finset (SpaceTimeCell Λ M))} (hKF : K ⊆ forbiddenPolymers Λ R M hM X Γ_X) :
    let N₀ : ℝ := (cellDegBound D R : ℝ) + 1; let ξ : ℝ := 4 * (R : ℝ)
    let C_bd : ℝ := 2 * (1 + cellVolBound D R : ℝ)
    let r_X : ℝ := setDist (latticeInducedGraph Λ) X (Finset.univ \ Λ')
    let a_kp : Finset (SpaceTimeCell Λ M) → ℝ := fun γ =>
      (1 / 2 : ℝ) * Real.exp (-(Real.log N₀ + 3) * (γ.card : ℝ))
    let d : Finset (SpaceTimeCell Λ M) → ℝ := fun η => (1 / ξ) *
      (setDist (latticeInducedGraph Λ) (polymerSupp Λ R η) (Finset.univ \ Λ') -
        2 * (R : ℝ) * (η.card : ℝ))
    (∑ η ∈ K, a_kp η * Real.exp (-d η)) ≤
      Real.exp (-r_X / ξ) * Real.exp ((1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ)) *
        ((1 / 2 : ℝ) * (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ))) := by
  intro N₀ ξ C_bd r_X a_kp d; have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  have hS_valid : ∀ η ∈ Polymers Λ R M Finset.univ, η ⊆ validCells Λ R M Finset.univ ∧
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected := fun η hη =>
    let hm := (mem_Polymers_iff Λ R M Finset.univ η).mp hη; ⟨hm.1, hm.2.2.1⟩
  have hd_bound : ∀ η ∈ forbiddenPolymers Λ R M hM X Γ_X, -d η ≤
      (η.card : ℝ) + (1 / 2 : ℝ) * (∑ γ ∈ Γ_X, (γ.card : ℝ)) - r_X / ξ := by
    intro η hη; rw [forbiddenPolymers_def] at hη
    have hd_eq : -d η = (1 / 2 : ℝ) * (η.card : ℝ) -
        (1 / ξ) * setDist (latticeInducedGraph Λ) (polymerSupp Λ R η) (Finset.univ \ Λ') := by
      dsimp only [d, ξ]; rw [mul_sub, inv_fourR_mul_twoR hR]; ring
    have hr_eq : r_X / ξ = (1 / ξ) * setDist (latticeInducedGraph Λ) X (Finset.univ \ Λ') := by
      dsimp only [r_X]; ring
    have hη_nn : 0 ≤ (η.card : ℝ) := Nat.cast_nonneg _
    rcases Finset.mem_filter.mp hη with ⟨hηS, htb | hinc⟩
    · have hstep := mul_le_mul_of_nonneg_left
        (setDist_le_of_touchesBoundary hΛ hM hcompl (hS_valid η hηS).2 htb)
        (one_div_pos.mpr hξ_pos).le
      rw [mul_add, show ξ = 4 * (R : ℝ) from rfl, inv_fourR_mul_twoR hR] at hstep
      rw [hd_eq, hr_eq]; linarith only [hstep, show 0 ≤ ∑ γ ∈ Γ_X, (γ.card : ℝ) from
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, hη_nn]
    · have hstep := mul_le_mul_of_nonneg_left (setDist_le_of_incompat_touchesBoundary hΛ hM hcompl
        hΓ_bd (fun γ hγ => (hS_valid γ (hΓ_univ γ hγ)).2) (hS_valid η hηS).2 hinc)
        (one_div_pos.mpr hξ_pos).le
      rw [mul_add, show ξ = 4 * (R : ℝ) from rfl, inv_fourR_mul_twoR hR, mul_add] at hstep
      rw [hd_eq, hr_eq]; linarith only [hstep, hη_nn]
  have hakp := akp_forbidden_sum_le hD hR hΛ hM hΓ_univ hΓ_bd hKF
  dsimp only at hakp
  refine (((Finset.sum_le_sum fun η hη => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left hakp (by positivity)))
  dsimp only [a_kp]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hd_bound η (hKF hη)))
    (by positivity)).trans_eq ?_
  rw [mul_assoc (1 / 2 : ℝ), ← Real.exp_add, show -(Real.log N₀ + 3) * (η.card : ℝ) +
    ((η.card : ℝ) + (1 / 2 : ℝ) * (∑ γ ∈ Γ_X, (γ.card : ℝ)) - r_X / ξ) =
    (-r_X / ξ) + ((1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ)) +
      (-((Real.log N₀ + 1) + 1) * (η.card : ℝ)) by ring, Real.exp_add, Real.exp_add]; ring

private lemma part1_compat_polymer_sum_bound {D q R M : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 0 < Cint)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ)
    (hM : 0 < M)
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {τ : ℝ} (hτ : 0 ≤ τ) {Λ' X : Finset Λ}
    (A : LocalAlg (Fin q) X) (hcompl : (Finset.univ \ Λ').Nonempty) {C_w : ℝ}
    (hw_le : (q : ℝ) ^ cellVolBound D R * max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ)) ≤ C_w)
    {E_const : ℝ} (hCw : C_w = Real.exp (-E_const))
    (hE_const : (cellDegBound D R : ℝ) + 1 + 1 / 2 +
      Real.log ((cellDegBound D R : ℝ) + 1) + 2 ≤ E_const) :
    let N₀ : ℝ := (cellDegBound D R : ℝ) + 1; let ξ : ℝ := 4 * (R : ℝ)
    let C_bd : ℝ := 2 * (1 + cellVolBound D R : ℝ); let S := Polymers Λ R M Finset.univ
    let B : Finset (Finset (SpaceTimeCell Λ M)) := S \ Polymers Λ R M Λ'
    let r_X : ℝ := setDist (latticeInducedGraph Λ) X (Finset.univ \ Λ')
    let scale : ℝ := 2 * (C_bd + N₀) *
      Real.exp (-r_X / ξ) * Real.exp ((C_bd + 1) * (X.card : ℝ))
    let w : Finset (SpaceTimeCell Λ M) → ℂ := polymerWeight sys τ
    let a_kp : Finset (SpaceTimeCell Λ M) → ℝ := fun γ =>
      (1 / 2 : ℝ) * Real.exp (-(Real.log N₀ + 3) * (γ.card : ℝ))
    let d : Finset (SpaceTimeCell Λ M) → ℝ := fun η => (1 / ξ) *
      (setDist (latticeInducedGraph Λ) (polymerSupp Λ R η) (Finset.univ \ Λ') -
        2 * (R : ℝ) * (η.card : ℝ))
    let Z := ProbabilityTheory.polymerPartitionZ (polymerIncompat Λ R M) w
    let K_Λ' := (compatPolymerSets Λ R M Λ').filter
      (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ)
    (ha0 : ∀ γ ∈ S, 0 ≤ a_kp γ) →
    (hbase : ∀ S' ⊆ S, Z S' ≠ 0 ∧ ∀ γ ∈ S',
      ‖Z (S'.erase γ) / Z S'‖ ≤ Real.exp (a_kp γ) ∧ ‖1 - Z (S'.erase γ) / Z S'‖ ≤ 2 * a_kp γ) →
    (hdiff_ratio : ∀ {K_sub : Finset (Finset (SpaceTimeCell Λ M))}, K_sub ⊆ S \ B →
      ‖Z (S \ K_sub) / Z S - Z ((S \ B) \ K_sub) / Z (S \ B)‖ ≤
        2 * Real.exp (∑ γ ∈ K_sub, a_kp γ) * ∑ γ ∈ K_sub, a_kp γ * Real.exp (-d γ)) →
    ‖∑ Γ_X ∈ K_Λ', polymerKernel sys τ A Γ_X *
      (Z (S \ forbiddenPolymers Λ R M hM X Γ_X) / Z S -
        Z (Polymers Λ R M Λ' \ forbiddenPolymers Λ R M hM X Γ_X) / Z (Polymers Λ R M Λ'))‖ ≤
      ‖A‖ * (q : ℝ) ^ X.card * (C_bd * (X.card : ℝ) + 1) *
        Real.exp (C_bd * Real.exp (-1) * (X.card : ℝ)) * scale := by
  intro N₀ ξ C_bd S B r_X scale w a_kp d Z K_Λ' ha0 hbase hdiff_ratio
  have hscale_pos : 0 < scale := by dsimp [scale, C_bd, N₀, ξ]; positivity
  have hS_sdiff_B : S \ B = Polymers Λ R M Λ' := by
    ext η; simp only [Finset.mem_sdiff, B]
    exact ⟨fun ⟨h1, h2⟩ => by by_contra hnot; exact h2 ⟨h1, hnot⟩,
      fun h => ⟨polymers_subset_univ' Λ R M Λ' h, fun h' => h'.2 h⟩⟩
  refine compat_polymer_sum_bound_core hD hq hR hCint ha hΛ hM sys hτ X A hscale_pos
    hw_le (by rw [hCw]; exact (Real.exp_pos _).le) Subset.rfl fun Γ_X hΓ_X => ?_
  rcases Finset.mem_filter.mp hΓ_X with ⟨hΓ_comp, hΓ_bd⟩
  have hΓ_univ : ∀ γ ∈ Γ_X, γ ∈ Polymers Λ R M Finset.univ := fun γ hγ =>
    polymers_subset_univ' Λ R M Λ' (((mem_compatPolymerSets_iff Λ R M Λ' Γ_X).mp hΓ_comp).1 hγ)
  let F := forbiddenPolymers Λ R M hM X Γ_X
  have hF_sub : F ⊆ S := fun η hη => by
    dsimp only [F] at hη; rw [forbiddenPolymers_def] at hη; exact (Finset.mem_filter.mp hη).1
  let F_Λ' := F \ B; let F_B := F ∩ B
  have hdiff_Λ' := hdiff_ratio (Finset.sdiff_subset_sdiff hF_sub Subset.rfl)
  rw [show (S \ B) \ F_Λ' = Polymers Λ R M Λ' \ F by
    rw [← hS_sdiff_B]; ext η; simp only [Finset.mem_sdiff, F_Λ']; tauto, hS_sdiff_B] at hdiff_Λ'
  have hratio_SF := ratio_sdiff_le (polymerIncompat Λ R M) w a_kp (fun V hV => (hbase V hV).1)
    (fun V hV η hη => ((hbase V hV).2 η hη).1) F_Λ' (Finset.sdiff_subset.trans hF_sub)
  have h1 := ratio_sdiff_diff_one_le (polymerIncompat Λ R M) w a_kp
    (fun η hη => ha0 η (Finset.sdiff_subset hη))
    (fun V hV => (hbase V (hV.trans Finset.sdiff_subset)).1)
    (fun V hV η hη => ((hbase V (hV.trans Finset.sdiff_subset)).2 η hη).1)
    (fun V hV η hη => ((hbase V (hV.trans Finset.sdiff_subset)).2 η hη).2) (U := S \ F_Λ') F_B
    (fun η hη => Finset.mem_sdiff.mpr ⟨hF_sub (Finset.mem_inter.mp hη).1,
      fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hη).2⟩)
  have h_term1 : ‖Z (S \ F) / Z S - Z (S \ F_Λ') / Z S‖ ≤
      Real.exp (∑ η ∈ F_Λ', a_kp η) * (2 * Real.exp (∑ η ∈ F_B, a_kp η) * ∑ η ∈ F_B, a_kp η) := by
    have hfac : Z (S \ F) / Z S - Z (S \ F_Λ') / Z S =
        (Z (S \ F_Λ') / Z S) * (Z ((S \ F_Λ') \ F_B) / Z (S \ F_Λ') - 1) := by
      rw [show S \ F = (S \ F_Λ') \ F_B by
        ext η; simp only [Finset.mem_sdiff, Finset.mem_inter, F_Λ', F_B]; tauto]
      field_simp [(hbase (S \ F_Λ') Finset.sdiff_subset).1, (hbase S Subset.rfl).1]
    rw [hfac, norm_mul]; exact mul_le_mul hratio_SF h1 (norm_nonneg _) (Real.exp_pos _).le
  have hFB_sum_le : (∑ η ∈ F_B, a_kp η) ≤ ∑ η ∈ F_B, a_kp η * Real.exp (-d η) :=
    Finset.sum_le_sum fun η hη => le_mul_of_one_le_right
      (ha0 η (hF_sub (Finset.inter_subset_left hη)))
      (Real.one_le_exp (neg_nonneg.mpr (d_le_zero_of_not_sub hR
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hη).2).1
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hη).2).2)))
  have hakp_le : ∀ M_sub : Finset (Finset (SpaceTimeCell Λ M)),
      (∑ η ∈ M_sub, a_kp η) ≤
        ∑ η ∈ M_sub, (1 / 2 : ℝ) * Real.exp (-((Real.log N₀ + 1) + 1) * (η.card : ℝ)) :=
    fun M_sub => Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) η.card])) (by norm_num)
  have hakp_FΛ' : (∑ η ∈ F_Λ', a_kp η) ≤
      (1 / 2 : ℝ) * (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)) :=
    (hakp_le F_Λ').trans (akp_forbidden_sum_le hD hR hΛ hM hΓ_univ hΓ_bd (K := F_Λ')
      Finset.sdiff_subset)
  have hakp_FB : (∑ η ∈ F_B, a_kp η) ≤
      (1 / 2 : ℝ) * (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)) :=
    (hakp_le F_B).trans (akp_forbidden_sum_le hD hR hΛ hM hΓ_univ hΓ_bd (K := F_B)
      Finset.inter_subset_left)
  let W_tail : ℝ := Real.exp (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)) *
    (Real.exp (-r_X / ξ) * Real.exp ((1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ)) *
      (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)))
  have h_term1_bd : ‖Z (S \ F) / Z S - Z (S \ F_Λ') / Z S‖ ≤ W_tail := by
    have hexp_sum : Real.exp (∑ η ∈ F_Λ', a_kp η) * Real.exp (∑ η ∈ F_B, a_kp η) ≤
        Real.exp (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hakp_FΛ', hakp_FB])
    have hmul := mul_le_mul hexp_sum (hFB_sum_le.trans
      (forbidden_akp_exp_d_sum_le hD hR hΛ hM hcompl hΓ_univ hΓ_bd (K := F_B)
        Finset.inter_subset_left))
      (Finset.sum_nonneg fun η hη => ha0 η (hF_sub (Finset.inter_subset_left hη)))
      (Real.exp_pos _).le
    refine (h_term1.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hmul zero_le_two).trans_eq
      (by dsimp only [W_tail, C_bd, N₀, r_X, ξ]; ring))
  have h_term2_bd :
      ‖Z (S \ F_Λ') / Z S - Z (Polymers Λ R M Λ' \ F) / Z (Polymers Λ R M Λ')‖ ≤ W_tail := by
    have hCbd_nn : 0 ≤ C_bd * (X.card : ℝ) := by positivity
    have hN0_nn : 0 ≤ N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have hexp_FΛ' : Real.exp (∑ η ∈ F_Λ', a_kp η) ≤
        Real.exp (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [hakp_FΛ', hCbd_nn, hN0_nn])
    have hmul := mul_le_mul hexp_FΛ'
      (forbidden_akp_exp_d_sum_le hD hR hΛ hM hcompl hΓ_univ hΓ_bd (K := F_Λ')
        Finset.sdiff_subset)
      (Finset.sum_nonneg fun η hη =>
        mul_nonneg (ha0 η (hF_sub (Finset.sdiff_subset hη))) (Real.exp_pos _).le)
      (Real.exp_pos _).le
    refine (hdiff_Λ'.trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hmul zero_le_two).trans_eq
        (by dsimp only [W_tail, C_bd, N₀, r_X, ξ]; ring))
  have h_comb : ‖Z (S \ F) / Z S - Z (Polymers Λ R M Λ' \ F) / Z (Polymers Λ R M Λ')‖ ≤
      2 * Real.exp (C_bd * (X.card : ℝ)) * Real.exp (-r_X / ξ) *
        Real.exp ((N₀ + 1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ)) *
        (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)) := by
    have hW : W_tail + W_tail = 2 * Real.exp (C_bd * (X.card : ℝ)) * Real.exp (-r_X / ξ) *
        Real.exp ((N₀ + 1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ)) *
        (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)) := by
      dsimp only [W_tail]
      rw [show (N₀ + 1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ) =
        N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ) + (1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ) by ring,
        Real.exp_add, Real.exp_add]
      ring
    exact ((norm_sub_le_norm_sub_add_norm_sub _ (Z (S \ F_Λ') / Z S) _).trans
      (add_le_add h_term1_bd h_term2_bd)).trans_eq hW
  have hCw_nn : 0 ≤ C_w := by rw [hCw]; exact (Real.exp_pos _).le
  have hstep_full := mul_le_mul_of_nonneg_right
    (h_comb.trans (mul_le_mul_of_nonneg_left (nat_add_mul_le_exp_mul_add_one
      (by dsimp [C_bd]; positivity) (by dsimp [N₀]; positivity) (nat_le_exp X.card)
      (Real.one_le_exp (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
      (by positivity))) (Finset.prod_nonneg (s := Γ_X) fun γ _ => pow_nonneg hCw_nn γ.card)
  refine (hstep_full.trans_eq ?_).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cw_prod_absorb Γ_X Finset.card (c := N₀ + 1 / 2)
      (E_exp := Real.log ((cellDegBound D R : ℝ) + 1) + 2) hCw
      (by have h1 : N₀ = (cellDegBound D R : ℝ) + 1 := rfl; linarith only [hE_const, h1]))
      (add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) zero_le_one)) hscale_pos.le)
  dsimp only [scale]
  rw [show (C_bd + 1) * (X.card : ℝ) = C_bd * (X.card : ℝ) + (X.card : ℝ) by ring, Real.exp_add]
  ring

private lemma part2_compat_polymer_sum_bound {D q R M : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 0 < Cint)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ)
    (hM : 0 < M)
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {τ : ℝ} (hτ : 0 ≤ τ)
    {Λ' X : Finset Λ} (A : LocalAlg (Fin q) X) (hcompl : (Finset.univ \ Λ').Nonempty)
    {C_w : ℝ} (hw_le : (q : ℝ) ^ cellVolBound D R *
      max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ)) ≤ C_w)
    {E_const : ℝ} (hCw : C_w = Real.exp (-E_const))
    (hE_const : (1 / 2 : ℝ) * ((cellDegBound D R : ℝ) + 2) +
      Real.log ((cellDegBound D R : ℝ) + 1) + 2 ≤ E_const) :
    let N₀ : ℝ := (cellDegBound D R : ℝ) + 1; let ξ : ℝ := 4 * (R : ℝ)
    let C_bd : ℝ := 2 * (1 + cellVolBound D R : ℝ); let S := Polymers Λ R M Finset.univ
    let r_X : ℝ := setDist (latticeInducedGraph Λ) X (Finset.univ \ Λ')
    let scale₂ : ℝ := Real.exp (-r_X / ξ) * Real.exp ((1 / 2 : ℝ) * C_bd * (X.card : ℝ))
    let w : Finset (SpaceTimeCell Λ M) → ℂ := polymerWeight sys τ
    let a_kp : Finset (SpaceTimeCell Λ M) → ℝ := fun γ =>
      (1 / 2 : ℝ) * Real.exp (-(Real.log N₀ + 3) * (γ.card : ℝ))
    let Z := ProbabilityTheory.polymerPartitionZ (polymerIncompat Λ R M) w
    let K_univ := (compatPolymerSets Λ R M Finset.univ).filter
      (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ)
    let K_Λ' := (compatPolymerSets Λ R M Λ').filter
      (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ)
    (hbase : ∀ S' ⊆ S, Z S' ≠ 0 ∧ ∀ γ ∈ S',
      ‖Z (S'.erase γ) / Z S'‖ ≤ Real.exp (a_kp γ) ∧ ‖1 - Z (S'.erase γ) / Z S'‖ ≤ 2 * a_kp γ) →
    ‖∑ Γ_X ∈ K_univ \ K_Λ', polymerKernel sys τ A Γ_X *
      (Z (S \ forbiddenPolymers Λ R M hM X Γ_X) / Z S)‖ ≤
      ‖A‖ * (q : ℝ) ^ X.card * (C_bd * (X.card : ℝ) + 1) *
        Real.exp (C_bd * Real.exp (-1) * (X.card : ℝ)) * scale₂ := by
  intro N₀ ξ C_bd S r_X scale₂ w a_kp Z K_univ K_Λ' hbase
  have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  have hscale₂_pos : 0 < scale₂ := by dsimp [scale₂]; positivity
  have hS_valid : ∀ η ∈ S, η ⊆ validCells Λ R M Finset.univ ∧
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected := fun η hη =>
    let hm := (mem_Polymers_iff Λ R M Finset.univ η).mp hη; ⟨hm.1, hm.2.2.1⟩
  refine compat_polymer_sum_bound_core hD hq hR hCint ha hΛ hM sys hτ X A hscale₂_pos
    hw_le (by rw [hCw]; exact (Real.exp_pos _).le) Finset.sdiff_subset fun Γ_X hmem => ?_
  rcases Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1 with ⟨hΓ_comp, hΓ_bd⟩
  have hΓ_sub := ((mem_compatPolymerSets_iff Λ R M Finset.univ Γ_X).mp hΓ_comp).1
  obtain ⟨γ₀, hγ₀, hγ₀_not⟩ : ∃ γ₀ ∈ Γ_X, ¬ polymerSupp Λ R γ₀ ⊆ Λ' := by
    by_contra hall; push Not at hall
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr
      ⟨(mem_compatPolymerSets_iff Λ R M Λ' Γ_X).mpr
        ⟨fun γ hγ => (mem_polymers_sub_iff Λ R M (hΓ_sub hγ)).mpr (hall γ hγ),
          (mem_compatPolymerSets_iff Λ R M Finset.univ Γ_X).mp hΓ_comp |>.2⟩, hΓ_bd⟩)
  have hsd0 := setDist_le_of_touchesBoundary hΛ hM hcompl
    (hS_valid γ₀ (hΓ_sub hγ₀)).2 (hΓ_bd γ₀ hγ₀)
  rw [setDist_compl_eq_zero_of_not_subset hγ₀_not, add_zero] at hsd0
  have hr_le : r_X / ξ ≤ (1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left (hsd0.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hγ₀) (by positivity)))
      (one_div_pos.mpr hξ_pos).le
    rw [show (1 / ξ) * (2 * (R : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ)) =
        (1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ) by dsimp only [ξ]; exact inv_fourR_mul_twoR hR _,
      show (1 / ξ) * r_X = r_X / ξ by ring] at h2
    exact h2
  let F := forbiddenPolymers Λ R M hM X Γ_X
  have hrat := ratio_sdiff_le (polymerIncompat Λ R M) w a_kp
    (fun V hV => (hbase V hV).1) (fun V hV η hη => ((hbase V hV).2 η hη).1) F
    (fun η hη => by dsimp only [F] at hη; rw [forbiddenPolymers_def] at hη
                    exact (Finset.mem_filter.mp hη).1)
  have hakp : (∑ η ∈ F, a_kp η) ≤
      (1 / 2 : ℝ) * (C_bd * (X.card : ℝ) + N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)) :=
    (Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) η.card])) (by norm_num)).trans
      (akp_forbidden_sum_le hD hR hΛ hM (fun γ hγ => hΓ_sub hγ) hΓ_bd (K := F) Subset.rfl)
  have h1_le_exp : 1 ≤ Real.exp (-r_X / ξ) * Real.exp ((1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff, neg_div]
    linarith only [hr_le]
  have hstep1 : ‖Z (S \ F) / Z S‖ ≤
      scale₂ * Real.exp ((1 / 2 : ℝ) * (N₀ + 1) * ∑ γ ∈ Γ_X, (γ.card : ℝ)) := by
    have hexp_hakp : Real.exp (∑ η ∈ F, a_kp η) ≤
        Real.exp ((1 / 2 : ℝ) * C_bd * (X.card : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hakp])
    have hprod := mul_le_mul (hrat.trans hexp_hakp) h1_le_exp zero_le_one (by positivity)
    rw [mul_one] at hprod
    refine hprod.trans_eq ?_
    dsimp only [scale₂]
    rw [show (1 / 2 : ℝ) * (N₀ + 1) * ∑ γ ∈ Γ_X, (γ.card : ℝ) =
      (1 / 2 : ℝ) * N₀ * ∑ γ ∈ Γ_X, (γ.card : ℝ) + (1 / 2 : ℝ) * ∑ γ ∈ Γ_X, (γ.card : ℝ) by
        ring, Real.exp_add]
    ring
  have h_Cw_absorb2 := cw_prod_absorb Γ_X Finset.card (c := (1 / 2 : ℝ) * (N₀ + 1))
    (E_exp := Real.log ((cellDegBound D R : ℝ) + 1) + 2) hCw
    (by have : N₀ = (cellDegBound D R : ℝ) + 1 := rfl; linarith)
  exact (((mul_le_mul_of_nonneg_right hstep1 (Finset.prod_nonneg fun _ _ =>
    pow_nonneg (by rw [hCw]; exact (Real.exp_pos _).le) _)).trans_eq (mul_assoc scale₂ _ _)).trans
    (mul_le_mul_of_nonneg_left h_Cw_absorb2 hscale₂_pos.le)).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (by linarith [Finset.sum_nonneg (s := Γ_X) fun x _ => (Nat.cast_nonneg (α := ℝ) x.card)]))
    hscale₂_pos.le)

/-- **Uniform exponential local indistinguishability (`\cite[Theorem~2.3]{AHLW25}`)**:
there exist `a ∈ (0, 1)`, `τ₀ > 0`, `C₁, C₂, ξ > 0` depending only on `D, q, R, Cint` such that
every `WeaklyInteractingSystem D q R Cint a Λ` satisfies `HasUniformLocalIndistinguishability`
with `R₀ = 1`, `β₀ = τ₀`, `fLI(s) = C₁ exp(C₂ s)`, and `zeLI(r) = exp(-r / ξ)`. -/
theorem weaklyInteracting_hasUniformExponentialLI {D q R : ℕ} {Cint : ℝ}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 0 < Cint) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ τ₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ ξ > 0,
      ∀ (Λ : Finset (Fin D → ℤ)) [Nonempty Λ],
        IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ →
        ∀ (sys : WeaklyInteractingSystem D q R Cint a Λ),
          HasUniformLocalIndistinguishability
            (latticeInducedGraph Λ) sys.interaction 1 τ₀
            (fun s => C₁ * Real.exp (C₂ * s)) (fun r => Real.exp (-r / ξ)) := by
  let N₀ : ℝ := (cellDegBound D R : ℝ) + 1; let V₀ : ℝ := (q : ℝ) ^ cellVolBound D R
  let μ₀ : ℝ := Real.log N₀ + 1
  have hN₀ : 1 ≤ N₀ := by dsimp [N₀]; linarith [Nat.cast_nonneg (α := ℝ) (cellDegBound D R)]
  have hV₀ : 1 ≤ V₀ := by dsimp [V₀]; exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  let E_const : ℝ := 2 * μ₀ + 6 + N₀; let τ₀ : ℝ := Real.log V₀ + E_const
  have hτ₀_pos : 0 < τ₀ := by
    have := Real.log_nonneg hV₀; have := Real.log_nonneg hN₀; dsimp [τ₀, E_const, μ₀]; linarith
  let a : ℝ := min (1 / 2) (Real.exp (-τ₀) / (4 * τ₀ * Cint))
  have ha_pos : 0 < a := lt_min (by norm_num) (div_pos (Real.exp_pos _) (by positivity))
  have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  let ξ : ℝ := 4 * (R : ℝ); have hξ_pos : 0 < ξ := by positivity
  let C_bd : ℝ := 2 * (1 + cellVolBound D R : ℝ); let C_kp : ℝ := 2 * (C_bd + N₀) + 1
  let C₁ : ℝ := (C_bd + 1) * (C_kp + 1); let C₂ : ℝ := Real.log (q : ℝ) + 2 * C_bd + 2
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, C_kp, C_bd, N₀]; positivity
  have hC₂_pos : 0 < C₂ := by
    have := Real.log_pos (by exact_mod_cast (by omega : 1 < q) : (1 : ℝ) < q)
    dsimp [C₂, C_bd]; positivity
  refine ⟨a, ha_mem, τ₀, hτ₀_pos, C₁, hC₁_pos, C₂, hC₂_pos, ξ, hξ_pos, fun Λ _ hΛ sys =>
    ⟨fun _ _ => by positivity,
    fun _ _ _ _ hs => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hC₂_pos.le)) hC₁_pos.le,
    fun _ _ _ _ hr => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr) hξ_pos.le),
    by rw [show (fun r : ℝ => Real.exp (-r / ξ)) = fun r => Real.exp (-(1 / ξ) * r) by
         ext r; ring_nf]
       exact Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
         (neg_lt_zero.mpr (one_div_pos.mpr hξ_pos)) Filter.tendsto_id),
    hτ₀_pos.le, fun β hβ_gt Λ' hΛ'sub hΛ'conn _ X hXΛ' hXconn A => ?_⟩⟩
  have hβ_pos : 0 < β := lt_trans hτ₀_pos hβ_gt
  let M : ℕ := Nat.floor (β / τ₀)
  have hM_ge1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast (one_le_div hτ₀_pos).mpr hβ_gt.le)
  have hM_pos : 0 < M := hM_ge1; let τ : ℝ := β / (M : ℝ)
  have hτ_ge : τ₀ ≤ τ := by
    have h1 := (le_div_iff₀ hτ₀_pos).mp (Nat.floor_le (div_nonneg hβ_pos.le hτ₀_pos.le))
    rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]; linarith
  have hτ_lt : τ < 2 * τ₀ := by
    have h1 : β < ((M : ℝ) + 1) * τ₀ := (div_lt_iff₀ hτ₀_pos).mp (Nat.lt_floor_add_one _)
    have h2 : ((M : ℝ) + 1) * τ₀ ≤ 2 * (M : ℝ) * τ₀ := by
      nlinarith only [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM_ge1, hτ₀_pos]
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr (by linarith only [h1, h2])
  have hτ_nn : 0 ≤ τ := hτ₀_pos.le.trans hτ_ge
  have hw_exp2 : Real.exp (τ * a * Cint) - 1 ≤ Real.exp (-τ₀) := by
    have harg_le : τ * a * Cint ≤ (1 / 2) * Real.exp (-τ₀) :=
      (mul_le_mul (mul_le_mul hτ_lt.le (min_le_right _ _) ha_pos.le (by positivity))
        le_rfl hCint.le (by positivity)).trans_eq (by field_simp [hτ₀_pos.ne', hCint.ne']; ring)
    have hx_nn : 0 ≤ τ * a * Cint := by positivity
    have hx_le1 : τ * a * Cint ≤ 1 :=
      harg_le.trans (by nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ₀_pos.le)])
    have hbnd := Real.exp_bound (x := τ * a * Cint) (n := 1)
      (by rw [abs_of_nonneg hx_nn]; exact hx_le1)
    linarith [(abs_le.mp (by simpa [Finset.sum_range_one, abs_of_nonneg hx_nn] using hbnd)).2]
  let C_w : ℝ := Real.exp (-E_const)
  have hCw_eq : V₀ * Real.exp (-τ₀) = C_w := by
    dsimp [C_w, τ₀]; rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    have hV0_pos : (0 : ℝ) < V₀ := by positivity
    field_simp [hV0_pos.ne']
  have hw_bound : V₀ * max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ)) ≤ C_w :=
    (mul_le_mul_of_nonneg_left (max_le hw_exp2 (Real.exp_le_exp.mpr (neg_le_neg hτ_ge)))
      (by positivity)).trans_eq hCw_eq
  let S := Polymers Λ R M Finset.univ; let w : Finset (SpaceTimeCell Λ M) → ℂ := polymerWeight sys τ
  let a_kp : Finset (SpaceTimeCell Λ M) → ℝ := fun γ =>
    (1 / 2 : ℝ) * Real.exp (-(Real.log N₀ + 3) * (γ.card : ℝ))
  let cost : Finset (SpaceTimeCell Λ M) → ℝ := fun γ => (γ.card : ℝ)
  have hS_valid : ∀ η ∈ S, η ⊆ validCells Λ R M Finset.univ ∧
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected := fun η hη =>
    let hm := (mem_Polymers_iff Λ R M Finset.univ η).mp hη; ⟨hm.1, hm.2.2.1⟩
  have hw_le_S : ∀ γ ∈ S, ‖w γ‖ ≤ C_w ^ γ.card := fun γ hγ =>
    (norm_polymerWeight_le hD hq hR hCint.le ha_mem hΛ sys hτ_nn hγ).trans
      (pow_le_pow_left₀ (by positivity) hw_bound _)
  have hlog3 : (Real.log N₀ + 1) + 2 = Real.log N₀ + 3 := by ring
  obtain ⟨ha0, ha1, hkp, hdecay⟩ :=
    kotecky_preiss_decay_check hD hR hΛ hM_pos hN₀ rfl rfl rfl rfl hw_le_S
  simp only [hlog3] at ha0 ha1 hkp hdecay
  have hbase := ProbabilityTheory.polymerPartitionZ_ratio_le
    (polymerIncompat Λ R M) (instSymmPolymerIncompat Λ R M) w a_kp S ha0 ha1 hkp
  by_cases hcompl_empty : (Finset.univ \ Λ').Nonempty
  · let r_X : ℝ := setDist (latticeInducedGraph Λ) X (Finset.univ \ Λ')
    let B : Finset (Finset (SpaceTimeCell Λ M)) := S \ Polymers Λ R M Λ'
    let d : Finset (SpaceTimeCell Λ M) → ℝ := fun η => (1 / ξ) *
      (setDist (latticeInducedGraph Λ) (polymerSupp Λ R η) (Finset.univ \ Λ') -
        2 * (R : ℝ) * (η.card : ℝ))
    have hdtri : ∀ γ ∈ S, ∀ η ∈ S, η ≠ γ → polymerIncompat Λ R M γ η →
        d γ ≤ cost γ + cost η + d η := fun γ _ η hη _ hinc => by
      have h1 := mul_le_mul_of_nonneg_left
        (setDist_triangle_supp_incompat hΛ (hS_valid η hη).2 hinc hcompl_empty)
        (one_div_pos.mpr hξ_pos).le
      rw [mul_add, show ξ = 4 * (R : ℝ) from rfl, inv_fourR_mul_twoR hR] at h1
      dsimp only [d, cost, ξ]; rw [mul_sub, mul_sub, inv_fourR_mul_twoR hR, inv_fourR_mul_twoR hR]
      linarith only [h1, Nat.cast_nonneg (α := ℝ) γ.card, Nat.cast_nonneg (α := ℝ) η.card]
    have hdiff_ratio := fun {K_sub : Finset (Finset (SpaceTimeCell Λ M))} (hK : K_sub ⊆ S \ B) =>
      ProbabilityTheory.polymerPartitionZ_erase_finset_ratio_diff_le
        (polymerIncompat Λ R M) (instSymmPolymerIncompat Λ R M) w a_kp S B d cost
        ha0 ha1 hkp (fun _ _ => Nat.cast_nonneg _)
        (fun η hη => d_le_zero_of_not_sub hR (Finset.mem_sdiff.mp hη).1 (Finset.mem_sdiff.mp hη).2)
        hdtri hdecay hK
    rw [gibbs_trace_eq_sum_polymerKernel_ratio sys hq hM_pos (Finset.subset_univ X) A β,
      gibbs_trace_eq_sum_polymerKernel_ratio sys hq hM_pos hXΛ' A β]
    dsimp only; rw [show β / (M : ℝ) = τ from rfl]
    let Z := ProbabilityTheory.polymerPartitionZ (polymerIncompat Λ R M) w
    let K_univ := (compatPolymerSets Λ R M Finset.univ).filter
      (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM_pos X γ)
    let K_Λ' := (compatPolymerSets Λ R M Λ').filter
      (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM_pos X γ)
    have hK_sub : K_Λ' ⊆ K_univ := fun Γ_X hΓ => by
      rcases Finset.mem_filter.mp hΓ with ⟨hcomp, hbd⟩
      rcases (mem_compatPolymerSets_iff Λ R M Λ' Γ_X).mp hcomp with ⟨hsub, hinc⟩
      exact Finset.mem_filter.mpr ⟨(mem_compatPolymerSets_iff Λ R M Finset.univ Γ_X).mpr
        ⟨hsub.trans (polymers_subset_univ' Λ R M Λ'), hinc⟩, hbd⟩
    rw [show (∑ Γ_X ∈ K_univ, polymerKernel sys τ A Γ_X *
          (Z (S \ forbiddenPolymers Λ R M hM_pos X Γ_X) / Z S)) -
          (∑ Γ_X ∈ K_Λ', polymerKernel sys τ A Γ_X *
            (Z (Polymers Λ R M Λ' \ forbiddenPolymers Λ R M hM_pos X Γ_X) /
              Z (Polymers Λ R M Λ'))) =
        (∑ Γ_X ∈ K_Λ', polymerKernel sys τ A Γ_X *
          (Z (S \ forbiddenPolymers Λ R M hM_pos X Γ_X) / Z S -
            Z (Polymers Λ R M Λ' \ forbiddenPolymers Λ R M hM_pos X Γ_X) /
              Z (Polymers Λ R M Λ'))) +
        ∑ Γ_X ∈ K_univ \ K_Λ', polymerKernel sys τ A Γ_X *
          (Z (S \ forbiddenPolymers Λ R M hM_pos X Γ_X) / Z S) by
      rw [← Finset.sum_sdiff hK_sub]; simp only [mul_sub, Finset.sum_sub_distrib]; abel]
    have hE1 : (cellDegBound D R : ℝ) + 1 + 1 / 2 +
        Real.log ((cellDegBound D R : ℝ) + 1) + 2 ≤ E_const := by
      have := Real.log_nonneg hN₀; dsimp only [E_const, μ₀, N₀] at this ⊢; linarith
    have hE2 : (1 / 2 : ℝ) * ((cellDegBound D R : ℝ) + 2) +
        Real.log ((cellDegBound D R : ℝ) + 1) + 2 ≤ E_const := by
      have := Real.log_nonneg hN₀; have := Nat.cast_nonneg (α := ℝ) (cellDegBound D R)
      dsimp only [E_const, μ₀, N₀] at *; linarith
    have hPart1 := part1_compat_polymer_sum_bound hD hq hR hCint ha_mem hΛ hM_pos sys hτ_nn A
      hcompl_empty hw_bound rfl hE1 ha0 hbase hdiff_ratio
    have hPart2 := part2_compat_polymer_sum_bound hD hq hR hCint ha_mem hΛ hM_pos sys hτ_nn A
      hcompl_empty hw_bound rfl hE2 hbase
    have hq_pow : (q : ℝ) ^ X.card = Real.exp (Real.log (q : ℝ) * (X.card : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < q))]
    have h_scale_sum :
        (2 * (C_bd + N₀) * Real.exp (-r_X / ξ) * Real.exp ((C_bd + 1) * (X.card : ℝ))) +
          (Real.exp (-r_X / ξ) * Real.exp ((1 / 2 : ℝ) * C_bd * (X.card : ℝ))) ≤
        C_kp * Real.exp (-r_X / ξ) * Real.exp ((C_bd + 1) * (X.card : ℝ)) := by
      have hle_exp : Real.exp ((1 / 2 : ℝ) * C_bd * (X.card : ℝ)) ≤
          Real.exp ((C_bd + 1) * (X.card : ℝ)) := Real.exp_le_exp.mpr
        (by nlinarith [show 0 ≤ C_bd * (X.card : ℝ) by positivity, Nat.cast_nonneg (α := ℝ) X.card])
      have := mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos (-r_X / ξ)).le
      dsimp only [C_kp]; linarith
    have h1 : ‖A‖ * Real.exp (Real.log (q : ℝ) * (X.card : ℝ)) * (C_bd * (X.card : ℝ) + 1) *
          Real.exp (C_bd * Real.exp (-1) * (X.card : ℝ)) ≤
        ‖A‖ * Real.exp (Real.log (q : ℝ) * (X.card : ℝ)) *
          ((C_bd + 1) * Real.exp (X.card : ℝ)) * Real.exp (C_bd * 1 * (X.card : ℝ)) := by
      gcongr
      · nlinarith [nat_le_exp X.card, Real.one_le_exp (Nat.cast_nonneg (α := ℝ) X.card)]
      · exact Real.exp_le_one_iff.mpr (by norm_num)
    have hC1_ge : (C_bd + 1) * C_kp ≤ C₁ := by
      dsimp only [C₁]; nlinarith only [show 0 ≤ C_bd + 1 by positivity, show 0 ≤ C_kp by positivity]
    have hexp_eq : Real.exp (Real.log (q : ℝ) * (X.card : ℝ)) * Real.exp (X.card : ℝ) *
        Real.exp (C_bd * 1 * (X.card : ℝ)) * Real.exp ((C_bd + 1) * (X.card : ℝ)) =
        Real.exp (C₂ * (X.card : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [C₂]; ring
    have h3 : ‖A‖ * Real.exp (Real.log (q : ℝ) * (X.card : ℝ)) *
          ((C_bd + 1) * Real.exp (X.card : ℝ)) * Real.exp (C_bd * 1 * (X.card : ℝ)) *
          (C_kp * Real.exp (-r_X / ξ) * Real.exp ((C_bd + 1) * (X.card : ℝ))) ≤
        ‖A‖ * (C₁ * Real.exp (C₂ * (X.card : ℝ))) * Real.exp (-r_X / ξ) := by
      rw [show ‖A‖ * Real.exp (Real.log (q : ℝ) * (X.card : ℝ)) *
            ((C_bd + 1) * Real.exp (X.card : ℝ)) * Real.exp (C_bd * 1 * (X.card : ℝ)) *
            (C_kp * Real.exp (-r_X / ξ) * Real.exp ((C_bd + 1) * (X.card : ℝ))) =
          ‖A‖ * ((C_bd + 1) * C_kp * Real.exp (C₂ * (X.card : ℝ))) * Real.exp (-r_X / ξ) by
        rw [← hexp_eq]; ring]; gcongr
    exact (((norm_add_le _ _).trans (add_le_add hPart1 hPart2)).trans_eq
      (by rw [← hq_pow]; ring)).trans ((mul_le_mul h1 h_scale_sum (by positivity)
        (by positivity)).trans h3)
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hcompl_empty
    have hΛ'_eq : Λ' = Finset.univ := Finset.Subset.antisymm hΛ'sub hcompl_empty
    subst hΛ'_eq; rw [sub_self, norm_zero]; positivity

end UniformExponentialLI

/-! ### 2. Rapid Ground-State Convergence (`\label{thm:Yarconv}`, Theorem 4.1) -/

section RapidGroundStateConvergence

private lemma z_sub_one_cledos_bound {ι : Type*} [Fintype ι] {N' m : ℕ}
    (e : ι ≃ Fin N') (ev0 : Fin N' → ℝ) (hev0_anti : Antitone ev0) {j₀ : Fin N'}
    (hj₀ : (j₀ : ℕ) = N' - 1) (hmin0 : ev0 j₀ = 0) {δ β cardΛ' : ℝ}
    (hgap : δ ≤ ev0 ⟨N' - 2, by omega⟩) (hδ : 0 < δ) (hβ_pos : 0 < β) (hcard1 : 1 ≤ cardΛ')
    (hbins : ∀ k : ℕ, (((Finset.univ.filter fun j : Fin N' =>
        (k : ℝ) * δ ≤ ev0 j ∧ ev0 j < ((k + 1 : ℕ) : ℝ) * δ).card : ℝ)) ≤
      1 + (k : ℝ) ^ m * cardΛ' ^ (m * k)) :
    let Z : ℝ := ∑ j : ι, Real.exp (-β * ev0 (e j))
    1 ≤ Z ∧ 2 * (Z - 1) / Z ≤ 2 * cledosGeomConst m * (1 + cardΛ' ^ m) * Real.exp (-δ * β) := by
  intro Z
  have hZ_split : Z = 1 + ∑ j ∈ Finset.univ.erase j₀, Real.exp (-β * ev0 j) := by
    dsimp only [Z]; rw [Equiv.sum_comp e fun j : Fin N' => Real.exp (-β * ev0 j),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hmin0, mul_zero, Real.exp_zero]
  have hZ_ge_one : 1 ≤ Z := by
    rw [hZ_split]; linarith [Finset.sum_nonneg (s := Finset.univ.erase j₀)
      fun j _ => (Real.exp_pos (-β * ev0 j)).le]
  have hZ_pos : 0 < Z := by linarith
  refine ⟨hZ_ge_one, ?_⟩
  have hgap_δ : ∀ j ∈ Finset.univ.erase j₀, δ ≤ ev0 j := fun j hj => by
    have hj_le : j ≤ ⟨N' - 2, by omega⟩ := by
      change (j : ℕ) ≤ N' - 2; have := j.isLt
      have : (j : ℕ) ≠ N' - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext (hj₀ ▸ h)); omega
    linarith only [hgap, hev0_anti hj_le]
  let q_exp : ℝ := cardΛ' ^ m * Real.exp (-δ * β)
  by_cases hlarge : 1 / 2 ≤ (1 + cardΛ' ^ m) * Real.exp (-δ * β)
  · exact (by rw [div_le_iff₀ hZ_pos]; linarith only [hZ_ge_one] :
      2 * (Z - 1) / Z ≤ 2).trans (by nlinarith [two_le_cledosGeomConst m])
  · push Not at hlarge; let bin : Fin N' → ℕ := fun j => Nat.floor (ev0 j / δ)
    have hbin_mem : ∀ j ∈ Finset.univ.erase j₀,
        bin j ∈ Finset.Icc 1 ((Finset.univ.erase j₀).sup bin) := fun j hj =>
      Finset.mem_Icc.mpr ⟨by
        rw [Nat.le_floor_iff (div_nonneg (by linarith only [hgap_δ j hj, hδ]) hδ.le), Nat.cast_one]
        exact (one_le_div hδ).mpr (hgap_δ j hj), Finset.le_sup hj⟩
    have hZ_sub : Z - 1 ≤ cledosGeomConst m * q_exp := by
      rw [show Z - 1 = ∑ j ∈ Finset.univ.erase j₀, Real.exp (-β * ev0 j) by
        linarith only [hZ_split], ← Finset.sum_fiberwise_of_maps_to hbin_mem]
      refine (Finset.sum_le_sum fun k _ => ?_).trans (sum_Icc_one_add_pow_mul_pow_le
        (mul_nonneg (pow_nonneg (by linarith) m) (Real.exp_pos _).le)
        ((show q_exp ≤ (1 + cardΛ' ^ m) * Real.exp (-δ * β) by
          dsimp [q_exp]; gcongr; linarith).trans hlarge.le))
      have hbin_sub : (Finset.univ.erase j₀).filter (fun j => bin j = k) ⊆ Finset.univ.filter
          fun j : Fin N' => (k : ℝ) * δ ≤ ev0 j ∧ ev0 j < ((k + 1 : ℕ) : ℝ) * δ := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hj ⊢
        have hnn : 0 ≤ ev0 j / δ := div_nonneg
          (by linarith only [hgap_δ j (Finset.mem_erase.mpr ⟨hj.1.1, Finset.mem_univ _⟩), hδ]) hδ.le
        exact ⟨(le_div_iff₀ hδ).mp (hj.2 ▸ Nat.floor_le hnn),
          (div_lt_iff₀ hδ).mp (by
            rw [← hj.2]; dsimp [bin]; push_cast; exact Nat.lt_floor_add_one _)⟩
      have hterm_le : ∀ j ∈ (Finset.univ.erase j₀).filter (fun j => bin j = k),
          Real.exp (-β * ev0 j) ≤ (Real.exp (-δ * β)) ^ k := fun j hj => by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        nlinarith only [(Finset.mem_filter.mp (hbin_sub hj)).2.1, hβ_pos]
      have h1_le : (Real.exp (-δ * β)) ^ k ≤ q_exp ^ k := pow_le_pow_left₀ (Real.exp_pos _).le
        (by have := one_le_pow₀ hcard1 (n := m); dsimp [q_exp]
            nlinarith only [this, Real.exp_pos (-δ * β)]) k
      refine (((Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hbin_sub)).trans
          (hbins k)) (pow_nonneg (Real.exp_pos _).le k))).trans ?_
      rw [add_mul, show ((k : ℝ) ^ m * cardΛ' ^ (m * k)) * (Real.exp (-δ * β)) ^ k =
        (k : ℝ) ^ m * q_exp ^ k by dsimp [q_exp]; rw [mul_pow, ← pow_mul]; ring]
      nlinarith only [h1_le, show 0 ≤ (k : ℝ) ^ m by positivity]
    have hc_pos : 0 < cledosGeomConst m := by linarith [two_le_cledosGeomConst m]
    have h1 : 2 * (Z - 1) / Z ≤ 2 * (cledosGeomConst m * q_exp) :=
      ((by gcongr : 2 * (Z - 1) / Z ≤ 2 * (Z - 1) / 1).trans_eq (div_one _)).trans
        (by linarith [hZ_sub])
    dsimp [q_exp] at h1; nlinarith [Real.exp_pos (-δ * β)]

/-- Explicit `(CLEDOS) + (LI) → (CONV)` bound for `β > β₀` with `Λ`-independent constant
`C_m = max (cledosGeomConst m) (1 - fLI 0)`. -/
private lemma cledos_explicit_conv_bound_of_threshold {Λ S : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph Λ) (hG : G.Connected)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S) {D m : ℕ} {Cvol R₀ β₀ δ : ℝ} {fLI zeLI : ℝ → ℝ}
    (hvol : IsVolumeGrowthGraph G D Cvol) (hCvol : 0 ≤ Cvol) (hR₀ : 0 < R₀)
    (hS : 2 ≤ Fintype.card S) (hLI : HasUniformLocalIndistinguishability G Φ R₀ β₀ fLI zeLI)
    (hcledos : HasControlledLowEnergyDOS G Φ R₀ δ m) {X : Finset Λ} (hXsub : X ⊆ Finset.univ)
    (hXconn : IsConnectedSubgraph G X) (A : LocalAlg S X) {β : ℝ} (hβ : β₀ < β)
    {r : ℝ} (hr : R₀ < r) :
    let C_m : ℝ := max (cledosGeomConst m) (1 - fLI 0)
    ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β * localEmbed hXsub A).trace -
      (groundStateProj (Φ.isHermitian_localHamiltonian Finset.univ) * localEmbed hXsub A).trace‖ ≤
    2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
      (zeLI r + C_m * (1 + (1 + Cvol * r ^ D) ^ m) * Real.exp (-δ * β))) := by
  intro C_m
  obtain ⟨hfLI_nonneg, hfLI_mono, hzeLI_anti, hzeLI_tend, hβ₀_nonneg, hLI_all⟩ := hLI
  have hβ_pos : 0 < β := lt_of_le_of_lt hβ₀_nonneg hβ
  obtain ⟨hδ, hm, hcledos_loc⟩ := hcledos
  have hCm_ge_geom : cledosGeomConst m ≤ C_m := le_max_left _ _
  have hCm_ge_fLI : 1 - fLI 0 ≤ C_m := le_max_right _ _
  have hCm_ge2 : 2 ≤ C_m := (two_le_cledosGeomConst m).trans hCm_ge_geom
  have hCm_pos : 0 < C_m := by linarith
  have hsub_gap : ∀ (Λ' : Finset Λ), IsConnectedSubgraph G Λ' →
      (∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ') → 2 ≤ Fintype.card (↥Λ' → S) ∧
      ∀ (hN : 2 ≤ Fintype.card (↥Λ' → S)),
        δ ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
              ⟨Fintype.card (↥Λ' → S) - 2, by omega⟩ -
            (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
              ⟨Fintype.card (↥Λ' → S) - 1, by omega⟩ := by
    intro Λ' _ ⟨x₀, hx₀, _⟩
    have hN' : 2 ≤ Fintype.card (↥Λ' → S) := by
      rw [Fintype.card_fun, Fintype.card_coe]
      exact (hS.trans_eq (pow_one _).symm).trans
        (Nat.pow_le_pow_right Fintype.card_pos (Finset.card_pos.mpr ⟨x₀, hx₀⟩))
    refine ⟨hN', fun _ => ?_⟩
    obtain ⟨hmin0, hbins⟩ := hcledos_loc Λ' ‹_› ⟨x₀, hx₀, ‹_›⟩
    rw [hmin0, sub_zero]; by_contra hlt; push Not at hlt
    have hcard0 := hbins 0; simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul,
      zero_pow (by omega : m ≠ 0), add_zero] at hcard0
    let j₀ : Fin (Fintype.card (↥Λ' → S)) := ⟨Fintype.card (↥Λ' → S) - 1, by omega⟩
    let j₁ : Fin (Fintype.card (↥Λ' → S)) := ⟨Fintype.card (↥Λ' → S) - 2, by omega⟩
    have hsub : ({j₀, j₁} : Finset (Fin (Fintype.card (↥Λ' → S)))) ⊆ Finset.univ.filter fun i =>
        0 ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i ∧
          (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i < δ := fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | rfl
      · exact ⟨by linarith [hmin0], by linarith [hmin0]⟩
      · have := (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀_antitone
          (show j₁ ≤ j₀ by dsimp [j₀, j₁]; simp only [Fin.le_def]; omega)
        exact ⟨by linarith [hmin0], hlt⟩
    have hc : (2 : ℝ) ≤ ((Finset.univ.filter fun i =>
        0 ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i ∧
          (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i < δ).card : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_pair fun h => by
        have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega).symm.trans_le
        (Finset.card_le_card hsub))
    linarith only [hc, hcard0]
  obtain ⟨x_base⟩ := hXconn.nonempty
  have hX_ge1 : (1 : ℝ) ≤ (X.card : ℝ) :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x_base.1, x_base.2⟩)
  have hr_pos : 0 < r := lt_trans hR₀ hr
  obtain ⟨Λ', hΛ'_def⟩ : ∃ Λ' : Finset Λ, Λ' = fattening G X r := ⟨_, rfl⟩
  have hXΛ' : X ⊆ Λ' := hΛ'_def ▸ QuantumSpin.subset_fattening G hr_pos.le
  have hΛ'conn : IsConnectedSubgraph G Λ' := hΛ'_def ▸ connected_fattening G hG hXconn hr_pos.le
  have hΛ'ball : ∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ' :=
    ⟨x_base.1, hXΛ' x_base.2, hΛ'_def ▸ graphBall_subset_fattening G x_base.2 hr⟩
  obtain ⟨hNΛ', hgapΛ'⟩ := hsub_gap Λ' hΛ'conn hΛ'ball
  let hH_univ := Φ.isHermitian_localHamiltonian Finset.univ
  let hH_Λ' := Φ.isHermitian_localHamiltonian Λ'
  let T1 : ℂ := (gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
      localEmbed (hXΛ'.trans (Finset.subset_univ _)) A).trace -
    (gibbsDensityMatrix (Φ.localHamiltonian Λ') β * localEmbed hXΛ' A).trace
  let T2 : ℂ := (gibbsDensityMatrix (Φ.localHamiltonian Λ') β * localEmbed hXΛ' A).trace -
    (groundStateProj hH_Λ' * localEmbed hXΛ' A).trace
  let T3 : ℂ := (groundStateProj hH_Λ' * localEmbed hXΛ' A).trace -
    (groundStateProj hH_univ * localEmbed (hXΛ'.trans (Finset.subset_univ _)) A).trace
  have htri : ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β * localEmbed hXsub A).trace -
      (groundStateProj hH_univ * localEmbed hXsub A).trace‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
    change ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
        localEmbed (hXΛ'.trans (Finset.subset_univ _)) A).trace -
      (groundStateProj hH_univ * localEmbed (hXΛ'.trans (Finset.subset_univ _)) A).trace‖ ≤ _
    rw [show (gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
        localEmbed (hXΛ'.trans (Finset.subset_univ _)) A).trace -
      (groundStateProj hH_univ * localEmbed (hXΛ'.trans (Finset.subset_univ _)) A).trace =
      T1 + T2 + T3 by dsimp [T1, T2, T3]; ring]
    exact (norm_add_le (T1 + T2) T3).trans (add_le_add (norm_add_le T1 T2) le_rfl)
  have hfLI_ge0 := hfLI_mono (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by linarith only [hX_ge1])) (by linarith only [hX_ge1])
  have hT13 : ‖T1‖ + ‖T3‖ ≤
      2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * zeLI r) := by
    have hf_nn : 0 ≤ fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m) := by
      nlinarith only [hCm_ge_fLI, hfLI_ge0, hCm_ge2, show 0 ≤ (X.card : ℝ) ^ m by positivity]
    by_cases hcompl : (Finset.univ \ Λ').Nonempty
    · have hdist : r ≤ setDist G X (Finset.univ \ Λ') := by
        rw [hΛ'_def] at hcompl ⊢
        exact QuantumSpin.le_setDist_sdiff_fattening G ⟨x_base.1, x_base.2⟩ hcompl
      have hze0 := nonneg_of_antitoneOn_tendsto_zero hzeLI_anti hzeLI_tend (hr_pos.le.trans hdist)
      have h1 := hLI_all β hβ Λ' (Finset.subset_univ _) hΛ'conn hΛ'ball X hXΛ' hXconn A
      have h3 : ‖T3‖ ≤ ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) := by
        dsimp [T3]; rw [norm_sub_rev]
        exact localIndistinguishability_groundState G hG Φ
          ⟨hfLI_nonneg, hfLI_mono, hzeLI_anti, hzeLI_tend, hβ₀_nonneg, hLI_all⟩ hδ hsub_gap
          (Finset.subset_univ _) hΛ'conn hΛ'ball hXΛ' hXconn A
      have hstep := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity : 0 ≤ C_m * (1 + (X.card : ℝ) ^ m)))
        (norm_nonneg A)) hze0).trans (mul_le_mul_of_nonneg_left
          (hzeLI_anti (Set.mem_Ici.mpr hr_pos.le) (Set.mem_Ici.mpr (hr_pos.le.trans hdist)) hdist)
          (mul_nonneg (norm_nonneg A) hf_nn))
      linarith only [h1, h3, hstep]
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hcompl
      have hΛ'_eq : Λ' = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hcompl
      have hze_r_nn := nonneg_of_antitoneOn_tendsto_zero hzeLI_anti hzeLI_tend hr_pos.le
      subst hΛ'_eq; dsimp [T1, T3]; rw [sub_self, sub_self, norm_zero, zero_add]; positivity
  have hT2 : ‖T2‖ ≤ 2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
      (C_m * (1 + (1 + Cvol * r ^ D) ^ m) * Real.exp (-δ * β))) := by
    obtain ⟨hmin0, hbins⟩ := hcledos_loc Λ' hΛ'conn hΛ'ball; have hgap0 := hgapΛ' hNΛ'
    let N' : ℕ := Fintype.card (↥Λ' → S)
    let e := (Fintype.equivOfCardEq (Fintype.card_fin N')).symm
    obtain ⟨hZ_ge1, hratio⟩ := z_sub_one_cledos_bound e hH_Λ'.eigenvalues₀
      hH_Λ'.eigenvalues₀_antitone (j₀ := ⟨N' - 1, by omega⟩) rfl hmin0
      (le_trans hgap0 (by rw [hmin0, sub_zero])) hδ hβ_pos
      (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x_base.1, hXΛ' x_base.2⟩)) hbins
    have hZ_eq : (∑ j : Λ' → S, Real.exp (-β * hH_Λ'.eigenvalues j)) =
        ∑ j : Λ' → S, Real.exp (-β * hH_Λ'.eigenvalues₀ (e j)) :=
      Finset.sum_congr rfl fun j _ => by
        rw [← hH_Λ'.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]
    have hpart := norm_gibbsDensity_sub_groundStateProj_le_shifted hH_Λ' hδ hNΛ'
      hgap0 β (localEmbed hXΛ' A)
    simp only [hmin0, sub_zero, hZ_eq] at hpart
    have hT2_raw := hpart.trans (mul_le_mul (norm_localEmbed_le hXΛ' A) hratio
      (div_nonneg (by linarith only [hZ_ge1]) (by linarith only [hZ_ge1])) (norm_nonneg A))
    have hpow_Λ' : 1 + (Λ'.card : ℝ) ^ m ≤
        (1 + (X.card : ℝ) ^ m) * (1 + (1 + Cvol * r ^ D) ^ m) := by
      have h1 : (Λ'.card : ℝ) ^ m ≤ (X.card : ℝ) ^ m * (1 + Cvol * r ^ D) ^ m := by
        rw [hΛ'_def]; exact (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (card_fattening_le G hvol X hr_pos) m).trans_eq (mul_pow _ _ m)
      nlinarith only [h1, show 0 ≤ (X.card : ℝ) ^ m by positivity,
        show 0 ≤ (1 + Cvol * r ^ D) ^ m by positivity]
    have hCm_prod : cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) ≤
        (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
          (C_m * (1 + (1 + Cvol * r ^ D) ^ m)) := by
      have h1 := mul_le_mul hCm_ge_geom hpow_Λ' (by positivity) hCm_pos.le
      have hsum_ge : 1 + (X.card : ℝ) ^ m ≤ fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m) := by
        nlinarith only [hCm_ge_fLI, hfLI_ge0, hCm_ge2, show 0 ≤ (X.card : ℝ) ^ m by positivity]
      have hstep_b := mul_le_mul_of_nonneg_right (by nlinarith only [hsum_ge, hCm_pos] :
        C_m * (1 + (X.card : ℝ) ^ m) ≤ (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * C_m)
        (by positivity : 0 ≤ 1 + (1 + Cvol * r ^ D) ^ m)
      linarith only [h1, hstep_b]
    linarith only [hT2_raw, mul_le_mul_of_nonneg_left hCm_prod
      (by positivity : 0 ≤ 2 * (‖A‖ * Real.exp (-δ * β)))]
  linarith only [htri, hT13, hT2]

private lemma conv_spatial_and_time_bounds {C_LI C₂_LI ξ Cvol δ C_m C_s C_beta C₂ C₃ x β : ℝ}
    {D m : ℕ} (hCLI_nn : 0 ≤ C_LI) (hC₂_LI : C₂_LI ≤ C₂) (h1_C₂ : 1 ≤ C₂) (hξ : 0 < ξ)
    (hδ : 0 < δ) (hCvol_nn : 0 ≤ Cvol) (hCm_pos : 0 < C_m) (hx : 0 ≤ x) (hβ : 0 < β)
    (hC3_1 : C₃ ≤ 1 / (2 * ξ)) (hC3_2 : C₃ ≤ δ / 2)
    (hCs : C_s = C_LI + C_m * (1 + (m.factorial : ℝ)))
    (hCb : C_beta = Real.exp (-1 / ξ) + C_m * (1 + (1 + Cvol) ^ m *
      (((D * m).factorial : ℝ) / δ ^ (D * m) * Real.exp δ))) :
    C_LI * Real.exp (C₂_LI * x) + C_m * (1 + x ^ m) ≤ C_s * Real.exp (C₂ * x) ∧
    Real.exp (-(1 + β / 2) / ξ) + C_m * (1 + (1 + Cvol * (1 + β / 2) ^ D) ^ m) *
      Real.exp (-δ * β) ≤ C_beta * Real.exp (-C₃ * β) := by
  have hxm : x ^ m ≤ (m.factorial : ℝ) * Real.exp (C₂ * x) := by
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp x hx m)
    have hexp_x := Real.exp_le_exp.mpr (le_mul_of_one_le_left hx h1_C₂)
    nlinarith [hfac]
  refine ⟨(by
    have hexp_C2 : Real.exp (C₂_LI * x) ≤ Real.exp (C₂ * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₂_LI hx)
    have hexp_1 : (1 : ℝ) ≤ Real.exp (C₂ * x) := Real.one_le_exp (by positivity)
    gcongr : C_LI * Real.exp (C₂_LI * x) + C_m * (1 + x ^ m) ≤
      C_LI * Real.exp (C₂ * x) + C_m * (Real.exp (C₂ * x) +
        (m.factorial : ℝ) * Real.exp (C₂ * x))).trans_eq (by rw [hCs]; ring), ?_⟩
  have hexp_r : Real.exp (-(1 + β / 2) / ξ) ≤ Real.exp (-1 / ξ) * Real.exp (-C₃ * β) := by
    rw [show -(1 + β / 2) / ξ = -1 / ξ + -(1 / (2 * ξ)) * β by field_simp [hξ.ne']; ring,
      Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hC3_1) hβ.le)) (Real.exp_pos _).le
  have hpow_m : (1 + Cvol * (1 + β / 2) ^ D) ^ m ≤ (1 + Cvol) ^ m * (1 + β / 2) ^ (D * m) := by
    have h1_le : (1 : ℝ) ≤ (1 + β / 2) ^ D := one_le_pow₀ (by linarith)
    have hbase : 1 + Cvol * (1 + β / 2) ^ D ≤ (1 + Cvol) * (1 + β / 2) ^ D := by
      nlinarith only [hCvol_nn, h1_le]
    exact (pow_le_pow_left₀ (by positivity) hbase m).trans_eq (by rw [mul_pow, ← pow_mul])
  have hexp_δ : Real.exp ((δ / 2) * β) * Real.exp (-δ * β) ≤ Real.exp (-C₃ * β) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  let K_r : ℝ := ((D * m).factorial : ℝ) / δ ^ (D * m) * Real.exp δ
  have hrDm_exp : (1 + β / 2) ^ (D * m) ≤ K_r * Real.exp ((δ / 2) * β) := by
    have hfac : (0 : ℝ) < ((D * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (D * m))
    have h1 := Real.pow_div_factorial_le_exp (δ * (1 + β / 2)) (by positivity) (D * m)
    rw [div_le_iff₀ hfac, mul_pow, show δ * (1 + β / 2) = δ + (δ / 2) * β by ring,
      Real.exp_add] at h1
    have hδ_pow : (0 : ℝ) < δ ^ (D * m) := pow_pos hδ _
    have h2 : (1 + β / 2) ^ (D * m) * δ ^ (D * m) ≤
        ((D * m).factorial : ℝ) * Real.exp δ * Real.exp ((δ / 2) * β) := by nlinarith only [h1]
    exact (le_div_iff₀ hδ_pow).mpr h2 |>.trans_eq (by dsimp [K_r]; ring)
  have hpoly_r : 1 + (1 + Cvol * (1 + β / 2) ^ D) ^ m ≤
      (1 + (1 + Cvol) ^ m * K_r) * Real.exp ((δ / 2) * β) := by
    have h1 := (hpow_m.trans (mul_le_mul_of_nonneg_left hrDm_exp (by positivity))).trans_eq
      (by ring : ((1 + Cvol) ^ m * (K_r * Real.exp ((δ / 2) * β))) =
        ((1 + Cvol) ^ m * K_r) * Real.exp ((δ / 2) * β))
    linarith only [Real.one_le_exp (mul_nonneg (half_pos hδ).le hβ.le), h1]
  have hCmK_nn : 0 ≤ C_m * (1 + (1 + Cvol) ^ m * K_r) := by
    have : 0 ≤ K_r := by positivity
    positivity
  have h_Cm_poly : C_m * (1 + (1 + Cvol * (1 + β / 2) ^ D) ^ m) * Real.exp (-δ * β) ≤
      C_m * (1 + (1 + Cvol) ^ m * K_r) * Real.exp (-C₃ * β) :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly_r hCm_pos.le)
      (Real.exp_pos (-δ * β)).le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hexp_δ hCmK_nn)
  exact (add_le_add hexp_r h_Cm_poly).trans_eq (by rw [hCb, add_mul])

/-- **Rapid Ground-State Convergence (`\label{thm:Yarconv}`, Theorem 4.1)**:
for weakly interacting gapped spin systems on finite connected subgraphs `Λ ⋐ ℤ^D`
(`1 ≤ D`, `2 ≤ q`, `1 ≤ R`, `0 < Cint`), there exist `a ∈ (0, 1)` and `C₁, C₂, C₃ > 0`
depending only on `D, q, R, Cint` such that every `WeaklyInteractingSystem D q R Cint a Λ`
has a unique gapped ground state with spectral gap `1 - a`, satisfies `(CONV)` for all `β > 0`
with `fCONV(s) = C₁ exp(C₂ s)` and `zeCONV(β) = exp(-C₃ β)`, and satisfies `(CLEDOS)`. -/
theorem rapid_ground_state_convergence {D q R : ℕ} [Nonempty (Fin q)] {Cint : ℝ}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 0 < Cint) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ (Λ : Finset (Fin D → ℤ)) [Nonempty Λ],
        IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ →
        ∀ (sys : WeaklyInteractingSystem D q R Cint a Λ),
          HasUniqueGappedGroundState (sys.interaction.localHamiltonian Finset.univ)
            (sys.interaction.isHermitian_localHamiltonian Finset.univ) (1 - a) ∧
          HasConvergingGibbsState (latticeInducedGraph Λ)
            (sys.interaction.localHamiltonian Finset.univ)
            (sys.interaction.isHermitian_localHamiltonian Finset.univ)
            (fun s => C₁ * Real.exp (C₂ * s)) (fun β => Real.exp (-C₃ * β)) 0 ∧
          HasControlledLowEnergyDOS (latticeInducedGraph Λ) sys.interaction 1
            ((1 - a) / 2) (3 * Nat.ceil ((q - 1 : ℝ) / Real.log 2)) := by
  obtain ⟨a, ha, τ₀, hτ₀, C_LI, hC_LI, C₂_LI, hC₂_LI, ξ, hξ, hLI_all⟩ :=
    weaklyInteracting_hasUniformExponentialLI hD hq hR hCint
  obtain ⟨Cvol, hCvol, hvol⟩ := latticeInducedGraph_isVolumeGrowthGraph hD
  let δ : ℝ := (1 - a) / 2; have hδ : 0 < δ := half_pos (by linarith [ha.2])
  let m : ℕ := 3 * Nat.ceil ((q - 1 : ℝ) / Real.log 2)
  let C_m : ℝ := max (cledosGeomConst m) (1 - C_LI)
  have hCm_pos : 0 < C_m :=
    by linarith [two_le_cledosGeomConst m, le_max_left (cledosGeomConst m) (1 - C_LI)]
  let C₃ : ℝ := min (1 / (2 * ξ)) (δ / 2)
  have hC₃ : 0 < C₃ := lt_min (by positivity) (half_pos hδ)
  let C_beta : ℝ := Real.exp (-1 / ξ) + C_m * (1 + (1 + Cvol) ^ m *
    (((D * m).factorial : ℝ) / δ ^ (D * m) * Real.exp δ))
  let C_s : ℝ := C_LI + C_m * (1 + (m.factorial : ℝ))
  let C₁ : ℝ := max (2 * C_s * C_beta) (2 * Real.exp (C₃ * τ₀))
  have hC₁ : 0 < C₁ := lt_max_of_lt_left (by positivity)
  let C₂ : ℝ := max C₂_LI 1; have hC₂ : 0 < C₂ := lt_max_of_lt_right zero_lt_one
  refine ⟨a, ha, C₁, hC₁, C₂, hC₂, C₃, hC₃, fun Λ _ hΛ sys =>
    ⟨weaklyInteracting_hasUGGS hq ha sys, ⟨fun _ _ => by positivity,
    fun _ _ _ _ hs => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hC₂.le)) hC₁.le,
    fun _ _ _ _ hβ => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hβ (by linarith)),
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id),
    le_rfl, fun X hXsub hXconn A β hβ_pos => ?_⟩,
    weaklyInteracting_hasCLEDOS (R₀ := 1) hq ha sys⟩⟩
  dsimp only; by_cases hβ_gt : τ₀ < β
  · have hraw := cledos_explicit_conv_bound_of_threshold (latticeInducedGraph Λ) hΛ
      sys.interaction (hvol Λ hΛ) hCvol.le zero_lt_one (by simp [hq])
      (hLI_all Λ hΛ sys) (weaklyInteracting_hasCLEDOS (R₀ := 1) hq ha sys)
      hXsub hXconn A hβ_gt (by linarith : (1 : ℝ) < 1 + β / 2)
    dsimp only at hraw; rw [mul_zero, Real.exp_zero, mul_one] at hraw
    obtain ⟨hs_bound, hze_bound⟩ := conv_spatial_and_time_bounds hC_LI.le (le_max_left C₂_LI 1)
      (le_max_right C₂_LI 1) hξ hδ hCvol.le hCm_pos (Nat.cast_nonneg X.card) hβ_pos
      (min_le_left _ _) (min_le_right _ _) rfl rfl (D := D) (m := m)
    refine (hraw.trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left hs_bound (norm_nonneg A))
      hze_bound (by positivity) (by positivity)) zero_le_two)).trans ?_
    rw [show 2 * (‖A‖ * (C_s * Real.exp (C₂ * (X.card : ℝ))) * (C_beta * Real.exp (-C₃ * β))) =
      ‖A‖ * ((2 * C_s * C_beta) * Real.exp (C₂ * (X.card : ℝ))) * Real.exp (-C₃ * β) by ring]
    gcongr; exact le_max_left _ _
  · push Not at hβ_gt
    have hraw := norm_trace_mul_gibbs_sub_ground_le
      (sys.interaction.isHermitian_localHamiltonian Finset.univ) β (localEmbed hXsub A)
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm (localEmbed hXsub A),
      Matrix.trace_mul_comm (localEmbed hXsub A)] at hraw
    have hexp0 : Real.exp (C₃ * τ₀) * Real.exp (-C₃ * τ₀) = 1 := by
      rw [← Real.exp_add, show C₃ * τ₀ + -C₃ * τ₀ = 0 by ring, Real.exp_zero]
    have h2A : 2 * ‖A‖ = ‖A‖ * ((2 * Real.exp (C₃ * τ₀)) * 1) * Real.exp (-C₃ * τ₀) := by
      calc 2 * ‖A‖ = ‖A‖ * (2 * 1) * 1 := by ring
        _ = ‖A‖ * ((2 * Real.exp (C₃ * τ₀)) * 1) * Real.exp (-C₃ * τ₀) := by rw [← hexp0]; ring
    have hprod : ‖A‖ * ((2 * Real.exp (C₃ * τ₀)) * 1) * Real.exp (-C₃ * τ₀) ≤
        ‖A‖ * (C₁ * Real.exp (C₂ * (X.card : ℝ))) * Real.exp (-C₃ * β) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right _ _)
        (Real.one_le_exp (mul_nonneg hC₂.le (Nat.cast_nonneg _))) zero_le_one (by positivity))
        (norm_nonneg A)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hβ_gt (by linarith)))
        (Real.exp_pos _).le (by positivity)
    exact ((hraw.trans (mul_le_mul_of_nonneg_left
      (norm_localEmbed_le hXsub A) zero_le_two)).trans_eq h2A).trans hprod

end RapidGroundStateConvergence

end Papers.arxiv_2610_25249
