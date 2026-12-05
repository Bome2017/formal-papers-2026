module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Papers.arxiv_2605_02319.FunctionalRisks
public import Papers.arxiv_2605_02319.MaximalLDP

import Mathlib.Topology.Order.Compact

/-!
# Optimal Privacy-Utility Trade-Off Reductions

Domain reductions for optimal privacy-utility trade-offs (PUT) over $\varepsilon$-locally
differentially private channels to Blackwell-maximal channels $\max(\mathcal{Q}_{X, \varepsilon})$,
$G$-invariant maximal channels $\max^G(\mathcal{Q}_{X, \varepsilon})$, and the finite-dimensional
maximal LDP polytope $\mathcal{S}_{X, \varepsilon}$, together with polytope attainment for
optimal Bayesian and minimax statistical decision risks for `arXiv:2605.02319v2`, proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.02319».maxLDPChannels_subset_epsLDPChannels`,
  `Papers.«arxiv-2605.02319».maxLDPChannels_nonempty`:
  basic containment and nonemptiness of Blackwell-maximal $\varepsilon$-LDP channels.
- `Papers.«arxiv-2605.02319».sInf_epsLDPChannels_eq_sInf_maxLDPChannels`,
  `Papers.«arxiv-2605.02319».exists_gInvMaxLDPChannels_le`,
  `Papers.«arxiv-2605.02319».sInf_epsLDPChannels_eq_sInf_gInvMaxLDPChannels`:
  reduction of $\inf_{Q \in \mathcal{Q}_{X, \varepsilon}} R^*(Q)$ to
  $\max(\mathcal{Q}_{X, \varepsilon})$ under DPI and further to
  $\max^G(\mathcal{Q}_{X, \varepsilon})$ under $G$-invariance and DS-QCVX.
- `Papers.«arxiv-2605.02319».sInf_epsLDPChannels_eq_iInf_maxLDPPolytope`,
  `Papers.«arxiv-2605.02319».DecisionScenario.exists_maxLDPPolytope_eq_putBayes`,
  `Papers.«arxiv-2605.02319».DecisionScenario.exists_maxLDPPolytope_eq_putMinimax`:
  reduction to the finite-dimensional polytope $\mathcal{S}_{X, \varepsilon}$ and attainment for
  optimal Bayesian and minimax decision risks.
- `Papers.«arxiv-2605.02319».nonvacuity_putReductions`:
  unconditional non-degenerate joint-hypothesis witness on `Fin 3` with `Equiv.Perm (Fin 3)`
  symmetry and $\varepsilon = 1$.

## Source correspondence

From `2611_main_single.tex` (`arXiv:2605.02319v2`):

- Theorem 4 (`\label{thm:opt_PUT_red}`, `\label{eq:suff_max}`, `\label{eq:suff_G_inv_max}`) and
  Appendix A-B (`\label{sec:pf_opt_PUT_red}`): `sInf_epsLDPChannels_eq_sInf_maxLDPChannels`,
  `exists_gInvMaxLDPChannels_le`, `sInf_epsLDPChannels_eq_sInf_gInvMaxLDPChannels`.
- Section III-B (`\label{eq:red_poly}`): `sInf_epsLDPChannels_eq_iInf_maxLDPPolytope`,
  `DecisionScenario.exists_maxLDPPolytope_eq_putBayes`,
  `DecisionScenario.exists_maxLDPPolytope_eq_putMinimax`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

universe u

/-! ### 1. Reduction of optimal PUT to maximal and $G$-invariant maximal LDP channels
(Theorem 4 & Appendix A-B) -/

/-- Every Blackwell-maximal $\varepsilon$-LDP channel belongs to `epsLDPChannels X ε`. -/
theorem maxLDPChannels_subset_epsLDPChannels {X : Type u} (ε : ℝ) :
    maxLDPChannels X ε ⊆ epsLDPChannels X ε :=
  fun _ hQ ↦ (isMaximalIn_iff.mp (mem_maxLDPChannels_iff.mp hQ)).1

/-- On a nonempty finite input alphabet $X$ with $\varepsilon \ge 0$, the set
`maxLDPChannels X ε` of Blackwell-maximal $\varepsilon$-LDP channels is nonempty. -/
theorem maxLDPChannels_nonempty {X : Type u} [Finite X] [Nonempty X] {ε : ℝ} (hε : 0 ≤ ε) :
    (maxLDPChannels X ε).Nonempty := by
  obtain ⟨Q₀, hQ₀⟩ := epsLDPChannels_nonempty (X := X) ε hε
  obtain ⟨Qtilde, hQt, _⟩ := exists_maxLDPChannels_blackwellDom hε hQ₀
  exact ⟨Qtilde, hQt⟩

/-- If $R^* : \mathcal{P}(X \to *) \to \mathbb{R}$ satisfies the data-processing inequality on a
nonempty finite input alphabet $X$ with $\varepsilon \ge 0$, its infimum over all $\varepsilon$-LDP
channels equals its infimum over Blackwell-maximal $\varepsilon$-LDP channels. -/
theorem sInf_epsLDPChannels_eq_sInf_maxLDPChannels {X : Type u} [Finite X] [Nonempty X]
    {ε : ℝ} (hε : 0 ≤ ε) {Rstar : FiniteChannel X → ℝ} (hdpi : SatisfiesDPI Rstar) :
    sInf (Rstar '' epsLDPChannels X ε) = sInf (Rstar '' maxLDPChannels X ε) := by
  refine le_antisymm ?_ ?_
  · exact csInf_le_csInf (hdpi.bddBelow _) ((maxLDPChannels_nonempty hε).image Rstar)
      (Set.image_mono (maxLDPChannels_subset_epsLDPChannels ε))
  · refine le_csInf ((epsLDPChannels_nonempty ε hε).image Rstar) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨Qtilde, hQt, hdom⟩ := exists_maxLDPChannels_blackwellDom hε hQ
    exact (csInf_le (hdpi.bddBelow _) ⟨Qtilde, hQt, rfl⟩).trans
      (satisfiesDPI_iff.mp hdpi Q Qtilde hdom)

private lemma permVec_mem_ldpCone {G : Type*} {X : Type u} [Group G] [MulAction G X] {ε : ℝ}
    {v : X → ℝ} (hv : v ∈ ldpCone X ε) (g : G) :
    (fun x ↦ v (g⁻¹ • x)) ∈ ldpCone X ε := by
  obtain ⟨hnn, hdiff⟩ := mem_ldpCone_iff.mp hv
  exact mem_ldpCone_iff.mpr ⟨fun x ↦ hnn (g⁻¹ • x), fun x x' ↦ hdiff (g⁻¹ • x) (g⁻¹ • x')⟩

private lemma isExtremalRayGen_ldpCone_permVec {G : Type*} {X : Type u} [Group G] [MulAction G X]
    {ε : ℝ} {v : X → ℝ} (hv_face : (ℝ ∙₊ v).IsFaceOf (ldpCone X ε)) (g : G) :
    (ℝ ∙₊ (fun x ↦ v (g⁻¹ • x))).IsFaceOf (ldpCone X ε) := by
  let v' : X → ℝ := fun x ↦ v (g⁻¹ • x)
  have hv_mem : v ∈ ldpCone X ε := hv_face.le (PointedCone.subset_hull (Set.mem_singleton v))
  have hv'_mem : v' ∈ ldpCone X ε := permVec_mem_ldpCone hv_mem g
  refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv'_mem), ?_⟩
  intro x w a hx hw ha hsum
  obtain ⟨c, hc_nn, hc_eq⟩ := PointedCone.mem_hull_singleton.mp hsum
  have hx' : (fun z ↦ x (g • z)) ∈ ldpCone X ε := by
    simpa [inv_inv] using permVec_mem_ldpCone hx g⁻¹
  have hw' : (fun z ↦ w (g • z)) ∈ ldpCone X ε := by
    simpa [inv_inv] using permVec_mem_ldpCone hw g⁻¹
  have hsum' : a • (fun z ↦ x (g • z)) + (fun z ↦ w (g • z)) ∈ (ℝ ∙₊ v) :=
    PointedCone.mem_hull_singleton.mpr ⟨c, hc_nn, funext fun z ↦ by
      simpa [v', inv_smul_smul] using congrFun hc_eq (g • z)⟩
  obtain ⟨r, hr_nn, hr_eq⟩ :=
    PointedCone.mem_hull_singleton.mp (hv_face.mem_of_smul_add_mem hx' hw' ha hsum')
  exact PointedCone.mem_hull_singleton.mpr ⟨r, hr_nn, funext fun z ↦ by
    simpa [v', smul_inv_smul] using congrFun hr_eq (g⁻¹ • z)⟩

/-- Group-averaging lemma: for any Blackwell-maximal $\varepsilon$-LDP channel $Q$, its uniform
group direct sum $\tilde{Q} = \bigoplus_{g \in G} \frac{1}{|G|} (g \circ Q)$ lies in
`gInvMaxLDPChannels G X ε` and satisfies $R^*(\tilde{Q}) \le R^*(Q)$ whenever $R^*$ is
$G$-invariant and satisfies direct-sum quasi-convexity. -/
theorem exists_gInvMaxLDPChannels_le {G : Type*} {X : Type u} [Group G] [Finite G]
    [MulAction G X] [Finite X] [Nonempty X] {ε : ℝ} (hε : 0 ≤ ε)
    {Rstar : FiniteChannel X → ℝ} (hginv : IsGInvariantMap G Rstar) (hdsq : SatisfiesDSQCVX Rstar)
    {Q : FiniteChannel X} (hQ : Q ∈ maxLDPChannels X ε) :
    ∃ Qtilde ∈ gInvMaxLDPChannels G X ε, Rstar Qtilde ≤ Rstar Q := by
  cases nonempty_fintype G
  obtain ⟨hQ_ldp, hQ_ext⟩ := (mem_maxLDPChannels_iff_isExtremalRayGen hε Q).mp hQ
  let G_u : Type u := ULift.{u} (Fin (Fintype.card G))
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have hcard_pos_r : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr hcard_pos
  have : Nonempty G_u := ⟨ULift.up ⟨0, hcard_pos⟩⟩
  let eG : G ≃ G_u := (Fintype.equivFin G).trans Equiv.ulift.symm
  let p : G_u → ℝ := fun _ ↦ 1 / (Fintype.card G : ℝ)
  have hp_nn : ∀ i : G_u, 0 ≤ p i := fun _ ↦ div_nonneg zero_le_one hcard_pos_r.le
  have hp_sum : ∑ i : G_u, p i = 1 := by
    simp [p, G_u, Fintype.card_ulift, hcard_pos_r.ne']
  let σ₀ : GroupActionOn G Q.Out := GroupActionOn.trivial G Q.Out
  let Qfam : G_u → FiniteChannel X := fun i ↦ Q.act σ₀ (eG.symm i)
  let σ_tilde : GroupActionOn G (FiniteChannel.directSum p hp_nn hp_sum Qfam).Out :=
    { act := fun h z ↦ ⟨eG (h * eG.symm z.1), z.2⟩
      one_act := fun ⟨i, y⟩ ↦ Sigma.ext (by simp) (by rfl)
      mul_act := fun g h ⟨i, y⟩ ↦ Sigma.ext (by simp [mul_assoc]) (by rfl) }
  let Qtilde : FiniteChannel X := FiniteChannel.directSum p hp_nn hp_sum Qfam
  have hQt_ginv : Qtilde.IsGInvariant G := by
    refine FiniteChannel.isGInvariant_iff.mpr ⟨σ_tilde,
      FiniteChannel.isGInvariantWRT_iff.mpr fun h ↦ ?_⟩
    ext z x
    rw [actMatrix_apply]
    rcases z with ⟨i, y⟩
    have hact : σ_tilde.act h⁻¹ ⟨i, y⟩ = ⟨eG (h⁻¹ * eG.symm i), y⟩ := rfl
    change Qtilde.matrix (σ_tilde.act h⁻¹ ⟨i, y⟩) (h⁻¹ • x) = Qtilde.matrix ⟨i, y⟩ x
    rw [hact]
    dsimp only [Qtilde]
    rw [FiniteChannel.directSum_matrix_apply, FiniteChannel.directSum_matrix_apply]
    dsimp only [Qfam]
    let y' : Q.Out := y
    have h1 : (Q.act σ₀ (eG.symm (eG (h⁻¹ * eG.symm i)))).matrix y' (h⁻¹ • x) =
        Q.matrix y' ((eG.symm (eG (h⁻¹ * eG.symm i)))⁻¹ • (h⁻¹ • x)) := by
      rw [FiniteChannel.act_matrix, actMatrix_apply, GroupActionOn.trivial_act]
    have h2 : (Q.act σ₀ (eG.symm i)).matrix y' x = Q.matrix y' ((eG.symm i)⁻¹ • x) := by
      rw [FiniteChannel.act_matrix, actMatrix_apply, GroupActionOn.trivial_act]
    change p (eG (h⁻¹ * eG.symm i)) *
        (Q.act σ₀ (eG.symm (eG (h⁻¹ * eG.symm i)))).matrix y' (h⁻¹ • x) =
      p i * (Q.act σ₀ (eG.symm i)).matrix y' x
    rw [h1, h2]
    simp only [Equiv.symm_apply_apply, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul, p]
  have hQt_ldp : Qtilde.IsEpsLDP ε := by
    rw [isEpsLDP_iff_rows_mem_ldpCone]
    rintro ⟨i, y⟩
    have hz_row : Qtilde.matrix ⟨i, y⟩ = p i • (Qfam i).matrix y :=
      funext fun x ↦ FiniteChannel.directSum_matrix_apply p hp_nn hp_sum Qfam ⟨i, y⟩ x
    rw [hz_row]
    exact (ldpCone X ε).smul_mem (hp_nn i)
      ((isEpsLDP_iff_rows_mem_ldpCone (Qfam i)).mp (hQ_ldp.act σ₀ (eG.symm i)) y)
  have hQt_max : Qtilde ∈ maxLDPChannels X ε := by
    rw [mem_maxLDPChannels_iff_isExtremalRayGen hε]
    refine ⟨hQt_ldp, ?_⟩
    rintro ⟨i, y⟩ hz_ne
    have hp_pos : 0 < p i := div_pos one_pos hcard_pos_r
    let y' : Q.Out := y
    have hz_row : Qtilde.matrix ⟨i, y⟩ = p i • fun x ↦ Q.matrix y' ((eG.symm i)⁻¹ • x) := by
      ext x
      dsimp only [Qtilde]
      rw [FiniteChannel.directSum_matrix_apply]
      dsimp only [Qfam]
      change p i * (Q.act σ₀ (eG.symm i)).matrix y' x = _
      rw [FiniteChannel.act_matrix, actMatrix_apply, GroupActionOn.trivial_act]
      rfl
    have hQy_ne : Q.matrix y' ≠ 0 := fun h0 ↦ hz_ne <| by
      rw [hz_row]
      ext x
      simp [congrFun h0 ((eG.symm i)⁻¹ • x)]
    rw [hz_row, ray_smul_eq_ray hp_pos]
    exact isExtremalRayGen_ldpCone_permVec (hQ_ext y' hQy_ne) (eG.symm i)
  have hQt_le : Rstar Qtilde ≤ Rstar Q := by
    calc Rstar Qtilde
        ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : G_u ↦ Rstar (Qfam i)) :=
          satisfiesDSQCVX_iff.mp hdsq p hp_nn hp_sum Qfam
      _ = Finset.univ.sup' Finset.univ_nonempty (fun _ : G_u ↦ Rstar Q) :=
          Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦
            isGInvariantMap_iff.mp hginv Q σ₀ (eG.symm i)
      _ = Rstar Q := Finset.sup'_const Finset.univ_nonempty (Rstar Q)
  exact ⟨Qtilde, mem_gInvMaxLDPChannels_iff.mpr ⟨hQt_max,
    mem_gInvLDPChannels_iff.mpr ⟨mem_epsLDPChannels_iff.mpr hQt_ldp, hQt_ginv⟩⟩, hQt_le⟩

/-- If $R^* : \mathcal{P}(X \to *) \to \mathbb{R}$ satisfies the data-processing inequality,
$G$-invariance for a finite group $G$ acting on a nonempty finite alphabet $X$, and direct-sum
quasi-convexity, its infimum over $\mathcal{Q}_{X, \varepsilon}$ ($\varepsilon \ge 0$) equals its
infimum over $G$-invariant Blackwell-maximal $\varepsilon$-LDP channels. -/
theorem sInf_epsLDPChannels_eq_sInf_gInvMaxLDPChannels {G : Type*} {X : Type u}
    [Group G] [Finite G] [MulAction G X] [Finite X] [Nonempty X] {ε : ℝ} (hε : 0 ≤ ε)
    {Rstar : FiniteChannel X → ℝ} (hdpi : SatisfiesDPI Rstar)
    (hginv : IsGInvariantMap G Rstar) (hdsq : SatisfiesDSQCVX Rstar) :
    sInf (Rstar '' epsLDPChannels X ε) = sInf (Rstar '' gInvMaxLDPChannels G X ε) := by
  rw [sInf_epsLDPChannels_eq_sInf_maxLDPChannels hε hdpi]
  obtain ⟨Q₀, hQ₀⟩ := maxLDPChannels_nonempty (X := X) hε
  obtain ⟨Qt₀, hQt₀, _⟩ := exists_gInvMaxLDPChannels_le hε hginv hdsq hQ₀
  have hne : (gInvMaxLDPChannels G X ε).Nonempty := ⟨Qt₀, hQt₀⟩
  refine le_antisymm ?_ ?_
  · exact csInf_le_csInf (hdpi.bddBelow _) (hne.image Rstar)
      (Set.image_mono fun _ h ↦ (mem_gInvMaxLDPChannels_iff.mp h).1)
  · refine le_csInf ((maxLDPChannels_nonempty hε).image Rstar) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨Qtilde, hQt, hle⟩ := exists_gInvMaxLDPChannels_le hε hginv hdsq hQ
    exact (csInf_le (hdpi.bddBelow _) ⟨Qtilde, hQt, rfl⟩).trans hle

/-! ### 2. Polytope reduction and attainment on $\mathcal{S}_{X, \varepsilon}$
(Section III-B (`\label{eq:red_poly}`)) -/

/-- For $\varepsilon > 0$ on a nontrivial finite alphabet $X$, minimizing any functional $R^*$
satisfying the data-processing inequality over $\mathcal{Q}_{X, \varepsilon}$ reduces to the
maximal $\varepsilon$-LDP polytope $\mathcal{S}_{X, \varepsilon}$. -/
theorem sInf_epsLDPChannels_eq_iInf_maxLDPPolytope {X : Type u} [Fintype X] [Nontrivial X]
    {ε : ℝ} (hε : 0 < ε) {Rstar : FiniteChannel X → ℝ} (hdpi : SatisfiesDPI Rstar) :
    sInf (Rstar '' epsLDPChannels X ε) =
      ⨅ c : MaxLDPPolytope X ε, Rstar (extremalLDPChannel hε.le c) := by
  rw [sInf_epsLDPChannels_eq_sInf_maxLDPChannels hε.le hdpi]
  have := MaxLDPPolytope.nonempty (X := X) hε.le
  have hbdd : BddBelow (Set.range fun c : MaxLDPPolytope X ε ↦
      Rstar (extremalLDPChannel hε.le c)) := by
    obtain ⟨b, hb⟩ := hdpi.bddBelow (maxLDPChannels X ε)
    refine ⟨b, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact hb ⟨_, extremalLDPChannel_mem_maxLDPChannels hε c, rfl⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun c ↦
      csInf_le (hdpi.bddBelow _) ⟨_, extremalLDPChannel_mem_maxLDPChannels hε c, rfl⟩
  · refine le_csInf ((maxLDPChannels_nonempty hε.le).image Rstar) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨c, hc, _⟩ := existsUnique_maxLDPPolytope_blackwellEquiv hε hQ
    rw [hdpi.eq_of_blackwellEquiv hc]
    exact ciInf_le hbdd c

private lemma continuous_sum_aux {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_maxLDPPolytope_eq_sInf_of_lipschitz {X : Type u} [Fintype X] [Nontrivial X]
    {ε : ℝ} (hε : 0 < ε) {Rstar : FiniteChannel X → ℝ} (hdpi : SatisfiesDPI Rstar) {L : ℝ}
    (hlip : ∀ c₁ c₂ : MaxLDPPolytope X ε,
      |Rstar (extremalLDPChannel hε.le c₁) - Rstar (extremalLDPChannel hε.le c₂)| ≤
        L * ∑ x : X, ∑ y : ProperSubset X,
          |(extremalLDPChannel hε.le c₁).matrix y x -
            (extremalLDPChannel hε.le c₂).matrix y x|) :
    ∃ c : MaxLDPPolytope X ε,
      Rstar (extremalLDPChannel hε.le c) = sInf (Rstar '' epsLDPChannels X ε) ∧
        extremalLDPChannel hε.le c ∈ epsLDPChannels X ε := by
  have : CompactSpace (MaxLDPPolytope X ε) :=
    isCompact_iff_compactSpace.mp (isCompact_maxLDPPolytopeSet hε.le)
  have : Nonempty (MaxLDPPolytope X ε) := MaxLDPPolytope.nonempty hε.le
  let f : MaxLDPPolytope X ε → ℝ := fun c ↦ Rstar (extremalLDPChannel hε.le c)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro c₀
    let D : MaxLDPPolytope X ε → ℝ := fun c ↦
      L * ∑ x : X, ∑ y : ProperSubset X,
        |c.1 y * staircaseMatrix X ε y x - c₀.1 y * staircaseMatrix X ε y x|
    have hD_cont : Continuous D :=
      continuous_const.mul <| continuous_sum_aux Finset.univ _ fun x _ ↦
        continuous_sum_aux Finset.univ _ fun y _ ↦
          ((((continuous_apply y).comp continuous_subtype_val).mul continuous_const).sub
            continuous_const).abs
    have hD0 : D c₀ = 0 := by simp [D]
    have hconst : Filter.Tendsto (fun _ : MaxLDPPolytope X ε ↦ f c₀) (nhds c₀) (nhds (f c₀)) :=
      tendsto_const_nhds
    have hlo : Filter.Tendsto (fun c ↦ f c₀ - D c) (nhds c₀) (nhds (f c₀)) := by
      simpa [hD0] using hconst.sub hD_cont.continuousAt
    have hhi : Filter.Tendsto (fun c ↦ f c₀ + D c) (nhds c₀) (nhds (f c₀)) := by
      simpa [hD0] using hconst.add hD_cont.continuousAt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun c ↦ ?_) (fun c ↦ ?_)
    · have hb := (abs_sub_le_iff.mp (hlip c c₀)).2
      dsimp only [f, D] at hb ⊢
      simp only [extremalLDPChannel_matrix_apply] at hb
      linarith
    · have hb := (abs_sub_le_iff.mp (hlip c c₀)).1
      dsimp only [f, D] at hb ⊢
      simp only [extremalLDPChannel_matrix_apply] at hb
      linarith
  obtain ⟨c, _, hc_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hfc : f c = ⨅ c' : MaxLDPPolytope X ε, f c' := by
    have hbdd : BddBelow (Set.range f) :=
      ⟨f c, by rintro _ ⟨c', rfl⟩; exact hc_min (Set.mem_univ _)⟩
    exact le_antisymm (le_ciInf fun c' ↦ hc_min (Set.mem_univ c')) (ciInf_le hbdd c)
  exact ⟨c, hfc.trans (sInf_epsLDPChannels_eq_iInf_maxLDPPolytope hε hdpi).symm,
    maxLDPChannels_subset_epsLDPChannels ε (extremalLDPChannel_mem_maxLDPChannels hε c)⟩

private lemma isChannelMatrix_extremalMat {X : Type u} [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (c : MaxLDPPolytope X ε) :
    IsChannelMatrix (Matrix.of fun (y : ProperSubset X) (x : X) ↦
      c.1 y * staircaseMatrix X ε y x) :=
  (extremalLDPChannel hε c).isChannelMatrix

private lemma ofMatrix_extremalMat_eq {X : Type u} [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (c : MaxLDPPolytope X ε) :
    FiniteChannel.ofMatrix
      (Matrix.of fun (y : ProperSubset X) (x : X) ↦ c.1 y * staircaseMatrix X ε y x)
      (isChannelMatrix_extremalMat hε c) = extremalLDPChannel hε c := by rfl

/-- On a nontrivial finite alphabet $X$ with $\varepsilon > 0$, the optimal Bayesian privacy-utility
trade-off `S.putBayes ε prior` is attained on `MaxLDPPolytope X ε` by an extremal $\varepsilon$-LDP
channel `extremalLDPChannel hε.le c`. -/
theorem DecisionScenario.exists_maxLDPPolytope_eq_putBayes
    {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [Nontrivial X] [MeasurableSpace A] [Nonempty A]
    (S : DecisionScenario Θ X A) (prior : MeasureTheory.Measure Θ)
    [MeasureTheory.IsProbabilityMeasure prior] {ε : ℝ} (hε : 0 < ε) :
    ∃ c : MaxLDPPolytope X ε,
      S.optBayesRisk prior (extremalLDPChannel hε.le c) = S.putBayes ε prior ∧
        S.IsOptimalBayesLDPChannel ε prior (extremalLDPChannel hε.le c) := by
  obtain ⟨c, hc_eq, hldp⟩ :=
    exists_maxLDPPolytope_eq_sInf_of_lipschitz hε (S.optBayesRisk_satisfiesDPI prior) fun c₁ c₂ ↦ by
      have h := S.abs_optBayesRisk_sub_le prior
        (isChannelMatrix_extremalMat hε.le c₁) (isChannelMatrix_extremalMat hε.le c₂)
      rw [ofMatrix_extremalMat_eq hε.le c₁, ofMatrix_extremalMat_eq hε.le c₂] at h
      simp only [Matrix.of_apply] at h
      simpa only [extremalLDPChannel_matrix_apply] using h
  rw [← S.putBayes_apply ε prior] at hc_eq
  exact ⟨c, hc_eq, S.isOptimalBayesLDPChannel_iff.mpr ⟨hldp, hc_eq⟩⟩

/-- On a nontrivial finite alphabet $X$ with $\varepsilon > 0$ and nonempty parameter and action
spaces, the optimal minimax privacy-utility trade-off `S.putMinimax ε` is attained on
`MaxLDPPolytope X ε` by an extremal $\varepsilon$-LDP channel `extremalLDPChannel hε.le c`. -/
theorem DecisionScenario.exists_maxLDPPolytope_eq_putMinimax
    {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [Nontrivial X] [MeasurableSpace A]
    [Nonempty Θ] [Nonempty A]
    (S : DecisionScenario Θ X A) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : MaxLDPPolytope X ε,
      S.optMinimaxRisk (extremalLDPChannel hε.le c) = S.putMinimax ε ∧
        S.IsOptimalMinimaxLDPChannel ε (extremalLDPChannel hε.le c) := by
  obtain ⟨c, hc_eq, hldp⟩ :=
    exists_maxLDPPolytope_eq_sInf_of_lipschitz hε S.optMinimaxRisk_satisfiesDPI fun c₁ c₂ ↦ by
      have h := S.abs_optMinimaxRisk_sub_le
        (isChannelMatrix_extremalMat hε.le c₁) (isChannelMatrix_extremalMat hε.le c₂)
      rw [ofMatrix_extremalMat_eq hε.le c₁, ofMatrix_extremalMat_eq hε.le c₂] at h
      simp only [Matrix.of_apply] at h
      simpa only [extremalLDPChannel_matrix_apply] using h
  rw [← S.putMinimax_apply ε] at hc_eq
  exact ⟨c, hc_eq, S.isOptimalMinimaxLDPChannel_iff.mpr ⟨hldp, hc_eq⟩⟩

/-! ### 3. Concrete non-degenerate witness on `Fin 3` with `Equiv.Perm (Fin 3)` symmetry -/

/-- Unconditional non-degenerate joint-hypothesis witness on $X = \Theta = \mathcal{A} =
\mathrm{Fin}\ 3$, $G = \mathrm{Sym}(\mathrm{Fin}\ 3)$, and $\varepsilon = 1$ for the PUT domain
reductions and polytope attainment theorems. -/
theorem nonvacuity_putReductions :
    ∃ (S : DecisionScenario (Fin 3) (Fin 3) (Fin 3)) (prior : Measure (Fin 3))
      (_ : IsProbabilityMeasure prior),
      S.model 0 0 ≠ S.model 0 1 ∧ S.loss 0 0 ≠ S.loss 0 1 ∧
      S.IsGInvariant (Equiv.Perm (Fin 3)) ∧
      IsGInvariantPrior (Equiv.Perm (Fin 3)) prior ∧
      sInf (S.optBayesRisk prior '' epsLDPChannels (Fin 3) 1) =
        sInf (S.optBayesRisk prior '' maxLDPChannels (Fin 3) 1) ∧
      sInf (S.optBayesRisk prior '' epsLDPChannels (Fin 3) 1) =
        sInf (S.optBayesRisk prior '' gInvMaxLDPChannels (Equiv.Perm (Fin 3)) (Fin 3) 1) ∧
      sInf (S.optBayesRisk prior '' epsLDPChannels (Fin 3) 1) =
        (⨅ c : MaxLDPPolytope (Fin 3) 1,
          S.optBayesRisk prior (extremalLDPChannel zero_le_one c)) ∧
      sInf (S.optMinimaxRisk '' epsLDPChannels (Fin 3) 1) =
        sInf (S.optMinimaxRisk '' maxLDPChannels (Fin 3) 1) ∧
      sInf (S.optMinimaxRisk '' epsLDPChannels (Fin 3) 1) =
        sInf (S.optMinimaxRisk '' gInvMaxLDPChannels (Equiv.Perm (Fin 3)) (Fin 3) 1) ∧
      sInf (S.optMinimaxRisk '' epsLDPChannels (Fin 3) 1) =
        (⨅ c : MaxLDPPolytope (Fin 3) 1,
          S.optMinimaxRisk (extremalLDPChannel zero_le_one c)) ∧
      (∃ cB : MaxLDPPolytope (Fin 3) 1,
        S.optBayesRisk prior (extremalLDPChannel zero_le_one cB) = S.putBayes 1 prior ∧
          S.IsOptimalBayesLDPChannel 1 prior (extremalLDPChannel zero_le_one cB)) ∧
      (∃ cM : MaxLDPPolytope (Fin 3) 1,
        S.optMinimaxRisk (extremalLDPChannel zero_le_one cM) = S.putMinimax 1 ∧
          S.IsOptimalMinimaxLDPChannel 1 (extremalLDPChannel zero_le_one cM)) := by
  let S : DecisionScenario (Fin 3) (Fin 3) (Fin 3) :=
    { model := fun θ x ↦ if x = θ then 1 else 0
      model_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
      model_sum := fun θ ↦ by simp
      model_measurable := fun _ ↦ Measurable.of_discrete
      loss := fun θ a ↦ if θ = a then 0 else 1
      loss_measurable := Measurable.of_discrete
      loss_bdd := ⟨1, fun _ _ ↦ by split_ifs <;> norm_num⟩ }
  let prior : Measure (Fin 3) := ((3 : ENNReal)⁻¹) • Measure.count
  have hprob : IsProbabilityMeasure prior := ⟨by
    simp only [prior, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hS_inv : S.IsGInvariant (Equiv.Perm (Fin 3)) :=
    DecisionScenario.isGInvariant_iff.mpr
      ⟨fun g θ x ↦ by simp [S, Equiv.Perm.smul_def, g.injective.eq_iff],
       fun g θ a ↦ by simp [S, Equiv.Perm.smul_def, g.injective.eq_iff]⟩
  have hpr_inv : IsGInvariantPrior (Equiv.Perm (Fin 3)) prior :=
    isGInvariantPrior_iff.mpr fun g B _ ↦ by
      simp only [prior, smul_apply, smul_eq_mul,
        Measure.count_injective_image (MulAction.injective g)]
  have : MeasurableConstSMul (Equiv.Perm (Fin 3)) (Fin 3) := ⟨fun _ ↦ Measurable.of_discrete⟩
  exact ⟨S, prior, hprob, by norm_num [S], by norm_num [S], hS_inv, hpr_inv,
    sInf_epsLDPChannels_eq_sInf_maxLDPChannels zero_le_one (S.optBayesRisk_satisfiesDPI prior),
    sInf_epsLDPChannels_eq_sInf_gInvMaxLDPChannels zero_le_one
      (S.optBayesRisk_satisfiesDPI prior) (S.optBayesRisk_isGInvariantMap hS_inv hpr_inv)
      (S.optBayesRisk_satisfiesDSQCVX prior),
    sInf_epsLDPChannels_eq_iInf_maxLDPPolytope zero_lt_one (S.optBayesRisk_satisfiesDPI prior),
    sInf_epsLDPChannels_eq_sInf_maxLDPChannels zero_le_one S.optMinimaxRisk_satisfiesDPI,
    sInf_epsLDPChannels_eq_sInf_gInvMaxLDPChannels zero_le_one S.optMinimaxRisk_satisfiesDPI
      (S.optMinimaxRisk_isGInvariantMap hS_inv) S.optMinimaxRisk_satisfiesDSQCVX,
    sInf_epsLDPChannels_eq_iInf_maxLDPPolytope zero_lt_one S.optMinimaxRisk_satisfiesDPI,
    S.exists_maxLDPPolytope_eq_putBayes prior zero_lt_one,
    S.exists_maxLDPPolytope_eq_putMinimax zero_lt_one⟩

end Papers.arxiv_2605_02319

end
