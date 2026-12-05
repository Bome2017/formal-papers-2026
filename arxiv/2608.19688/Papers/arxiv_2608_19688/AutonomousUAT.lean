module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.HamiltonianSplittingApprox
public import Papers.arxiv_2608_19688.LieTrotterSplitting
public import Papers.arxiv_2608_19688.NeuralBlockDensity

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Universal Approximation Theorems for Autonomous GFHNNs

Formalization of the Section 3.3 approximation chain for autonomous time-`T` Lagrange-d'Alembert
maps `φ ∈ LagrangeDAlembertMapSet n r` on `PhaseSpace n`:
1. Proposition 3.1: compact-set $C^r(K)$ approximation by Lie-Trotter splitting
   (`exists_crNormOn_lieTrotter_sub_lt_of_mem_lagrangeDAlembertMapSet`).
2. Proposition 3.2: compact-set $C^r(K)$ approximation by finite compositions of explicit
   $C^{r+1}$ Lagrange-d'Alembert-Euler maps (`LdeMapSet n (r + 1)`), proven strictly under
   standard Lean axioms via smooth spatial cutoff localization and autonomous Hamiltonian
   splitting (`exists_ldeMapSet_chainComp_sub_lt_of_mem_lagrangeDAlembertMapSet`).
3. Proposition 3.3: compact-set $C^r(K)$ density of neural LDE blocks `NeuralLdeMapSet n r σ` in
   `LdeMapSet n r` (`exists_neuralLde_crNormOn_sub_lt`).
4. Theorem 3.4: universal approximation theorem for Generalized Forced Hamiltonian Neural
   Networks (GFHNNs) under both `ActivationClass (r + 1)` (`exists_gfhnn_crNormOn_sub_lt`) and
   `ActivationClass (r + 2)` (`exists_gfhnn_crNormOn_sub_lt_of_activation_succ`), concrete
   `Real.tanh` specialization (`exists_gfhnn_tanh_crNormOn_sub_lt`), and mean squared training
   loss bounds (`exists_gfhnn_loss_lt`, `exists_gfhnn_tanh_loss_lt`).

## Main declarations

- **Lie-Trotter approximation (Prop. 3.1)**:
  `exists_crNormOn_lieTrotter_sub_lt_of_mem_lagrangeDAlembertMapSet`.
- **Explicit LDE approximation (Prop. 3.2)**:
  `exists_ldeMapSet_chainComp_sub_lt_of_mem_lagrangeDAlembertMapSet`.
- **Neural LDE single-block density (Prop. 3.3)**: `exists_neuralLde_crNormOn_sub_lt`.
- **GFHNN universal approximation (Thm. 3.4)**: `exists_gfhnn_crNormOn_sub_lt`,
  `exists_gfhnn_crNormOn_sub_lt_of_activation_succ`, `exists_gfhnn_tanh_crNormOn_sub_lt`,
  `exists_gfhnn_loss_lt`, `exists_gfhnn_tanh_loss_lt`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- Proposition 3.1 (`\label{thm:Proposition on approximating phi by Lie-Trotter}`, `main.tex`
  lines 739–761): `exists_crNormOn_lieTrotter_sub_lt_of_mem_lagrangeDAlembertMapSet`.
- Proposition 3.2 (`\label{thm:Proposition on approximating phi by LDE}`, `main.tex`
  lines 763–804): `exists_ldeMapSet_chainComp_sub_lt_of_mem_lagrangeDAlembertMapSet`.
- Proposition 3.3 (`\label{thm:Proposition on approximating LDE by neural networks}`, `main.tex`
  lines 826–890): `exists_neuralLde_crNormOn_sub_lt`.
- Theorem 3.4 (`\label{thm:Universal approximation theorem for GFHNNs}`, `main.tex`
  lines 894–902, and Eq. (3.6) `\label{eq:Loss function for GFHNN}`):
  `exists_gfhnn_crNormOn_sub_lt`, `exists_gfhnn_crNormOn_sub_lt_of_activation_succ`,
  `exists_gfhnn_tanh_crNormOn_sub_lt`, `exists_gfhnn_loss_lt`, `exists_gfhnn_tanh_loss_lt`.

## Formalization Notes

- **Activation smoothness order in `NeuralLdeMapSet n (r + 1) σ`**: As recorded in
  `Papers/arxiv_2608_19688/NeuralBlockDensity.lean` (`exists_activationClass_not_mem_succ`),
  the standing assumption `σ ∈ ActivationClass (r + 1)` yields GFHNN chains in
  `NeuralLdeMapSet n r σ` (`exists_gfhnn_crNormOn_sub_lt`), whereas chains in
  `NeuralLdeMapSet n (r + 1) σ` require `σ ∈ ActivationClass (r + 2)`
  (`exists_gfhnn_crNormOn_sub_lt_of_activation_succ`, satisfied automatically by `Real.tanh`).
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2608_19688

/-! ### 1. Local Compact-Set $C^r$ and Slice Derivative Helpers -/

section Helpers

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma crNormOn_const_smul_le_of_contDiff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {K : Set E}
    (hK : IsCompact K) (c : ℝ) {h : E → F} (hh : ContDiff ℝ (r : ℕ∞) h) :
    crNormOn r K (fun x ↦ c • h x) ≤ |c| * crNormOn r K h := by
  rw [crNormOn_le_iff hK (fun _ hm ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
    (Set.subset_univ K) (hh.const_smul c).contDiffOn hm)
    (mul_nonneg (abs_nonneg c) (crNormOn_nonneg r K h))]
  intro m hm x hx
  have hat : ContDiffAt ℝ (m : ℕ∞) h x := hh.contDiffAt.of_le (by exact_mod_cast hm)
  change ‖iteratedFDeriv ℝ m (c • h) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hat, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_le_crNormOn_of_contDiff hK hh hm hx) (abs_nonneg c)

private lemma segment_mem_cthickening_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {y₁ y₂ : E} (hy₂ : y₂ ∈ S) (hdist : ‖y₁ - y₂‖ ≤ 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - θ) • y₂ + θ • y₁ ∈ Metric.cthickening 1 S := by
  have hd : dist ((1 - θ) • y₂ + θ • y₁) y₂ ≤ 1 := by
    rw [dist_eq_norm, show (1 - θ) • y₂ + θ • y₁ - y₂ = θ • (y₁ - y₂) by module,
      norm_smul, Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hdist
  refine Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hy₂).trans ?_)
  simpa [edist_dist] using ENNReal.ofReal_le_ofReal hd

private lemma contDiff_chainComp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ∞} {m : ℕ} {bs : Fin m → E → E} (hbs : ∀ i : Fin m, ContDiff ℝ s (bs i)) :
    ContDiff ℝ s (chainComp bs) := by
  induction m with
  | zero =>
    have hid : chainComp bs = id := funext fun _ ↦ rfl
    rw [hid]
    exact contDiff_id
  | succ m ih =>
    rw [show chainComp bs = bs (Fin.last m) ∘ chainComp (Fin.init bs) from
      funext fun x ↦ chainComp_succ bs x]
    exact (hbs (Fin.last m)).comp (ih fun i ↦ hbs i.castSucc)

private lemma slice_iteratedFDeriv_eq_pull_left {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {T : ℝ} (hT : 0 < T)
    {Ψ : X × ℝ → F} (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ (Set.univ ×ˢ Set.Icc 0 T))
    {j : ℕ} (hj : j ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : X) :
    let ι₁ : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
    let pull : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X × ℝ) F →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) F :=
      ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₁
    iteratedFDeriv ℝ j (fun y : X ↦ Ψ (y, t)) x =
      pull (iteratedFDerivWithin ℝ j Ψ (Set.univ ×ˢ Set.Icc 0 T) (x, t)) := by
  intro ι₁ pull
  let S_box : Set (X × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  let a : X × ℝ := (0, t)
  have hpre_univ : (⇑ι₁) ⁻¹' ((-a) +ᵥ S_box) = Set.univ := by
    ext y
    simp [ι₁, a, S_box, Set.mem_vadd_set_iff_neg_vadd_mem, ht]
  have hvadd_eq : (-a) +ᵥ S_box = Set.univ ×ˢ Set.Icc (-t) (T - t) := by
    ext q
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, S_box, a,
      Prod.fst_add, Prod.snd_add, zero_add, Set.mem_prod, Set.mem_univ, Set.mem_Icc, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hap : a + ι₁ x = (x, t) := by ext <;> simp [a, ι₁]
  have hshift_cont : ContDiffOn ℝ (k : ℕ∞) (fun q : X × ℝ ↦ Ψ (a + q)) ((-a) +ᵥ S_box) :=
    hΨ.comp (contDiff_const.add contDiff_id).contDiffOn fun q hq ↦ by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hq
      exact hq
  have hclm := ContinuousLinearMap.iteratedFDerivWithin_comp_right ι₁ hshift_cont
    (hvadd_eq ▸ _root_.UniqueDiffOn.prod uniqueDiffOn_univ
      (uniqueDiffOn_Icc (by linarith : -t < T - t)))
    (by rw [hpre_univ]; exact uniqueDiffOn_univ)
    (x := x)
    (by rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, hap]; exact ⟨trivial, ht⟩)
    (i := j) (by exact_mod_cast hj)
  have hcomp_eq : ((fun q : X × ℝ ↦ Ψ (a + q)) ∘ ⇑ι₁) = fun y : X ↦ Ψ (y, t) := by
    ext y
    simp [ι₁, a]
  have hshift_eq :
      iteratedFDerivWithin ℝ j (fun q : X × ℝ ↦ Ψ (a + q)) ((-a) +ᵥ S_box) (ι₁ x) =
        iteratedFDerivWithin ℝ j Ψ S_box (x, t) := by
    rw [iteratedFDerivWithin_comp_add_left j a (ι₁ x), vadd_neg_vadd, hap]
  ext v
  conv_lhs =>
    rw [← iteratedFDerivWithin_univ, ← hpre_univ, ← hcomp_eq, hclm, hshift_eq]
  simp [S_box, pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply]

private lemma exists_uniform_iteratedFDeriv_slice_bound {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {T : ℝ} (hT : 0 < T)
    {K : Set X} (hK : IsCompact K) {Ψ : X × ℝ → F}
    (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ (Set.univ ×ˢ Set.Icc 0 T)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j ≤ k, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y : X ↦ Ψ (y, t)) x‖ ≤ B := by
  let S_box : Set (X × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  have hS_ud : UniqueDiffOn ℝ S_box := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hKS : K ×ˢ Set.Icc 0 T ⊆ S_box := Set.prod_mono_left (Set.subset_univ _)
  have hKS_comp : IsCompact (K ×ˢ Set.Icc 0 T) := hK.prod isCompact_Icc
  have hj_bdd : ∀ j ≤ k, ∃ B_j : ℝ, 0 ≤ B_j ∧
      ∀ p ∈ K ×ˢ Set.Icc 0 T, ‖iteratedFDerivWithin ℝ j Ψ S_box p‖ ≤ B_j := by
    intro j hj
    have hcont : ContinuousOn (fun p ↦ ‖iteratedFDerivWithin ℝ j Ψ S_box p‖)
        (K ×ˢ Set.Icc 0 T) :=
      (continuous_norm.comp_continuousOn
        (hΨ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS_ud)).mono hKS
    obtain ⟨B_j, hBj⟩ := hKS_comp.exists_bound_of_continuousOn hcont
    refine ⟨max B_j 0, le_max_right _ _, fun p hp ↦ ?_⟩
    have h := hBj p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  choose B_seq hB_seq using hj_bdd
  let B_fun : ℕ → ℝ := fun j ↦ if hj : j ≤ k then B_seq j hj else 0
  let B : ℝ := (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ B_fun + 1
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ B_fun 0 := by simpa [B_fun] using (hB_seq 0 (Nat.zero_le k)).1
    have hle := Finset.le_sup' B_fun (Finset.mem_range.mpr (Nat.succ_pos k))
    dsimp only [B]
    linarith
  refine ⟨B, hB_pos, fun j hj t ht x hx ↦ ?_⟩
  let ι₁ : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
  let pull : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X × ℝ) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₁
  have hpull_norm : ‖pull‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    simp only [pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, one_mul]
    have hnorm_eq : (∏ i, ‖ι₁ (v i)‖) = ∏ i, ‖v i‖ :=
      Finset.prod_congr rfl fun i _ ↦ by simp [ι₁, Prod.norm_def]
    simpa only [hnorm_eq] using M.le_opNorm fun i ↦ ι₁ (v i)
  rw [slice_iteratedFDeriv_eq_pull_left hT hΨ hj ht x]
  have hBj_le : ‖iteratedFDerivWithin ℝ j Ψ S_box (x, t)‖ ≤ B := by
    refine ((hB_seq j hj).2 (x, t) ⟨hx, ht⟩).trans ?_
    have h1 : B_seq j hj ≤ B_fun j := by simp [B_fun, hj]
    have h2 := Finset.le_sup' B_fun (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    dsimp only [B]
    linarith
  exact (pull.le_opNorm _).trans
    ((mul_le_mul hpull_norm hBj_le (norm_nonneg _) zero_le_one).trans_eq (one_mul B))

end Helpers

/-! ### 2. Lie-Trotter and Explicit LDE Approximations (Propositions 3.1 and 3.2) -/

section LieTrotterAndLdeApprox

/-- Every Lagrange-d'Alembert map `φ ∈ LagrangeDAlembertMapSet n r` is realized as
`lagrangeDAlembertFlow T H f T 0` for a regular forced Hamiltonian system `(T, H, f)` such that,
for every compact `K` and accuracy `ε > 0`, an `N`-fold Lie-Trotter splitting iteration
`oneStepIter (lieTrotterStep H f) (T / N) N` approximates `φ` within `ε` in `crNormOn r K`. -/
theorem exists_crNormOn_lieTrotter_sub_lt_of_mem_lagrangeDAlembertMapSet
    {n r : ℕ} {φ : PhaseSpace n → PhaseSpace n}
    (hφ : φ ∈ LagrangeDAlembertMapSet n r) :
    ∃ (T : ℝ) (H : PhaseSpace n × ℝ → ℝ) (f : PhaseSpace n × ℝ → ConfigSpace n),
      IsRegularForcedHamiltonianSystem r T H f ∧
      φ = lagrangeDAlembertFlow T H f T 0 ∧
      ∀ {K : Set (PhaseSpace n)}, IsCompact K → ∀ {ε : ℝ}, 0 < ε →
        ∃ N : ℕ, 0 < N ∧
          crNormOn r K
            (fun z ↦ φ z - oneStepIter (lieTrotterStep H f) (T / (N : ℝ)) N z) < ε := by
  obtain ⟨_, T, H, f, hsys, rfl⟩ := mem_lagrangeDAlembertMapSet.mp hφ
  refine ⟨T, H, f, hsys, rfl, fun {K} hK {ε} hε ↦ ?_⟩
  have hT_pos : 0 < T := hsys.1
  obtain ⟨C_K, Δt_K, hCK_pos, hΔtK_pos, hconv⟩ :=
    exists_crNormOn_lieTrotterStep_convergence hsys hK
  have hm_pos : 0 < min Δt_K T := lt_min hΔtK_pos hT_pos
  obtain ⟨N, hN_gt⟩ :=
    exists_nat_gt (max 1 (max (T / min Δt_K T) ((C_K * T) / ε)))
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) < N := (le_max_left 1 _).trans_lt hN_gt
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := T / (N : ℝ)
  have hh_pos : 0 < h := div_pos hT_pos hN_real
  have hh_lt : h < min Δt_K T := by
    have hge : T / min Δt_K T < N :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN_gt
    have hmul : T < (N : ℝ) * min Δt_K T := (div_lt_iff₀ hm_pos).mp hge
    dsimp only [h]
    rw [div_lt_iff₀ hN_real]
    linarith
  have hNh_eq : (N : ℝ) * h = T := mul_div_cancel₀ T hN_real.ne'
  have hN_floor : N ≤ ⌊T / h⌋₊ := by
    have hdiv : T / h = N := by
      dsimp only [h]
      field_simp [hT_pos.ne', hN_real.ne']
    rw [hdiv, Nat.floor_natCast]
  have hCK_lt : C_K * h < ε := by
    have hge : (C_K * T) / ε < N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN_gt
    have hmul : C_K * T < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hge
    dsimp only [h]
    rw [mul_div_assoc', div_lt_iff₀ hN_real]
    linarith
  have hbound := hconv h ⟨hh_pos, hh_lt⟩ N hN_floor
  rw [hNh_eq] at hbound
  have hneg :
      (fun z ↦ lagrangeDAlembertFlow T H f T 0 z - oneStepIter (lieTrotterStep H f) h N z) =
        fun z ↦ -(oneStepIter (lieTrotterStep H f) h N z - lagrangeDAlembertFlow T H f T 0 z) :=
    funext fun _ ↦ (neg_sub _ _).symm
  refine ⟨N, hN_pos, ?_⟩
  rw [hneg, crNormOn_neg]
  exact hbound.trans_lt hCK_lt

/-- Every Lagrange-d'Alembert map `φ ∈ LagrangeDAlembertMapSet n r` can be approximated in the
compact-set $C^r(K)$ seminorm to any accuracy `ε > 0` by a finite composition of explicit
$C^{r+1}$ Lagrange-d'Alembert-Euler maps in `LdeMapSet n (r + 1)`. -/
theorem exists_ldeMapSet_chainComp_sub_lt_of_mem_lagrangeDAlembertMapSet
    {n r : ℕ} {φ : PhaseSpace n → PhaseSpace n}
    (hφ : φ ∈ LagrangeDAlembertMapSet n r)
    {K : Set (PhaseSpace n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (blocks : Fin m → PhaseSpace n → PhaseSpace n),
      (∀ i : Fin m, blocks i ∈ LdeMapSet n (r + 1)) ∧
      crNormOn r K (fun z ↦ φ z - chainComp blocks z) < ε := by
  obtain ⟨_, T, H, f, hsys, rfl⟩ := mem_lagrangeDAlembertMapSet.mp hφ
  have hT : 0 < T := hsys.1
  have hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ Set.Icc 0 T) := hsys.2.1
  have hf : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ Set.Icc 0 T) := hsys.2.2.1
  obtain ⟨K_bar, U_bar, C_err, δ_max, hK_bar, hU_bar, _, hKbar_Ubar,
      hCerr_pos, hδmax_pos, _, herr⟩ :=
    crNormOn_oneStep_error_of_defect hsys.isRegularGlobalOde hK
  obtain ⟨H_cut, C_cut, hCcut_pos, hH_cut_cd, _, _, hreg_h, _, hbound_h⟩ :=
    exists_cutoff_hamFlow_euler_sub_le hT hH hK_bar
  obtain ⟨C_eu, hCeu_pos, hCeu⟩ :=
    exists_crNormOn_odeTimeFlow_sub_euler_le hsys.isRegularGlobalOde hK_bar
  let K_dom : Set (PhaseSpace n) := Metric.cthickening 1 K_bar
  have hK_dom : IsCompact K_dom := hK_bar.cthickening
  let F_aug : PhaseSpace n × ℝ → PhaseSpace n := fun p ↦ (0, f p)
  have hF_aug : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) F_aug (Set.univ ×ˢ Set.Icc 0 T) :=
    contDiffOn_const.prodMk hf
  obtain ⟨B_F, hBF_pos, hBF⟩ := exists_uniform_iteratedFDeriv_slice_bound hT hK_dom hF_aug
  let X0_aug : PhaseSpace n × ℝ → PhaseSpace n := fun p ↦ forcedHamiltonianVecField H 0 p.1 p.2
  have hX0_aug : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) X0_aug (Set.univ ×ˢ Set.Icc 0 T) :=
    contDiffOn_forcedHamiltonianVecField hT hH contDiffOn_const
  obtain ⟨B_X0, hBX0_pos, hBX0⟩ := exists_uniform_iteratedFDeriv_slice_bound hT hK_bar hX0_aug
  let C_H : ℝ := C_cut + B_X0
  have hCH_pos : 0 < C_H := add_pos hCcut_pos hBX0_pos
  let h_max : ℝ := min 1 (min T (1 / C_H))
  have hhmax_pos : 0 < h_max := lt_min zero_lt_one (lt_min hT (div_pos zero_lt_one hCH_pos))
  let B_id : ℝ := crNormOn r K_bar (id : PhaseSpace n → PhaseSpace n)
  let B_Phi : ℝ := B_id + 1
  have hBid_nn : 0 ≤ B_id := crNormOn_nonneg r K_bar id
  have hBPhi_nn : 0 ≤ B_Phi := by dsimp only [B_Phi]; linarith
  let C_comp : ℝ := crCompDiffConst r B_F B_Phi B_id
  have hCcomp_nn : 0 ≤ C_comp := crCompDiffConst_nonneg r hBF_pos.le hBPhi_nn hBid_nn
  let M_def : ℝ := C_cut + C_comp * C_H + C_eu
  have hMdef_pos : 0 < M_def := by dsimp only [M_def]; positivity
  let hamStep (h t₀ : ℝ) : PhaseSpace n → PhaseSpace n :=
    odeTimeFlow h (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0
  let F_hat (t₁ t₀ : ℝ) (z : PhaseSpace n) : PhaseSpace n :=
    forcingEulerStep f t₁ t₀ (hamStep (t₁ - t₀) t₀ z)
  have hF_hat_props : ∀ {h : ℝ}, 0 < h → h ≤ h_max → ∀ t ∈ Set.Icc 0 (T - h),
      ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (F_hat (t + h) t) ∧
      crNormOn r K_bar (fun z ↦ F_hat (t + h) t z - lagrangeDAlembertFlow T H f (t + h) t z) ≤
        M_def * h ^ 2 := by
    intro h hh0 hh_max t ht
    have hh1 : h ≤ 1 := hh_max.trans (min_le_left _ _)
    have hhT : h ≤ T := hh_max.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hhCH : C_H * h ≤ 1 := by
      have hle : h ≤ 1 / C_H := hh_max.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [mul_comm]
      exact (le_div_iff₀ hCH_pos).mp hle
    have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, by linarith [ht.2, hh0]⟩
    have hth_Icc : t + h ∈ Set.Icc 0 T := ⟨by linarith [ht.1, hh0], by linarith [ht.2]⟩
    let Φ_H : PhaseSpace n → PhaseSpace n := hamStep h t
    have hΦ_cd1 : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) Φ_H :=
      contDiff_odeTimeFlow (hreg_h t ht_Icc h hh0) (Set.left_mem_Icc.mpr hh0.le)
        (Set.right_mem_Icc.mpr hh0.le)
    have hΦ_r : ContDiff ℝ (r : ℕ∞) Φ_H := hΦ_cd1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
    let F_t : PhaseSpace n → PhaseSpace n := fun w ↦ F_aug (w, t)
    have hFt_cd1 : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) F_t := by
      rw [← contDiffOn_univ]
      exact hF_aug.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨trivial, ht_Icc⟩
    have hFt_r : ContDiff ℝ (r : ℕ∞) F_t := hFt_cd1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
    let X0_t : PhaseSpace n → PhaseSpace n := fun w ↦ X0_aug (w, t)
    have hX0_cd1 : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) X0_t := by
      rw [← contDiffOn_univ]
      exact hX0_aug.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨trivial, ht_Icc⟩
    have hX0_r : ContDiff ℝ (r : ℕ∞) X0_t := hX0_cd1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have hF_hat_eq : F_hat (t + h) t = fun z ↦ Φ_H z + h • F_t (Φ_H z) := by
      funext z
      refine Prod.ext ?_ ?_
      · simp [F_hat, forcingEulerStep_fst, Φ_H, F_t, F_aug, add_sub_cancel_left]
      · simp [F_hat, forcingEulerStep_snd, Φ_H, F_t, F_aug, add_sub_cancel_left]
    have hF_hat_cd1 : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (F_hat (t + h) t) := by
      rw [hF_hat_eq]
      exact hΦ_cd1.add ((hFt_cd1.comp hΦ_cd1).const_smul h)
    have hF_hat_r : ContDiff ℝ (r : ℕ∞) (F_hat (t + h) t) :=
      hF_hat_cd1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have hX0_bound : crNormOn r K_bar X0_t ≤ B_X0 := by
      rw [crNormOn_le_iff hK_bar (fun _ hm ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
        (Set.subset_univ K_bar) hX0_r.contDiffOn hm) hBX0_pos.le]
      intro m hm z hz
      exact hBX0 m (Nat.le_succ_of_le hm) t ht_Icc z hz
    have hΦ_eu : crNormOn r K_bar (fun z ↦ Φ_H z - (z + h • X0_t z)) ≤ C_cut * h ^ 2 :=
      hbound_h t ht_Icc h hh0 hh1
    have hΦ_sub_id : crNormOn r K_bar (fun z ↦ Φ_H z - id z) ≤ C_H * h := by
      have hsplit : (fun z ↦ Φ_H z - id z) =
          fun z ↦ (Φ_H z - (z + h • X0_t z)) + h • X0_t z := funext fun z ↦ by
        dsimp only [id_eq]
        abel
      have hcd_diff : ContDiff ℝ (r : ℕ∞) (fun z ↦ Φ_H z - (z + h • X0_t z)) :=
        hΦ_r.sub (contDiff_id.add (hX0_r.const_smul h))
      have hadd := crNormOn_add_le_of_contDiff hK_bar hcd_diff (hX0_r.const_smul h)
      have hsm_le : crNormOn r K_bar (fun z ↦ h • X0_t z) ≤ h * B_X0 := by
        calc crNormOn r K_bar (fun z ↦ h • X0_t z)
          _ ≤ |h| * crNormOn r K_bar X0_t :=
              crNormOn_const_smul_le_of_contDiff hK_bar h hX0_r
          _ ≤ h * B_X0 := by
              rw [abs_of_pos hh0]
              exact mul_le_mul_of_nonneg_left hX0_bound hh0.le
      have hsq : h ^ 2 ≤ h := by nlinarith [hh0, hh1]
      rw [hsplit]
      calc crNormOn r K_bar (fun z ↦ (Φ_H z - (z + h • X0_t z)) + h • X0_t z)
        _ ≤ crNormOn r K_bar (fun z ↦ Φ_H z - (z + h • X0_t z)) +
              crNormOn r K_bar (fun z ↦ h • X0_t z) := hadd
        _ ≤ C_cut * h ^ 2 + h * B_X0 := add_le_add hΦ_eu hsm_le
        _ ≤ C_cut * h + h * B_X0 := by gcongr
        _ = C_H * h := by dsimp only [C_H]; ring
    have hΦ_sub_one : crNormOn r K_bar (fun z ↦ Φ_H z - id z) ≤ 1 := hΦ_sub_id.trans hhCH
    have hseg : ∀ z ∈ K_bar, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 - θ) • id z + θ • Φ_H z ∈ K_dom := by
      intro z hz θ hθ
      have h0 := norm_iteratedFDeriv_le_crNormOn_of_contDiff hK_bar
        (hΦ_r.sub contDiff_id) (Nat.zero_le r) hz
      rw [norm_iteratedFDeriv_zero] at h0
      exact segment_mem_cthickening_one hz (h0.trans hΦ_sub_one) hθ
    have hΦ_BPhi : crNormOn r K_bar Φ_H ≤ B_Phi := by
      have heq : Φ_H = fun z ↦ id z + (Φ_H z - id z) := funext fun _ ↦ by abel
      rw [heq]
      have hadd := crNormOn_add_le_of_contDiff hK_bar contDiff_id (hΦ_r.sub contDiff_id)
      dsimp only [B_Phi, B_id]
      linarith
    have hFt_dom : crNormOn (r + 1) K_dom F_t ≤ B_F := by
      rw [crNormOn_le_iff hK_dom (fun _ hm ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
        (Set.subset_univ K_dom) hFt_cd1.contDiffOn hm) hBF_pos.le]
      intro m hm y hy
      exact hBF m hm t ht_Icc y hy
    have hcomp_F : crNormOn r K_bar (fun z ↦ F_t (Φ_H z) - F_t (id z)) ≤ C_comp * (C_H * h) := by
      have hc := crNormOn_comp_sub_le hK_bar isOpen_univ (Set.subset_univ K_bar) hK_dom
        isOpen_univ (Set.subset_univ K_dom) hseg hΦ_r.contDiffOn contDiff_id.contDiffOn
        hFt_cd1.contDiffOn hBF_pos.le hFt_dom hBPhi_nn hΦ_BPhi hBid_nn le_rfl
      exact hc.trans (mul_le_mul_of_nonneg_left hΦ_sub_id hCcomp_nn)
    have hsm_F : crNormOn r K_bar (fun z ↦ h • (F_t (Φ_H z) - F_t (id z))) ≤
        (C_comp * C_H) * h ^ 2 := by
      have hcd_diff : ContDiff ℝ (r : ℕ∞) (fun z ↦ F_t (Φ_H z) - F_t (id z)) :=
        (hFt_r.comp hΦ_r).sub hFt_r
      calc crNormOn r K_bar (fun z ↦ h • (F_t (Φ_H z) - F_t (id z)))
        _ ≤ |h| * crNormOn r K_bar (fun z ↦ F_t (Φ_H z) - F_t (id z)) :=
            crNormOn_const_smul_le_of_contDiff hK_bar h hcd_diff
        _ ≤ h * (C_comp * (C_H * h)) := by
            rw [abs_of_pos hh0]
            exact mul_le_mul_of_nonneg_left hcomp_F hh0.le
        _ = (C_comp * C_H) * h ^ 2 := by ring
    have hvf_eq : ∀ z : PhaseSpace n,
        forcedHamiltonianVecField H f z t = X0_t z + F_t z := fun z ↦
      Prod.ext (by simp [X0_t, X0_aug, F_t, F_aug]) (by simp [X0_t, X0_aug, F_t, F_aug])
    have heu_Fhat : crNormOn r K_bar (fun z ↦
        F_hat (t + h) t z - (z + h • forcedHamiltonianVecField H f z t)) ≤
        (C_cut + C_comp * C_H) * h ^ 2 := by
      have heq : (fun z ↦ F_hat (t + h) t z - (z + h • forcedHamiltonianVecField H f z t)) =
          fun z ↦ (Φ_H z - (z + h • X0_t z)) + h • (F_t (Φ_H z) - F_t (id z)) := funext fun z ↦ by
        rw [hF_hat_eq, hvf_eq]
        dsimp only [id_eq]
        module
      have hcd1 : ContDiff ℝ (r : ℕ∞) (fun z ↦ Φ_H z - (z + h • X0_t z)) :=
        hΦ_r.sub (contDiff_id.add (hX0_r.const_smul h))
      have hcd2 : ContDiff ℝ (r : ℕ∞) (fun z ↦ h • (F_t (Φ_H z) - F_t (id z))) :=
        ((hFt_r.comp hΦ_r).sub hFt_r).const_smul h
      rw [heq]
      exact (crNormOn_add_le_of_contDiff hK_bar hcd1 hcd2).trans
        ((add_le_add hΦ_eu hsm_F).trans_eq (by ring))
    have hvf_cd : ContDiff ℝ (r : ℕ∞) (fun z ↦ forcedHamiltonianVecField H f z t) := by
      have heq : (fun z ↦ forcedHamiltonianVecField H f z t) = fun z ↦ X0_t z + F_t z :=
        funext hvf_eq
      rw [heq]
      exact hX0_r.add hFt_r
    have heu_ode : crNormOn r K_bar (fun z ↦
        (z + h • forcedHamiltonianVecField H f z t) - lagrangeDAlembertFlow T H f (t + h) t z) ≤
        C_eu * h ^ 2 := by
      have hneg : (fun z ↦ (z + h • forcedHamiltonianVecField H f z t) -
            lagrangeDAlembertFlow T H f (t + h) t z) =
          fun z ↦ -(lagrangeDAlembertFlow T H f (t + h) t z -
            (z + h • forcedHamiltonianVecField H f z t)) := funext fun _ ↦ (neg_sub _ _).symm
      rw [hneg, crNormOn_neg]
      exact hCeu h hh0.le hhT t ht
    have hflow_r : ContDiff ℝ (r : ℕ∞) (lagrangeDAlembertFlow T H f (t + h) t) :=
      (contDiff_lagrangeDAlembertFlow hsys ht_Icc hth_Icc).of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have htri := crNormOn_sub_triangle_of_contDiff hK_bar hF_hat_r
      (contDiff_id.add (hvf_cd.const_smul h)) hflow_r
    refine ⟨hF_hat_cd1, ?_⟩
    calc crNormOn r K_bar (fun z ↦ F_hat (t + h) t z - lagrangeDAlembertFlow T H f (t + h) t z)
      _ ≤ _ := htri
      _ ≤ (C_cut + C_comp * C_H) * h ^ 2 + C_eu * h ^ 2 := add_le_add heu_Fhat heu_ode
      _ = M_def * h ^ 2 := by dsimp only [M_def]; ring
  obtain ⟨N, hN_gt⟩ := exists_nat_gt
    (max 1 (max (T / h_max) (max ((M_def * T) / δ_max) ((2 * C_err * M_def * T) / ε))))
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) < N := (le_max_left 1 _).trans_lt hN_gt
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := T / (N : ℝ)
  have hh0 : 0 < h := div_pos hT hN_real
  have hh_max : h ≤ h_max := by
    have hge : T / h_max < N :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN_gt
    have hmul : T < (N : ℝ) * h_max := (div_lt_iff₀ hhmax_pos).mp hge
    dsimp only [h]
    rw [div_le_iff₀ hN_real]
    linarith
  have hhT : h ≤ T := hh_max.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNh_eq : (N : ℝ) * h = T := mul_div_cancel₀ T hN_real.ne'
  have hδ_le : M_def * h ≤ δ_max := by
    have hge : (M_def * T) / δ_max < N :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN_gt
    have hmul : M_def * T < (N : ℝ) * δ_max := (div_lt_iff₀ hδmax_pos).mp hge
    dsimp only [h]
    rw [mul_div_assoc', div_le_iff₀ hN_real]
    linarith
  have hCerr_lt : C_err * (M_def * h) < ε / 2 := by
    have hge : (2 * C_err * M_def * T) / ε < N :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN_gt
    have hmul : 2 * C_err * M_def * T < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hge
    dsimp only [h]
    have hprod : C_err * (M_def * (T / (N : ℝ))) = (C_err * M_def * T) / (N : ℝ) := by ring
    rw [hprod, div_lt_iff₀ hN_real]
    linarith
  obtain ⟨_, _, hglobal_err⟩ := herr F_hat h (M_def * h) hh0 hhT (by positivity) hδ_le
    (fun t ht ↦ ((hF_hat_props hh0 hh_max t ht).1.of_le
      (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn)
    (fun t ht ↦ by
      change crNormOn r K_bar
        (fun z ↦ F_hat (t + h) t z - lagrangeDAlembertFlow T H f (t + h) t z) ≤ (M_def * h) * h
      exact (hF_hat_props hh0 hh_max t ht).2.trans_eq (by ring))
    N hNh_eq.le
  rw [hNh_eq] at hglobal_err
  let A : Fin N → PhaseSpace n → PhaseSpace n :=
    fun k ↦ F_hat ((((k : ℕ) + 1 : ℕ) : ℝ) * h) ((k : ℝ) * h)
  have hiter_eq : oneStepIter F_hat h N = chainComp A := by
    have hgen : ∀ k : ℕ, oneStepIter F_hat h k =
        chainComp (fun j : Fin k ↦ F_hat ((((j : ℕ) + 1 : ℕ) : ℝ) * h) ((j : ℝ) * h)) := by
      intro k
      induction k with
      | zero => funext z; rfl
      | succ k ih =>
        funext z
        rw [oneStepIter_succ, ih, chainComp_succ]
        rfl
    exact hgen N
  have hk_mem : ∀ k : Fin N, (k : ℝ) * h ∈ Set.Icc 0 (T - h) := fun k ↦ by
    refine ⟨mul_nonneg (Nat.cast_nonneg k) hh0.le, ?_⟩
    have hk1 : ((k : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hle : ((k : ℕ) + 1 : ℝ) * h ≤ T := by
      calc ((k : ℕ) + 1 : ℝ) * h
        _ ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk1 hh0.le
        _ = T := hNh_eq
    linarith
  have hk_Icc : ∀ k : Fin N, (k : ℝ) * h ∈ Set.Icc 0 T := fun k ↦
    ⟨(hk_mem k).1, by linarith [(hk_mem k).2, hh0]⟩
  have hA_eq_comp : ∀ k : Fin N, A k =
      forcingEulerStep f ((k : ℝ) * h + h) ((k : ℝ) * h) ∘ hamStep h ((k : ℝ) * h) := fun k ↦ by
    have hadd : (((k : ℕ) + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
    funext z
    simp only [A, F_hat, Function.comp_apply, hadd, add_sub_cancel_left]
  have hA_cd : ∀ k : Fin N, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (A k) := fun k ↦ by
    have hadd : (((k : ℕ) + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
    simpa only [A, hadd] using (hF_hat_props hh0 hh_max ((k : ℝ) * h) (hk_mem k)).1
  obtain ⟨K_stage, δ_stage, hspec, hbound⟩ :=
    exists_deltas_crNormOn_chainComp_sub_lt_univ hK hA_cd (half_pos hε)
  have hfactor : ∀ k : Fin N,
      ∃ (len_k : ℕ) (seg_k : Fin len_k → PhaseSpace n → PhaseSpace n),
        (∀ j : Fin len_k, seg_k j ∈ LdeMapSet n (r + 1)) ∧
        crNormOn r (K_stage k) (fun z ↦ A k z - chainComp seg_k z) < δ_stage k := by
    intro k
    let t_k : ℝ := (k : ℝ) * h
    have hf_slice : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun z ↦ f (z, t_k)) := by
      rw [← contDiffOn_univ]
      exact hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨trivial, hk_Icc k⟩
    let force_k : PhaseSpace n → PhaseSpace n := forcingEulerStep f (t_k + h) t_k
    have hforce_mem : force_k ∈ LdeMapSet n (r + 1) :=
      forcingEulerStep_mem_ldeMapSet (t_k + h) t_k hf_slice
    have hforce_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) force_k :=
      contDiff_of_mem_ldeMapSet hforce_mem
    have hham_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (hamStep h t_k) :=
      contDiff_odeTimeFlow (hreg_h t_k (hk_Icc k) h hh0) (Set.left_mem_Icc.mpr hh0.le)
        (Set.right_mem_Icc.mpr hh0.le)
    obtain ⟨η_k, hη_k, hcomp_k⟩ := exists_delta_crNormOn_comp_sub_lt (hspec k).1 isOpen_univ
      (Set.subset_univ _) isOpen_univ
      (hham_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn hforce_cd.contDiffOn
      (Set.mapsTo_univ _ _) (hspec k).2
    obtain ⟨m_k, hamBlocks_k, hham_mem_k, hham_err_k⟩ :=
      exists_ldeMapSet_chainComp_hamFlow_sub_lt (hH_cut_cd t_k (hk_Icc k)) hh0
        (hreg_h t_k (hk_Icc k) h hh0) (hspec k).1 hη_k
    have hham_blocks_cd : ContDiff ℝ (r : ℕ∞) (chainComp hamBlocks_k) :=
      (contDiff_chainComp fun j ↦ contDiff_of_mem_ldeMapSet (hham_mem_k j)).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))
    have hham_err_neg : crNormOn r (K_stage k)
        (fun z ↦ hamStep h t_k z - chainComp hamBlocks_k z) < η_k := by
      have hneg : (fun z ↦ hamStep h t_k z - chainComp hamBlocks_k z) =
          fun z ↦ -(chainComp hamBlocks_k z - hamStep h t_k z) :=
        funext fun _ ↦ (neg_sub _ _).symm
      rw [hneg, crNormOn_neg]
      exact hham_err_k
    let seg_k : Fin (m_k + 1) → PhaseSpace n → PhaseSpace n := Fin.snoc hamBlocks_k force_k
    have hseg_mem : ∀ j : Fin (m_k + 1), seg_k j ∈ LdeMapSet n (r + 1) :=
      Fin.lastCases (by simpa only [seg_k, Fin.snoc_last] using hforce_mem)
        (fun i ↦ by simpa only [seg_k, Fin.snoc_castSucc] using hham_mem_k i)
    have hseg_eq : chainComp seg_k = fun z ↦ force_k (chainComp hamBlocks_k z) := by
      funext z
      rw [chainComp_succ]
      simp [seg_k]
    refine ⟨m_k + 1, seg_k, hseg_mem, ?_⟩
    rw [hA_eq_comp k, hseg_eq]
    exact (hcomp_k (chainComp hamBlocks_k) hham_blocks_cd.contDiffOn hham_err_neg).2
  choose len seg hseg_mem hseg_err using hfactor
  let B : Fin N → PhaseSpace n → PhaseSpace n := fun k ↦ chainComp (seg k)
  have hB_cd : ∀ k : Fin N, ContDiff ℝ (r : ℕ∞) (B k) := fun k ↦
    (contDiff_chainComp fun j ↦ contDiff_of_mem_ldeMapSet (hseg_mem k j)).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))
  have hAB_err : crNormOn r K (fun z ↦ chainComp A z - chainComp B z) < ε / 2 :=
    hbound B hB_cd hseg_err
  obtain ⟨m, blocks, hblocks_mem, hblocks_eq⟩ :=
    exists_chainComp_flatten_of_mem (LdeMapSet n (r + 1)) N len seg hseg_mem
  have hphi_A : crNormOn r K (fun z ↦ lagrangeDAlembertFlow T H f T 0 z - chainComp A z) <
      ε / 2 := by
    have hneg : (fun z ↦ lagrangeDAlembertFlow T H f T 0 z - chainComp A z) =
        fun z ↦ -(oneStepIter F_hat h N z - lagrangeDAlembertFlow T H f T 0 z) := by
      funext z
      rw [hiter_eq]
      exact (neg_sub _ _).symm
    rw [hneg, crNormOn_neg]
    exact hglobal_err.trans_lt hCerr_lt
  have hflow_r : ContDiff ℝ (r : ℕ∞) (lagrangeDAlembertFlow T H f T 0) :=
    (contDiff_lagrangeDAlembertFlow hsys (Set.left_mem_Icc.mpr hT.le)
      (Set.right_mem_Icc.mpr hT.le)).of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hA_r : ContDiff ℝ (r : ℕ∞) (chainComp A) :=
    contDiff_chainComp fun k ↦ (hA_cd k).of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hblocks_r : ContDiff ℝ (r : ℕ∞) (chainComp blocks) :=
    (contDiff_chainComp fun i ↦ contDiff_of_mem_ldeMapSet (hblocks_mem i)).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))
  have htri := crNormOn_sub_triangle_of_contDiff hK hflow_r hA_r hblocks_r
  rw [← hblocks_eq] at hAB_err
  refine ⟨m, blocks, hblocks_mem, ?_⟩
  linarith

end LieTrotterAndLdeApprox

/-! ### 3. Neural LDE Density and GFHNN Universal Approximation (Prop. 3.3 and Thm. 3.4) -/

section GfhnnUniversalApproximation

/-- **Proposition on approximating LDE maps by neural networks**: `NeuralLdeMapSet n r σ` is
uniformly $r$-dense on compact subsets of `PhaseSpace n` in `LdeMapSet n r` whenever
`σ ∈ ActivationClass (r + 1)`. -/
theorem exists_neuralLde_crNormOn_sub_lt {n r : ℕ} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 1)) {φ : PhaseSpace n → PhaseSpace n}
    (hφ : φ ∈ LdeMapSet n r) {K : Set (PhaseSpace n)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ NeuralLdeMapSet n r σ, crNormOn r K (fun z ↦ φ z - ψ z) < ε :=
  exists_neuralLdeMapSet_crNormOn_sub_lt hσ hφ hK hε

/-- **Universal approximation theorem for GFHNNs** under standing assumption
`σ ∈ ActivationClass (r + 1)`: every Lagrange-d'Alembert map `φ ∈ LagrangeDAlembertMapSet n r`
is $C^r(K)$-approximated to any accuracy `ε > 0` by a finite composition of neural LDE blocks in
`NeuralLdeMapSet n r σ`. -/
theorem exists_gfhnn_crNormOn_sub_lt {n r : ℕ} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 1)) {φ : PhaseSpace n → PhaseSpace n}
    (hφ : φ ∈ LagrangeDAlembertMapSet n r) {K : Set (PhaseSpace n)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n → PhaseSpace n),
      (∀ i : Fin m, nBlocks i ∈ NeuralLdeMapSet n r σ) ∧
      crNormOn r K (fun z ↦ φ z - chainComp nBlocks z) < ε := by
  obtain ⟨m, blocks, hblocks, happrox_lde⟩ :=
    exists_ldeMapSet_chainComp_sub_lt_of_mem_lagrangeDAlembertMapSet hφ hK (half_pos hε)
  obtain ⟨nBlocks, hnBlocks, happrox_nn⟩ :=
    exists_neuralLde_chain_of_lde_chain hσ hblocks hK (half_pos hε)
  have hφ_r : ContDiff ℝ (r : ℕ∞) φ :=
    (mem_lagrangeDAlembertMapSet.mp hφ).1.contDiff.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hblocks_r : ContDiff ℝ (r : ℕ∞) (chainComp blocks) :=
    (contDiff_chainComp fun i ↦ contDiff_of_mem_ldeMapSet (hblocks i)).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))
  have hnBlocks_r : ContDiff ℝ (r : ℕ∞) (chainComp nBlocks) :=
    contDiff_chainComp fun i ↦
      contDiff_of_mem_ldeMapSet (neuralLdeMapSet_subset_ldeMapSet n r σ (hnBlocks i))
  have htri := crNormOn_sub_triangle_of_contDiff hK hφ_r hblocks_r hnBlocks_r
  exact ⟨m, nBlocks, hnBlocks, by linarith⟩

/-- **Universal approximation theorem for GFHNNs with $C^{r+2}$ activation**: under
`σ ∈ ActivationClass (r + 2)`, every `φ ∈ LagrangeDAlembertMapSet n r` is $C^r(K)$-approximated
to any accuracy `ε > 0` by a finite composition of blocks in `NeuralLdeMapSet n (r + 1) σ`. -/
theorem exists_gfhnn_crNormOn_sub_lt_of_activation_succ {n r : ℕ} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 2)) {φ : PhaseSpace n → PhaseSpace n}
    (hφ : φ ∈ LagrangeDAlembertMapSet n r) {K : Set (PhaseSpace n)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n → PhaseSpace n),
      (∀ i : Fin m, nBlocks i ∈ NeuralLdeMapSet n (r + 1) σ) ∧
      crNormOn r K (fun z ↦ φ z - chainComp nBlocks z) < ε := by
  obtain ⟨m, blocks, hblocks, happrox_lde⟩ :=
    exists_ldeMapSet_chainComp_sub_lt_of_mem_lagrangeDAlembertMapSet hφ hK (half_pos hε)
  obtain ⟨nBlocks, hnBlocks, happrox_nn⟩ :=
    exists_neuralLde_succ_chain_of_lde_chain hσ hblocks hK (half_pos hε)
  have hφ_r : ContDiff ℝ (r : ℕ∞) φ :=
    (mem_lagrangeDAlembertMapSet.mp hφ).1.contDiff.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hblocks_r : ContDiff ℝ (r : ℕ∞) (chainComp blocks) :=
    (contDiff_chainComp fun i ↦ contDiff_of_mem_ldeMapSet (hblocks i)).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))
  have hnBlocks_r : ContDiff ℝ (r : ℕ∞) (chainComp nBlocks) :=
    (contDiff_chainComp fun i ↦
      contDiff_of_mem_ldeMapSet (neuralLdeMapSet_subset_ldeMapSet n (r + 1) σ (hnBlocks i))).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))
  have htri := crNormOn_sub_triangle_of_contDiff hK hφ_r hblocks_r hnBlocks_r
  exact ⟨m, nBlocks, hnBlocks, by linarith⟩

/-- Concrete `Real.tanh` specialization of the GFHNN universal approximation theorem in
`NeuralLdeMapSet n (r + 1) Real.tanh`. -/
theorem exists_gfhnn_tanh_crNormOn_sub_lt {n r : ℕ} {φ : PhaseSpace n → PhaseSpace n}
    (hφ : φ ∈ LagrangeDAlembertMapSet n r) {K : Set (PhaseSpace n)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n → PhaseSpace n),
      (∀ i : Fin m, nBlocks i ∈ NeuralLdeMapSet n (r + 1) Real.tanh) ∧
      crNormOn r K (fun z ↦ φ z - chainComp nBlocks z) < ε :=
  exists_gfhnn_crNormOn_sub_lt_of_activation_succ (tanh_mem_activationClass (r + 2)) hφ hK hε

/-- Arbitrary-accuracy GFHNN training-loss approximation on any finite dataset
`(zA, zB)` with `zB i = φ (zA i)` for `φ ∈ LagrangeDAlembertMapSet n r` and
`σ ∈ ActivationClass (r + 2)`. -/
theorem exists_gfhnn_loss_lt {n r d : ℕ} [NeZero n] [NeZero d] {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 2)) {φ : PhaseSpace n → PhaseSpace n}
    (hφ : φ ∈ LagrangeDAlembertMapSet n r) (zA zB : Fin d → PhaseSpace n)
    (hzB : ∀ i : Fin d, zB i = φ (zA i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n → PhaseSpace n),
      (∀ i : Fin m, nBlocks i ∈ NeuralLdeMapSet n (r + 1) σ) ∧
      gfhnnLoss zA zB (chainComp nBlocks) < ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let η : ℝ := Real.sqrt ((n : ℝ) * ε)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (mul_pos hn_pos hε)
  have hη_sq : η ^ 2 = (n : ℝ) * ε := Real.sq_sqrt (mul_pos hn_pos hε).le
  let K : Set (PhaseSpace n) := Set.range zA
  have hK : IsCompact K := (Set.finite_range zA).isCompact
  obtain ⟨m, nBlocks, hnBlocks, happrox⟩ :=
    exists_gfhnn_crNormOn_sub_lt_of_activation_succ hσ hφ hK hη_pos
  have hφ_r : ContDiff ℝ (r : ℕ∞) φ :=
    (mem_lagrangeDAlembertMapSet.mp hφ).1.contDiff.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hnBlocks_r : ContDiff ℝ (r : ℕ∞) (chainComp nBlocks) :=
    (contDiff_chainComp fun i ↦
      contDiff_of_mem_ldeMapSet (neuralLdeMapSet_subset_ldeMapSet n (r + 1) σ (hnBlocks i))).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))
  have hterm_lt : ∀ i : Fin d,
      ‖phaseToConfigEquiv n (zB i - chainComp nBlocks (zA i))‖ ^ 2 < 2 * η ^ 2 := by
    intro i
    have hpt : ‖φ (zA i) - chainComp nBlocks (zA i)‖ < η := by
      have h0 := norm_iteratedFDeriv_le_crNormOn_of_contDiff hK (hφ_r.sub hnBlocks_r)
        (Nat.zero_le r) (Set.mem_range_self i)
      rw [norm_iteratedFDeriv_zero] at h0
      exact h0.trans_lt happrox
    rw [← hzB i] at hpt
    have hsq_pt : ‖zB i - chainComp nBlocks (zA i)‖ ^ 2 < η ^ 2 := by
      have hnn := norm_nonneg (zB i - chainComp nBlocks (zA i))
      nlinarith
    have hcomp_sq : ‖phaseToConfigEquiv n (zB i - chainComp nBlocks (zA i))‖ ^ 2 ≤
        2 * ‖zB i - chainComp nBlocks (zA i)‖ ^ 2 := by
      rw [norm_sq_phaseToConfigEquiv]
      have h1 : ‖(zB i - chainComp nBlocks (zA i)).1‖ ≤ ‖zB i - chainComp nBlocks (zA i)‖ :=
        norm_fst_le _
      have h2 : ‖(zB i - chainComp nBlocks (zA i)).2‖ ≤ ‖zB i - chainComp nBlocks (zA i)‖ :=
        norm_snd_le _
      nlinarith [norm_nonneg (zB i - chainComp nBlocks (zA i)).1,
        norm_nonneg (zB i - chainComp nBlocks (zA i)).2]
    linarith
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
  have hsum_lt : (∑ i : Fin d, ‖phaseToConfigEquiv n (zB i - chainComp nBlocks (zA i))‖ ^ 2) <
      (d : ℝ) * (2 * η ^ 2) := by
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hterm_lt i
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hlt
  refine ⟨m, nBlocks, hnBlocks, ?_⟩
  rw [gfhnnLoss_def]
  have hcoef : 0 < 1 / (2 * (n : ℝ) * (d : ℝ)) := by positivity
  calc (1 / (2 * (n : ℝ) * (d : ℝ))) *
        ∑ i : Fin d, ‖phaseToConfigEquiv n (zB i - chainComp nBlocks (zA i))‖ ^ 2
    _ < (1 / (2 * (n : ℝ) * (d : ℝ))) * ((d : ℝ) * (2 * η ^ 2)) :=
        mul_lt_mul_of_pos_left hsum_lt hcoef
    _ = ε := by
        rw [hη_sq]
        field_simp [hn_pos.ne', hd_pos.ne']

/-- Concrete `Real.tanh` specialization of `exists_gfhnn_loss_lt`. -/
theorem exists_gfhnn_tanh_loss_lt {n r d : ℕ} [NeZero n] [NeZero d]
    {φ : PhaseSpace n → PhaseSpace n} (hφ : φ ∈ LagrangeDAlembertMapSet n r)
    (zA zB : Fin d → PhaseSpace n) (hzB : ∀ i : Fin d, zB i = φ (zA i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n → PhaseSpace n),
      (∀ i : Fin m, nBlocks i ∈ NeuralLdeMapSet n (r + 1) Real.tanh) ∧
      gfhnnLoss zA zB (chainComp nBlocks) < ε :=
  exists_gfhnn_loss_lt (tanh_mem_activationClass (r + 2)) hφ zA zB hzB hε

end GfhnnUniversalApproximation

end Papers.arxiv_2608_19688

end
end
