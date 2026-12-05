module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.ComplexDvoretzky
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Bases

/-!
# Pełczyński's Bounded Markushevich Basis Theorem

This module proves Pełczyński's theorem (under standard Lean axioms) that every
infinite-dimensional separable real or complex Banach space (`[RCLike 𝕜]`) admits a bounded
Markushevich basis `(e, f)` with `‖e n‖ ≤ 3`, `‖f n‖ ≤ 5`, biorthogonality
`f i (e j) = δ_{ij}`, dense linear span of `e`, and total dual sequence `f`, using real or
complex Dvoretzky embeddings and recursive Walsh–Hadamard blocks.

## Main declarations

- `Papers.arxiv_2602_11009.exists_bounded_markushevich_basis`: existence of a `(3, 5)`-bounded
  Markushevich basis in any infinite-dimensional separable real or complex normed space.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`),
  Section 3 (`sec:topology_dependence`): prerequisite for the construction of topology-sensitive
  chaotic semigroups on general infinite-dimensional separable Banach spaces.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped BigOperators

namespace Papers.arxiv_2602_11009

/-! ### Recursive Walsh–Hadamard sign matrices -/

private def walshStep {n : ℕ} (w : Fin n → Fin n → ℝ) : Fin (n + n) → Fin (n + n) → ℝ :=
  Fin.addCases
    (fun i₁ ↦ Fin.addCases (fun j₁ ↦ w i₁ j₁) (fun j₂ ↦ w i₁ j₂))
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ w i₂ j₁) (fun j₂ ↦ -w i₂ j₂))

private def walshSign : (m : ℕ) → Fin (2 ^ m) → Fin (2 ^ m) → ℝ
  | 0, _, _ => 1
  | m + 1, i, j =>
      let e : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ m + 2 ^ m) := finCongr (by ring)
      walshStep (walshSign m) (e i) (e j)

private lemma walshStep_sq {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j ^ 2 = 1)
    (i j : Fin (n + n)) : walshStep w i j ^ 2 = 1 := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [walshStep, Fin.addCases_left, Fin.addCases_right, neg_sq, hw]

private lemma walshSign_sq : ∀ (m : ℕ) (i j : Fin (2 ^ m)), walshSign m i j ^ 2 = 1
  | 0, _, _ => by simp [walshSign]
  | m + 1, i, j => walshStep_sq (walshSign m) (walshSign_sq m) _ _

private lemma norm_walshSign_coe (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) (i j : Fin (2 ^ m)) :
    ‖(walshSign m i j : 𝕜)‖ = 1 := by
  rw [RCLike.norm_ofReal]
  rcases sq_eq_one_iff.mp (walshSign_sq m i j) with h | h <;> simp [h]

private lemma walshStep_zero_right {n : ℕ} [NeZero n] (w : Fin n → Fin n → ℝ)
    (hw : ∀ i : Fin n, w i 0 = 1) (i : Fin (n + n)) :
    walshStep w i (Fin.castAdd n 0) = 1 := by
  induction i using Fin.addCases <;>
    simp only [walshStep, Fin.addCases_left, Fin.addCases_right, hw]

private lemma walshSign_zero_right : ∀ (m : ℕ) (i : Fin (2 ^ m)), walshSign m i 0 = 1
  | 0, _ => rfl
  | m + 1, i => by
      have : NeZero (2 ^ m) := ⟨by positivity⟩
      dsimp only [walshSign]
      set e : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ m + 2 ^ m) := finCongr (by ring)
      have h0 : e 0 = Fin.castAdd (2 ^ m) 0 := Fin.ext rfl
      rw [h0]
      exact walshStep_zero_right (walshSign m) (walshSign_zero_right m) (e i)

private lemma castAdd_ne_natAdd {n : ℕ} (i j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd n j := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma sum_walshStep_mul_right {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ j₁ j₂, ∑ i, w i j₁ * w i j₂ = if j₁ = j₂ then (n : ℝ) else 0)
    (j₁ j₂ : Fin (n + n)) :
    ∑ i : Fin (n + n), walshStep w i j₁ * walshStep w i j₂ =
      if j₁ = j₂ then ((n + n : ℕ) : ℝ) else 0 := by
  induction j₁ using Fin.addCases <;> induction j₂ using Fin.addCases <;>
    rw [Fin.sum_univ_add] <;>
    simp only [walshStep, Fin.addCases_left, Fin.addCases_right, mul_neg, neg_mul, neg_neg,
      Finset.sum_neg_distrib, hw, Fin.castAdd_inj, Fin.natAdd_inj, castAdd_ne_natAdd,
      (castAdd_ne_natAdd _ _).symm, ↓reduceIte]
  · split_ifs <;> push_cast <;> ring
  · ring
  · ring
  · split_ifs <;> push_cast <;> ring

private lemma sum_walshSign_mul_right : ∀ (m : ℕ) (j₁ j₂ : Fin (2 ^ m)),
    ∑ i : Fin (2 ^ m), walshSign m i j₁ * walshSign m i j₂ =
      if j₁ = j₂ then ((2 ^ m : ℕ) : ℝ) else 0
  | 0, j₁, j₂ => by
      have : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
      have hj : j₁ = j₂ := Subsingleton.elim j₁ j₂
      subst hj
      simp [walshSign]
  | m + 1, j₁, j₂ => by
      let e : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ m + 2 ^ m) := finCongr (by ring)
      have hsum :
          ∑ i : Fin (2 ^ (m + 1)), walshSign (m + 1) i j₁ * walshSign (m + 1) i j₂ =
            ∑ i : Fin (2 ^ m + 2 ^ m),
              walshStep (walshSign m) i (e j₁) * walshStep (walshSign m) i (e j₂) :=
        Fintype.sum_equiv e _ _ fun i ↦ rfl
      rw [hsum, sum_walshStep_mul_right (walshSign m) (sum_walshSign_mul_right m)]
      have heq : (e j₁ = e j₂) ↔ (j₁ = j₂) := e.apply_eq_iff_eq
      have hcard : ((2 ^ m + 2 ^ m : ℕ) : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := by
        push_cast; ring
      simp only [heq, hcard]

private lemma sum_walshStep_mul_left {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ i₁ i₂, ∑ j, w i₁ j * w i₂ j = if i₁ = i₂ then (n : ℝ) else 0)
    (i₁ i₂ : Fin (n + n)) :
    ∑ j : Fin (n + n), walshStep w i₁ j * walshStep w i₂ j =
      if i₁ = i₂ then ((n + n : ℕ) : ℝ) else 0 := by
  induction i₁ using Fin.addCases <;> induction i₂ using Fin.addCases <;>
    rw [Fin.sum_univ_add] <;>
    simp only [walshStep, Fin.addCases_left, Fin.addCases_right, mul_neg, neg_mul, neg_neg,
      Finset.sum_neg_distrib, hw, Fin.castAdd_inj, Fin.natAdd_inj, castAdd_ne_natAdd,
      (castAdd_ne_natAdd _ _).symm, ↓reduceIte]
  · split_ifs <;> push_cast <;> ring
  · ring
  · ring
  · split_ifs <;> push_cast <;> ring

private lemma sum_walshSign_mul_left : ∀ (m : ℕ) (i₁ i₂ : Fin (2 ^ m)),
    ∑ j : Fin (2 ^ m), walshSign m i₁ j * walshSign m i₂ j =
      if i₁ = i₂ then ((2 ^ m : ℕ) : ℝ) else 0
  | 0, i₁, i₂ => by
      have : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
      have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
      subst hi
      simp [walshSign]
  | m + 1, i₁, i₂ => by
      let e : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ m + 2 ^ m) := finCongr (by ring)
      have hsum :
          ∑ j : Fin (2 ^ (m + 1)), walshSign (m + 1) i₁ j * walshSign (m + 1) i₂ j =
            ∑ j : Fin (2 ^ m + 2 ^ m),
              walshStep (walshSign m) (e i₁) j * walshStep (walshSign m) (e i₂) j :=
        Fintype.sum_equiv e _ _ fun j ↦ rfl
      rw [hsum, sum_walshStep_mul_left (walshSign m) (sum_walshSign_mul_left m)]
      have heq : (e i₁ = e i₂) ↔ (i₁ = i₂) := e.apply_eq_iff_eq
      have hcard : ((2 ^ m + 2 ^ m : ℕ) : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := by
        push_cast; ring
      simp only [heq, hcard]

private def walshIdx (m : ℕ) (k : Fin (2 ^ m - 1)) : Fin (2 ^ m) :=
  ⟨k.val + 1, by have := Nat.one_le_two_pow (n := m); omega⟩

private lemma sum_walshSign_idx_eq_zero (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) (k : Fin (2 ^ m - 1)) :
    ∑ j : Fin (2 ^ m), (walshSign m j (walshIdx m k) : 𝕜) = 0 := by
  have hreal : ∑ j : Fin (2 ^ m), walshSign m j (walshIdx m k) = 0 := by
    have h1 :
        ∑ j : Fin (2 ^ m), walshSign m j (walshIdx m k) =
          ∑ j : Fin (2 ^ m), walshSign m j 0 * walshSign m j (walshIdx m k) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [walshSign_zero_right, one_mul]
    rw [h1, sum_walshSign_mul_right]
    have hne : (0 : Fin (2 ^ m)) ≠ walshIdx m k := by
      intro heq
      have hval := congrArg Fin.val heq
      simp [walshIdx] at hval
    simp [hne]
  have hcast := congrArg (fun x : ℝ ↦ (x : 𝕜)) hreal
  simpa [RCLike.ofReal_sum, RCLike.ofReal_zero] using hcast

private lemma sum_walshSign_idx_mul (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) (j₁ j₂ : Fin (2 ^ m)) :
    (1 : 𝕜) + ∑ k : Fin (2 ^ m - 1),
        (walshSign m j₁ (walshIdx m k) : 𝕜) * (walshSign m j₂ (walshIdx m k) : 𝕜) =
      if j₁ = j₂ then ((2 ^ m : ℕ) : 𝕜) else 0 := by
  have hreal :
      (1 : ℝ) + ∑ k : Fin (2 ^ m - 1),
          walshSign m j₁ (walshIdx m k) * walshSign m j₂ (walshIdx m k) =
        if j₁ = j₂ then ((2 ^ m : ℕ) : ℝ) else 0 := by
    have hpow : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
    let e : Fin ((2 ^ m - 1) + 1) ≃ Fin (2 ^ m) := finCongr hpow
    have hsum :
        ∑ r : Fin (2 ^ m), walshSign m j₁ r * walshSign m j₂ r =
          ∑ r : Fin ((2 ^ m - 1) + 1), walshSign m j₁ (e r) * walshSign m j₂ (e r) :=
      (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [← sum_walshSign_mul_left m j₁ j₂, hsum, Fin.sum_univ_succ]
    have he0 : e 0 = 0 := Fin.ext rfl
    have hesucc : ∀ k : Fin (2 ^ m - 1), e k.succ = walshIdx m k := fun k ↦ Fin.ext rfl
    rw [he0, walshSign_zero_right, walshSign_zero_right, one_mul]
    simp_rw [hesucc]
  have hcast := congrArg (fun x : ℝ ↦ (x : 𝕜)) hreal
  split_ifs at hcast ⊢ with hj
  · rw [RCLike.ofReal_add, RCLike.ofReal_one, RCLike.ofReal_sum, RCLike.ofReal_natCast] at hcast
    simpa [RCLike.ofReal_mul] using hcast
  · rw [RCLike.ofReal_add, RCLike.ofReal_one, RCLike.ofReal_sum, RCLike.ofReal_zero] at hcast
    simpa [RCLike.ofReal_mul] using hcast

/-! ### Finite-codimension subspaces and almost-orthogonal complements -/

private lemma not_finiteDimensional_iInf_ker {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) {R : ℕ} (h : Fin R → X →ₗ[𝕜] 𝕜) :
    ¬ FiniteDimensional 𝕜 (⨅ r : Fin R, LinearMap.ker (h r) : Submodule 𝕜 X) := by
  intro hker
  let F : X →ₗ[𝕜] (Fin R → 𝕜) := LinearMap.pi h
  have hkerF : LinearMap.ker F = ⨅ r : Fin R, LinearMap.ker (h r) := LinearMap.ker_pi h
  have : FiniteDimensional 𝕜 (LinearMap.ker F) := hkerF ▸ hker
  have : FiniteDimensional 𝕜 (X ⧸ LinearMap.ker F) :=
    F.quotKerEquivRange.symm.finiteDimensional
  exact hX (Module.Finite.of_submodule_quotient (LinearMap.ker F))

private lemma exists_nonzero_mem_iInf_ker {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) {N : ℕ} (f : Fin N → X →ₗ[𝕜] 𝕜) :
    ∃ w : X, w ≠ 0 ∧ ∀ i : Fin N, f i w = 0 := by
  have hnotfin := not_finiteDimensional_iInf_ker hX f
  have hne : (⨅ i : Fin N, LinearMap.ker (f i) : Submodule 𝕜 X) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hnotfin
    exact hnotfin inferInstance
  obtain ⟨⟨w, hw_mem⟩, hw_ne⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hne)
  refine ⟨w, Subtype.coe_ne_coe.mpr hw_ne, fun i ↦ ?_⟩
  exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw_mem i)

private lemma exists_almost_orthogonal_ker {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (E' : Submodule 𝕜 X) [FiniteDimensional 𝕜 E'] :
    ∃ (R : ℕ) (h : Fin R → StrongDual 𝕜 X),
      ∀ w : X, (∀ r : Fin R, h r w = 0) → ∀ z ∈ E', (19 / 39 : ℝ) * ‖w‖ ≤ ‖w + z‖ := by
  classical
  have hcomp : IsCompact (Metric.sphere (0 : E') 1) := isCompact_sphere (0 : E') 1
  have hcov : Metric.sphere (0 : E') 1 ⊆ ⋃ z ∈ Metric.sphere (0 : E') 1, Metric.ball z (1 / 20) :=
    fun z hz ↦ Set.mem_biUnion hz (Metric.mem_ball_self (by norm_num))
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hcomp.elim_finite_subcover_image
    (fun z _ ↦ Metric.isOpen_ball) hcov
  let tFin : Finset ↥E' := ht_fin.toFinset
  let R := tFin.card
  let eFin : Fin R ≃ tFin := (Finset.equivFin tFin).symm
  have hz_norm : ∀ r : Fin R, ‖((eFin r : E') : X)‖ = 1 := by
    intro r
    have hmem_t : ((eFin r : E') : E') ∈ t := ht_fin.mem_toFinset.mp (eFin r).2
    have hmem : (eFin r : E') ∈ Metric.sphere (0 : E') 1 := ht_sub hmem_t
    simpa [Metric.mem_sphere, dist_zero_right] using hmem
  have hex : ∀ r : Fin R, ∃ g : StrongDual 𝕜 X,
      ‖g‖ = 1 ∧ g ((eFin r : E') : X) = 1 := by
    intro r
    obtain ⟨g, hg1, hg2⟩ := exists_dual_vector 𝕜 ((eFin r : E') : X) (by rw [hz_norm r]; norm_num)
    refine ⟨g, hg1, ?_⟩
    simpa [hz_norm r] using hg2
  choose h hh_norm hh_val using hex
  refine ⟨R, h, fun w hw z hz ↦ ?_⟩
  by_cases hle : ‖z‖ ≤ (20 / 39 : ℝ) * ‖w‖
  · have htri : ‖w‖ ≤ ‖w + z‖ + ‖z‖ := by
      calc ‖w‖ = ‖(w + z) - z‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖w + z‖ + ‖z‖ := norm_sub_le _ _
    linarith
  · push Not at hle
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hle
    let zhat : E' := ((‖z‖⁻¹ : ℝ) : 𝕜) • ⟨z, hz⟩
    have hzhat_mem : zhat ∈ Metric.sphere (0 : E') 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.mpr hz_pos.le)]
      change ‖z‖⁻¹ * ‖z‖ = 1
      exact inv_mul_cancel₀ hz_pos.ne'
    have hzhat_cov := ht_cov hzhat_mem
    simp only [Set.mem_iUnion, exists_prop] at hzhat_cov
    obtain ⟨u, hu_mem, hu_ball⟩ := hzhat_cov
    have hu_fin : u ∈ tFin := ht_fin.mem_toFinset.mpr hu_mem
    let r : Fin R := eFin.symm ⟨u, hu_fin⟩
    have hr_eq : (eFin r : E') = u := congrArg Subtype.val (eFin.apply_symm_apply ⟨u, hu_fin⟩)
    have hdist : ‖(zhat : X) - ((eFin r : E') : X)‖ < 1 / 20 := by
      rw [hr_eq]
      simpa [Metric.mem_ball, dist_eq_norm, Submodule.coe_sub] using hu_ball
    have heval : h r (w + z) = (‖z‖ : 𝕜) * (1 + h r ((zhat : X) - ((eFin r : E') : X))) := by
      rw [map_add, hw r, zero_add]
      have hz_eq : z = (‖z‖ : 𝕜) • (zhat : X) := by
        simp only [zhat, Submodule.coe_smul, smul_smul, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ hz_pos.ne', RCLike.ofReal_one, one_smul]
      conv_lhs => rw [hz_eq, map_smul, smul_eq_mul]
      congr 1
      rw [map_sub, hh_val r]
      ring
    have herr : ‖h r ((zhat : X) - ((eFin r : E') : X))‖ < 1 / 20 := by
      calc ‖h r ((zhat : X) - ((eFin r : E') : X))‖
          ≤ ‖h r‖ * ‖(zhat : X) - ((eFin r : E') : X)‖ := (h r).le_opNorm _
        _ = 1 * ‖(zhat : X) - ((eFin r : E') : X)‖ := by rw [hh_norm r]
        _ < 1 / 20 := by linarith
    have hlow : (19 / 20 : ℝ) ≤ ‖1 + h r ((zhat : X) - ((eFin r : E') : X))‖ := by
      have htri : (1 : ℝ) ≤ ‖1 + h r ((zhat : X) - ((eFin r : E') : X))‖ +
          ‖h r ((zhat : X) - ((eFin r : E') : X))‖ := by
        calc (1 : ℝ) = ‖(1 : 𝕜)‖ := by simp
          _ = ‖(1 + h r ((zhat : X) - ((eFin r : E') : X))) -
                h r ((zhat : X) - ((eFin r : E') : X))‖ := by ring_nf
          _ ≤ ‖1 + h r ((zhat : X) - ((eFin r : E') : X))‖ +
                ‖h r ((zhat : X) - ((eFin r : E') : X))‖ := norm_sub_le _ _
      linarith
    have hnorm_eval : (19 / 20 : ℝ) * ‖z‖ ≤ ‖w + z‖ := by
      calc (19 / 20 : ℝ) * ‖z‖
          = ‖z‖ * (19 / 20 : ℝ) := mul_comm _ _
        _ ≤ ‖z‖ * ‖1 + h r ((zhat : X) - ((eFin r : E') : X))‖ :=
            mul_le_mul_of_nonneg_left hlow hz_pos.le
        _ = ‖(‖z‖ : 𝕜)‖ * ‖1 + h r ((zhat : X) - ((eFin r : E') : X))‖ := by
            rw [RCLike.norm_ofReal, abs_of_nonneg hz_pos.le]
        _ = ‖h r (w + z)‖ := by rw [heval, norm_mul]
        _ ≤ ‖h r‖ * ‖w + z‖ := (h r).le_opNorm _
        _ = ‖w + z‖ := by rw [hh_norm r, one_mul]
    linarith

private lemma exists_dual_vanishing_on_fin {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {N : ℕ} (e : Fin N → X) (f : Fin N → StrongDual 𝕜 X)
    (hf : ∀ i j : Fin N, f i (e j) = if i = j then 1 else 0)
    (v₀ : X) (hv₀_ne : v₀ ≠ 0) (hv₀_ker : ∀ i : Fin N, f i v₀ = 0) :
    ∃ φ₀ : StrongDual 𝕜 X, (∀ i : Fin N, φ₀ (e i) = 0) ∧ φ₀ v₀ = 1 := by
  let Φ : (Fin N → 𝕜) × 𝕜 →ₗ[𝕜] X :=
    { toFun := fun p ↦ (∑ i : Fin N, p.1 i • e i) + p.2 • v₀
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum, smul_smul, smul_add]
        rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨z, c⟩ hp
    have hz : z = 0 := by
      ext i
      have hfi := congrArg (f i) hp
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
        hf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        hv₀_ker i, add_zero, map_zero] at hfi
      exact hfi
    have hc : c = 0 := by
      have hp' := hp
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hz, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero, zero_add, smul_eq_zero] at hp'
      exact hp'.resolve_right hv₀_ne
    ext <;> simp [hz, hc]
  let eqv := LinearEquiv.ofInjective Φ hΦ_inj
  let M₀ := LinearMap.range Φ
  have : FiniteDimensional 𝕜 M₀ := eqv.finiteDimensional
  let ψ₀ : StrongDual 𝕜 M₀ :=
    ((LinearMap.snd 𝕜 (Fin N → 𝕜) 𝕜).comp eqv.symm.toLinearMap).toContinuousLinearMap
  obtain ⟨φ₀, hφ₀_ext, _⟩ := exists_extension_norm_eq M₀ ψ₀
  refine ⟨φ₀, fun i ↦ ?_, ?_⟩
  · have hei : e i = Φ (Pi.single i 1, 0) := by
      simp [Φ, Pi.single_apply]
    have hmem : e i ∈ M₀ := ⟨(Pi.single i 1, 0), hei.symm⟩
    have hsub : (⟨e i, hmem⟩ : M₀) = eqv (Pi.single i 1, 0) := Subtype.ext hei
    calc φ₀ (e i) = ψ₀ ⟨e i, hmem⟩ := hφ₀_ext ⟨e i, hmem⟩
      _ = (LinearMap.snd 𝕜 (Fin N → 𝕜) 𝕜) (eqv.symm (eqv (Pi.single i 1, 0))) := by
          rw [hsub]; rfl
      _ = 0 := by simp
  · have hv : v₀ = Φ (0, 1) := by simp [Φ]
    have hmem : v₀ ∈ M₀ := ⟨(0, 1), hv.symm⟩
    have hsub : (⟨v₀, hmem⟩ : M₀) = eqv (0, 1) := Subtype.ext hv
    calc φ₀ v₀ = ψ₀ ⟨v₀, hmem⟩ := hφ₀_ext ⟨v₀, hmem⟩
      _ = (LinearMap.snd 𝕜 (Fin N → 𝕜) 𝕜) (eqv.symm (eqv (0, 1))) := by
          rw [hsub]; rfl
      _ = 1 := by simp

/-! ### Core Walsh-block construction -/

private structure WalshBlockData {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {N : ℕ} (e : Fin N → X) (f : Fin N → StrongDual 𝕜 X)
    (v₀ : X) (φ₀ : StrongDual 𝕜 X) (m : ℕ) (α : 𝕜) where
  e_new : Fin (2 ^ m) → X
  M₀ : Submodule 𝕜 X
  h_M₀ : Fin (2 ^ m) → StrongDual 𝕜 M₀
  c_M₀ : StrongDual 𝕜 M₀
  norm_e_new : ∀ j, ‖e_new j‖ ≤ 21 / 10
  sum_e_new : ∑ j, e_new j = ((2 ^ m : ℕ) : 𝕜) • (α • v₀)
  f_e_new : ∀ i j, f i (e_new j) = 0
  φ₀_e_new : ∀ j', φ₀ (e_new j') = α
  e_mem : ∀ i, e i ∈ M₀
  e_new_mem : ∀ j, e_new j ∈ M₀
  norm_h_M₀ : ∀ j, ‖h_M₀ j‖ ≤ 130 / 57
  norm_c_M₀ : ‖c_M₀‖ ≤ ‖φ₀‖
  h_M₀_e : ∀ j i, h_M₀ j ⟨e i, e_mem i⟩ = 0
  c_M₀_e : ∀ i, c_M₀ ⟨e i, e_mem i⟩ = 0
  c_M₀_e_new : ∀ j', c_M₀ ⟨e_new j', e_new_mem j'⟩ = α
  h_M₀_e_new : ∀ j j',
    h_M₀ j ⟨e_new j', e_new_mem j'⟩ =
      ((2 ^ m : ℕ) : 𝕜)⁻¹ * (((if j = j' then (2 ^ m : ℕ) else 0) : 𝕜) - 1)
  sum_h_M₀_e_new : ∀ j', ∑ j, h_M₀ j ⟨e_new j', e_new_mem j'⟩ = 0

private lemma exists_walsh_block_data {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) {N : ℕ}
    (e : Fin N → X) (f : Fin N → StrongDual 𝕜 X)
    (hf : ∀ i j : Fin N, f i (e j) = if i = j then 1 else 0)
    (v₀ : X) (hv₀_ker : ∀ i : Fin N, f i v₀ = 0)
    (φ₀ : StrongDual 𝕜 X) (hφ₀_e : ∀ i : Fin N, φ₀ (e i) = 0) (hφ₀_v₀ : φ₀ v₀ = 1)
    (m : ℕ) (α : 𝕜) (hm_v₀ : ‖α‖ * ‖v₀‖ ≤ 1) :
    Nonempty (WalshBlockData e f v₀ φ₀ m α) := by
  classical
  let K : ℕ := 2 ^ m - 1
  let E' : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range e ∪ {v₀})
  have : FiniteDimensional 𝕜 E' := FiniteDimensional.span_of_finite 𝕜
    (Set.Finite.union (Set.finite_range e) (Set.finite_singleton v₀))
  obtain ⟨R, h_orth, hh_orth⟩ := exists_almost_orthogonal_ker E'
  let g₁ : Fin (N + 1) → StrongDual 𝕜 X := Fin.snoc f φ₀
  let g₂ : Fin (N + 1 + R) → StrongDual 𝕜 X := Fin.append g₁ h_orth
  let allKer : Fin (N + 1 + R) → X →ₗ[𝕜] 𝕜 := fun q ↦ (g₂ q : X →ₗ[𝕜] 𝕜)
  let W : Submodule 𝕜 X := iInf (fun q : Fin (N + 1 + R) ↦ LinearMap.ker (allKer q))
  have hW_notfin : ¬ FiniteDimensional 𝕜 W := not_finiteDimensional_iInf_ker hX allKer
  obtain ⟨T₀, hT₀⟩ := TauCeti.exists_almost_euclidean_embedding_rclike
    (𝕜 := 𝕜) (X := W) hW_notfin K (by norm_num : (0 : ℝ) < 1 / 10)
  let T : EuclideanSpace 𝕜 (Fin K) →L[𝕜] X := W.subtypeL.comp T₀
  have hT_bounds : ∀ a : EuclideanSpace 𝕜 (Fin K),
      (9 / 10 : ℝ) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (11 / 10 : ℝ) * ‖a‖ := by
    intro a
    have h := hT₀ a
    change (1 - 1 / 10 : ℝ) * ‖a‖ ≤ ‖(T₀ a : X)‖ ∧ ‖(T₀ a : X)‖ ≤ (1 + 1 / 10 : ℝ) * ‖a‖ at h
    norm_num at h
    exact h
  have hT_mem : ∀ a : EuclideanSpace 𝕜 (Fin K), T a ∈ W := fun a ↦ (T₀ a).2
  have hT_f : ∀ i : Fin N, ∀ a, f i (T a) = 0 := by
    intro i a
    have hq := LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp (hT_mem a) (Fin.castAdd R i.castSucc))
    simpa [allKer, g₂, g₁, Fin.append_left, Fin.snoc_castSucc] using hq
  have hT_φ₀ : ∀ a, φ₀ (T a) = 0 := by
    intro a
    have hq := LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp (hT_mem a) (Fin.castAdd R (Fin.last N)))
    simpa [allKer, g₂, g₁, Fin.append_left, Fin.snoc_last] using hq
  have hT_orth : ∀ q : Fin R, ∀ a, h_orth q (T a) = 0 := by
    intro q a
    have hq := LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp (hT_mem a) (Fin.natAdd (N + 1) q))
    simpa [allKer, g₂, Fin.append_right] using hq
  let r : ℝ := √((2 ^ m : ℕ) : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = ((2 ^ m : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hr_inv_sq : (r⁻¹ : ℝ) * r⁻¹ = ((2 ^ m : ℕ) : ℝ)⁻¹ := by
    rw [← mul_inv, ← sq, hr_sq]
  let bVec : Fin (2 ^ m) → EuclideanSpace 𝕜 (Fin K) := fun j ↦
    ∑ k : Fin K, (walshSign m j (walshIdx m k) : 𝕜) • EuclideanSpace.single k 1
  have hbVec_apply : ∀ j k, (bVec j) k = (walshSign m j (walshIdx m k) : 𝕜) := by
    intro j k
    simp [bVec, EuclideanSpace.single, Pi.single_apply, RCLike.ofReal_alg]
  have hbVec_norm : ∀ j, ‖bVec j‖ ≤ r := by
    intro j
    have hsq : ‖bVec j‖ ^ 2 ≤ r ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, hr_sq]
      simp_rw [hbVec_apply, norm_walshSign_coe 𝕜, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (Nat.sub_le _ _)
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr_pos.le] at habs
  let e_new : Fin (2 ^ m) → X := fun j ↦
    α • v₀ + ((r⁻¹ : ℝ) : 𝕜) • T (bVec j)
  have he_norm : ∀ j, ‖e_new j‖ ≤ 21 / 10 := by
    intro j
    have h1 : ‖α • v₀‖ ≤ 1 := by
      rw [norm_smul]
      exact hm_v₀
    have h2 : ‖((r⁻¹ : ℝ) : 𝕜) • T (bVec j)‖ ≤ 11 / 10 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      calc r⁻¹ * ‖T (bVec j)‖
          ≤ r⁻¹ * ((11 / 10 : ℝ) * ‖bVec j‖) :=
            mul_le_mul_of_nonneg_left (hT_bounds (bVec j)).2 (inv_nonneg.mpr hr_pos.le)
        _ ≤ r⁻¹ * ((11 / 10 : ℝ) * r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbVec_norm j) (by norm_num))
              (inv_nonneg.mpr hr_pos.le)
        _ = 11 / 10 := by field_simp [hr_pos.ne']
    exact (norm_add_le _ _).trans (by linarith)
  have hsum_bVec : ∑ j : Fin (2 ^ m), bVec j = 0 := by
    ext k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_zero, Finset.sum_apply, Pi.zero_apply]
    simp_rw [hbVec_apply]
    exact sum_walshSign_idx_eq_zero 𝕜 m k
  have hsum_e_new : ∑ j : Fin (2 ^ m), e_new j = ((2 ^ m : ℕ) : 𝕜) • (α • v₀) := by
    have hsum_T : ∑ j : Fin (2 ^ m), ((r⁻¹ : ℝ) : 𝕜) • T (bVec j) = 0 := by
      rw [← Finset.smul_sum, ← map_sum, hsum_bVec, map_zero, smul_zero]
    simp only [e_new, Finset.sum_add_distrib, hsum_T, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜 (2 ^ m) (α • v₀)]
  have hf_e_new : ∀ i j, f i (e_new j) = 0 := by
    intro i j
    simp [e_new, hv₀_ker i, hT_f i]
  have hφ₀_e_new : ∀ j', φ₀ (e_new j') = α := by
    intro j'
    simp [e_new, hφ₀_v₀, hT_φ₀]
  let Φ : (Fin N → 𝕜) × 𝕜 × EuclideanSpace 𝕜 (Fin K) →ₗ[𝕜] X :=
    { toFun := fun p ↦ (∑ i : Fin N, p.1 i • e i) + p.2.1 • v₀ + T p.2.2
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          map_add]
        abel
      map_smul' := fun c p ↦ by
        rcases p with ⟨z, d, a⟩
        have h1 : (c • (z, d, a)).1 = c • z := rfl
        have h2 : (c • (z, d, a)).2.1 = c • d := rfl
        have h3 : (c • (z, d, a)).2.2 = c • a := rfl
        dsimp only
        rw [h1, h2, h3, map_smul]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul,
          smul_add] }
  have h_norm_a : ∀ z c a, ‖a‖ ≤ (130 / 57 : ℝ) * ‖Φ (z, c, a)‖ := by
    intro z c a
    let z' : X := (∑ i : Fin N, z i • e i) + c • v₀
    have hz'_mem : z' ∈ E' := by
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
    have h_orth_bound := hh_orth (T a) (fun q ↦ hT_orth q a) z' hz'_mem
    have hΦ_eq : T a + z' = Φ (z, c, a) := by simp [Φ, z', add_comm]
    rw [hΦ_eq] at h_orth_bound
    have h_low := (hT_bounds a).1
    linarith
  have h_norm_c : ∀ z c a, ‖c‖ ≤ ‖φ₀‖ * ‖Φ (z, c, a)‖ := by
    intro z c a
    have hφ_eval : φ₀ (Φ (z, c, a)) = c := by
      simp [Φ, hφ₀_e, hφ₀_v₀, hT_φ₀]
    calc ‖c‖ = ‖φ₀ (Φ (z, c, a))‖ := by rw [hφ_eval]
      _ ≤ ‖φ₀‖ * ‖Φ (z, c, a)‖ := φ₀.le_opNorm _
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨z, c, a⟩ hp
    have hz : z = 0 := by
      ext i
      have hfi := congrArg (f i) hp
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
        hf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        hv₀_ker i, hT_f i, add_zero, map_zero] at hfi
      exact hfi
    have hc : c = 0 := by
      have hnc := h_norm_c z c a
      rw [hp, norm_zero, mul_zero] at hnc
      exact norm_le_zero_iff.mp hnc
    have ha : a = 0 := by
      have hna := h_norm_a z c a
      rw [hp, norm_zero, mul_zero] at hna
      exact norm_le_zero_iff.mp hna
    ext <;> simp [hz, hc, ha]
  let eqv := LinearEquiv.ofInjective Φ hΦ_inj
  let M₀ := LinearMap.range Φ
  have : FiniteDimensional 𝕜 M₀ := eqv.finiteDimensional
  let h_dom : Fin (2 ^ m) → (Fin N → 𝕜) × 𝕜 × EuclideanSpace 𝕜 (Fin K) →ₗ[𝕜] 𝕜 := fun j ↦
    { toFun := fun p ↦ ((r⁻¹ : ℝ) : 𝕜) * ∑ k : Fin K, (walshSign m j (walshIdx m k) : 𝕜) * p.2.2 k
      map_add' := fun p q ↦ by
        simp only [Prod.snd_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c p ↦ by
        rcases p with ⟨z, d, a⟩
        have h3 : (c • (z, d, a)).2.2 = c • a := rfl
        dsimp only
        rw [h3]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring }
  let h_M₀ : Fin (2 ^ m) → StrongDual 𝕜 M₀ := fun j ↦
    ((h_dom j).comp eqv.symm.toLinearMap).toContinuousLinearMap
  let c_dom : (Fin N → 𝕜) × 𝕜 × EuclideanSpace 𝕜 (Fin K) →ₗ[𝕜] 𝕜 :=
    { toFun := fun p ↦ p.2.1
      map_add' := fun p q ↦ rfl
      map_smul' := fun c p ↦ rfl }
  let c_M₀ : StrongDual 𝕜 M₀ := (c_dom.comp eqv.symm.toLinearMap).toContinuousLinearMap
  have h_mem_Φ : ∀ p, Φ p ∈ M₀ := fun p ↦ ⟨p, rfl⟩
  have h_M₀_apply : ∀ j p, h_M₀ j ⟨Φ p, h_mem_Φ p⟩ = h_dom j p := by
    intro j p
    have hsub : (⟨Φ p, h_mem_Φ p⟩ : M₀) = eqv p := rfl
    change (h_dom j) (eqv.symm ⟨Φ p, h_mem_Φ p⟩) = h_dom j p
    rw [hsub, eqv.symm_apply_apply]
  have c_M₀_apply : ∀ p, c_M₀ ⟨Φ p, h_mem_Φ p⟩ = p.2.1 := by
    intro p
    have hsub : (⟨Φ p, h_mem_Φ p⟩ : M₀) = eqv p := rfl
    change c_dom (eqv.symm ⟨Φ p, h_mem_Φ p⟩) = p.2.1
    rw [hsub, eqv.symm_apply_apply]
    rfl
  have hnorm_h_M₀ : ∀ j, ‖h_M₀ j‖ ≤ 130 / 57 := by
    intro j
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    obtain ⟨⟨z, c, a⟩, hx⟩ := x.2
    have hx' : x = ⟨Φ (z, c, a), h_mem_Φ (z, c, a)⟩ := Subtype.ext hx.symm
    rw [hx', h_M₀_apply]
    have hcs_sq : (∑ k : Fin K, ‖a k‖) ^ 2 ≤ (r * ‖a‖) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin K ↦ (1 : ℝ)) (fun k ↦ ‖a k‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← PiLp.norm_sq_eq_of_L2] at hcs
      have hK_le : (K : ℝ) ≤ r ^ 2 := by
        rw [hr_sq]
        exact Nat.cast_le.mpr (Nat.sub_le _ _)
      calc (∑ k : Fin K, ‖a k‖) ^ 2 ≤ (K : ℝ) * ‖a‖ ^ 2 := hcs
        _ ≤ r ^ 2 * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
        _ = (r * ‖a‖) ^ 2 := by ring
    have hcs : ∑ k : Fin K, ‖a k‖ ≤ r * ‖a‖ := by
      have habs := sq_le_sq.mp hcs_sq
      rwa [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        abs_of_nonneg (mul_nonneg hr_pos.le (norm_nonneg _))] at habs
    have hsum_norm : ‖∑ k : Fin K, (walshSign m j (walshIdx m k) : 𝕜) * a k‖ ≤ r * ‖a‖ := by
      calc ‖∑ k : Fin K, (walshSign m j (walshIdx m k) : 𝕜) * a k‖
          ≤ ∑ k : Fin K, ‖(walshSign m j (walshIdx m k) : 𝕜) * a k‖ := norm_sum_le _ _
        _ = ∑ k : Fin K, ‖a k‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_mul, norm_walshSign_coe 𝕜, one_mul]
        _ ≤ r * ‖a‖ := hcs
    calc ‖h_dom j (z, c, a)‖
        = ‖((r⁻¹ : ℝ) : 𝕜)‖ * ‖∑ k : Fin K, (walshSign m j (walshIdx m k) : 𝕜) * a k‖ :=
          norm_mul _ _
      _ = r⁻¹ * ‖∑ k : Fin K, (walshSign m j (walshIdx m k) : 𝕜) * a k‖ := by
          rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      _ ≤ r⁻¹ * (r * ‖a‖) :=
          mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hr_pos.le)
      _ = ‖a‖ := by field_simp [hr_pos.ne']
      _ ≤ (130 / 57 : ℝ) * ‖Φ (z, c, a)‖ := h_norm_a z c a
      _ = (130 / 57 : ℝ) * ‖(⟨Φ (z, c, a), h_mem_Φ (z, c, a)⟩ : M₀)‖ := rfl
  have hnorm_c_M₀ : ‖c_M₀‖ ≤ ‖φ₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    obtain ⟨⟨z, c, a⟩, hx⟩ := x.2
    have hx' : x = ⟨Φ (z, c, a), h_mem_Φ (z, c, a)⟩ := Subtype.ext hx.symm
    rw [hx', c_M₀_apply]
    exact h_norm_c z c a
  have he_repr : ∀ i : Fin N, e i = Φ (Pi.single i 1, 0, 0) := fun i ↦ by
    simp [Φ, Pi.single_apply]
  have he_new_repr : ∀ j' : Fin (2 ^ m),
      e_new j' = Φ (0, α, ((r⁻¹ : ℝ) : 𝕜) • bVec j') := fun j' ↦ by
    simp [Φ, e_new, map_smul]
  have he_mem : ∀ i, e i ∈ M₀ := fun i ↦ ⟨(Pi.single i 1, 0, 0), (he_repr i).symm⟩
  have he_new_mem : ∀ j', e_new j' ∈ M₀ :=
    fun j' ↦ ⟨(0, α, ((r⁻¹ : ℝ) : 𝕜) • bVec j'), (he_new_repr j').symm⟩
  have hh_M₀_e : ∀ j i, h_M₀ j ⟨e i, he_mem i⟩ = 0 := by
    intro j i
    have hsub : (⟨e i, he_mem i⟩ : M₀) = ⟨Φ (Pi.single i 1, 0, 0), h_mem_Φ _⟩ :=
      Subtype.ext (he_repr i)
    rw [hsub, h_M₀_apply]
    simp [h_dom]
  have hc_M₀_e : ∀ i, c_M₀ ⟨e i, he_mem i⟩ = 0 := by
    intro i
    have hsub : (⟨e i, he_mem i⟩ : M₀) = ⟨Φ (Pi.single i 1, 0, 0), h_mem_Φ _⟩ :=
      Subtype.ext (he_repr i)
    rw [hsub, c_M₀_apply]
  have hc_M₀_e_new : ∀ j', c_M₀ ⟨e_new j', he_new_mem j'⟩ = α := by
    intro j'
    have hsub : (⟨e_new j', he_new_mem j'⟩ : M₀) =
        ⟨Φ (0, α, ((r⁻¹ : ℝ) : 𝕜) • bVec j'), h_mem_Φ _⟩ :=
      Subtype.ext (he_new_repr j')
    rw [hsub, c_M₀_apply]
  have hh_M₀_e_new : ∀ j j',
      h_M₀ j ⟨e_new j', he_new_mem j'⟩ =
        ((2 ^ m : ℕ) : 𝕜)⁻¹ * (((if j = j' then (2 ^ m : ℕ) else 0) : 𝕜) - 1) := by
    intro j j'
    have hsub : (⟨e_new j', he_new_mem j'⟩ : M₀) =
        ⟨Φ (0, α, ((r⁻¹ : ℝ) : 𝕜) • bVec j'), h_mem_Φ _⟩ :=
      Subtype.ext (he_new_repr j')
    rw [hsub, h_M₀_apply]
    dsimp only [h_dom, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [PiLp.smul_apply, hbVec_apply, smul_eq_mul]
    have hpull :
        ((r⁻¹ : ℝ) : 𝕜) * ∑ k : Fin K,
            (walshSign m j (walshIdx m k) : 𝕜) *
              (((r⁻¹ : ℝ) : 𝕜) * (walshSign m j' (walshIdx m k) : 𝕜)) =
          (((r⁻¹ * r⁻¹ : ℝ) : 𝕜)) * ∑ k : Fin K,
            (walshSign m j (walshIdx m k) : 𝕜) * (walshSign m j' (walshIdx m k) : 𝕜) := by
      simp only [Finset.mul_sum, RCLike.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hpull, hr_inv_sq, RCLike.ofReal_inv, RCLike.ofReal_natCast]
    have hsum_id := sum_walshSign_idx_mul 𝕜 m j j'
    have hsub_id :
        ∑ k : Fin K, (walshSign m j (walshIdx m k) : 𝕜) * (walshSign m j' (walshIdx m k) : 𝕜) =
          (if j = j' then ((2 ^ m : ℕ) : 𝕜) else 0) - 1 := by
      linear_combination hsum_id
    rw [hsub_id]
  have hsum_h_M₀_e_new : ∀ j', ∑ j, h_M₀ j ⟨e_new j', he_new_mem j'⟩ = 0 := by
    intro j'
    simp_rw [hh_M₀_e_new]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsum_ite :
        (∑ j : Fin (2 ^ m), (if j = j' then ((2 ^ m : ℕ) : 𝕜) else 0)) =
          ((2 ^ m : ℕ) : 𝕜) := by
      rw [Finset.sum_eq_single j' (fun j _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ j') h)]
      simp
    rw [hsum_ite, sub_self, mul_zero]
  exact ⟨{
      e_new := e_new
      M₀ := M₀
      h_M₀ := h_M₀
      c_M₀ := c_M₀
      norm_e_new := he_norm
      sum_e_new := hsum_e_new
      f_e_new := hf_e_new
      φ₀_e_new := hφ₀_e_new
      e_mem := he_mem
      e_new_mem := he_new_mem
      norm_h_M₀ := hnorm_h_M₀
      norm_c_M₀ := hnorm_c_M₀
      h_M₀_e := hh_M₀_e
      c_M₀_e := hc_M₀_e
      c_M₀_e_new := hc_M₀_e_new
      h_M₀_e_new := hh_M₀_e_new
      sum_h_M₀_e_new := hsum_h_M₀_e_new }⟩

/-! ### Primal and dual block extension steps -/

private lemma primalBlockStep {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) {N : ℕ}
    (e : Fin N → X) (f : Fin N → StrongDual 𝕜 X)
    (hf : ∀ i j : Fin N, f i (e j) = if i = j then 1 else 0)
    (v₀ : X) (hv₀_norm : ‖v₀‖ = 1) (hv₀_ker : ∀ i : Fin N, f i v₀ = 0) :
    ∃ (m : ℕ) (e_new : Fin (2 ^ m) → X) (f_new : Fin (2 ^ m) → StrongDual 𝕜 X),
      1 ≤ m ∧
      (∀ j, ‖e_new j‖ ≤ 3) ∧
      (∀ j, ‖f_new j‖ ≤ 5) ∧
      (∀ j i, f_new j (e i) = 0) ∧
      (∀ i j, f i (e_new j) = 0) ∧
      (∀ j₁ j₂, f_new j₁ (e_new j₂) = if j₁ = j₂ then 1 else 0) ∧
      ∑ j, e_new j = ((2 ^ m : ℕ) : 𝕜) • v₀ := by
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀_norm
  obtain ⟨φ₀, hφ₀_e, hφ₀_v₀⟩ := exists_dual_vanishing_on_fin e f hf v₀ hv₀_ne hv₀_ker
  have hm_exists : ∃ m : ℕ, 1 ≤ m ∧ ((2 ^ m : ℕ) : ℝ)⁻¹ * ‖φ₀‖ ≤ 1 / 4 := by
    by_cases hφ0 : ‖φ₀‖ = 0
    · exact ⟨1, le_rfl, by simp [hφ0]⟩
    · have hpos : 0 < min (1 / 2 : ℝ) ((4 * ‖φ₀‖)⁻¹) :=
        lt_min (by norm_num) (inv_pos.mpr (mul_pos (by norm_num) (lt_of_le_of_ne (norm_nonneg _)
          (Ne.symm hφ0))))
      obtain ⟨m, hm_lt⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
      have hm1 : 1 ≤ m := by
        by_contra! hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        have hlt1 : (1 : ℝ) < 1 / 2 :=
          lt_of_le_of_lt (by norm_num) (lt_of_lt_of_le hm_lt (min_le_left _ _))
        norm_num at hlt1
      have hm_le : ((2 ^ m : ℕ) : ℝ)⁻¹ * ‖φ₀‖ ≤ 1 / 4 := by
        have hpow_eq : ((2 ^ m : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) ^ m := by
          push_cast; rw [one_div, inv_pow]
        have h2 : (1 / 2 : ℝ) ^ m ≤ (4 * ‖φ₀‖)⁻¹ :=
          (lt_of_lt_of_le hm_lt (min_le_right _ _)).le
        rw [hpow_eq]
        calc (1 / 2 : ℝ) ^ m * ‖φ₀‖
            ≤ (4 * ‖φ₀‖)⁻¹ * ‖φ₀‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ = 1 / 4 := by field_simp [hφ0]
      exact ⟨m, hm1, hm_le⟩
  obtain ⟨m, hm1, hm_φ₀⟩ := hm_exists
  have hm_v₀ : ‖(1 : 𝕜)‖ * ‖v₀‖ ≤ 1 := by simp [hv₀_norm]
  obtain ⟨d⟩ := exists_walsh_block_data hX e f hf v₀ hv₀_ker φ₀ hφ₀_e hφ₀_v₀ m (1 : 𝕜) hm_v₀
  let g : Fin (2 ^ m) → StrongDual 𝕜 d.M₀ := fun j ↦
    (((2 ^ m : ℕ) : 𝕜)⁻¹) • d.c_M₀ + d.h_M₀ j
  have hg_norm : ∀ j, ‖g j‖ ≤ 5 := by
    intro j
    have h1 : ‖(((2 ^ m : ℕ) : 𝕜)⁻¹) • d.c_M₀‖ ≤ 1 / 4 := by
      rw [norm_smul, norm_inv, RCLike.norm_natCast]
      exact (mul_le_mul_of_nonneg_left d.norm_c_M₀ (by positivity)).trans hm_φ₀
    exact (norm_add_le _ _).trans (by linarith [d.norm_h_M₀ j])
  have hex : ∀ j : Fin (2 ^ m), ∃ f' : StrongDual 𝕜 X,
      (∀ x : d.M₀, f' x = g j x) ∧ ‖f'‖ = ‖g j‖ :=
    fun j ↦ exists_extension_norm_eq d.M₀ (g j)
  choose f_new hf_ext hf_norm_eq using hex
  refine ⟨m, d.e_new, f_new, hm1, fun j ↦ (d.norm_e_new j).trans (by norm_num),
    fun j ↦ (hf_norm_eq j).le.trans (hg_norm j), ?_, d.f_e_new, ?_, ?_⟩
  · intro j i
    rw [hf_ext j ⟨e i, d.e_mem i⟩]
    simp [g, d.c_M₀_e i, d.h_M₀_e j i]
  · intro j₁ j₂
    rw [hf_ext j₁ ⟨d.e_new j₂, d.e_new_mem j₂⟩]
    simp only [g, add_apply, smul_apply, smul_eq_mul, d.c_M₀_e_new, d.h_M₀_e_new]
    split_ifs
    · have hne : ((2 ^ m : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      field_simp [hne]
      ring
    · simp
  · simpa using d.sum_e_new

private lemma dualBlockStep {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) {N : ℕ}
    (e : Fin N → X) (f : Fin N → StrongDual 𝕜 X)
    (hf : ∀ i j : Fin N, f i (e j) = if i = j then 1 else 0)
    (φ₀ : StrongDual 𝕜 X) (hφ₀_norm : ‖φ₀‖ = 1 / 4) (hφ₀_e : ∀ i : Fin N, φ₀ (e i) = 0) :
    ∃ (m : ℕ) (e_new : Fin (2 ^ m) → X) (f_new : Fin (2 ^ m) → StrongDual 𝕜 X),
      1 ≤ m ∧
      (∀ j, ‖e_new j‖ ≤ 3) ∧
      (∀ j, ‖f_new j‖ ≤ 5) ∧
      (∀ j i, f_new j (e i) = 0) ∧
      (∀ i j, f i (e_new j) = 0) ∧
      (∀ j₁ j₂, f_new j₁ (e_new j₂) = if j₁ = j₂ then 1 else 0) ∧
      ∑ j, f_new j = ((2 ^ m : ℕ) : 𝕜) • φ₀ := by
  have hφ₀_ne : φ₀ ≠ 0 := fun h ↦ by simp [h] at hφ₀_norm
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hφ₀_ne
  let y₀ : X := x₀ - ∑ i : Fin N, (f i x₀) • e i
  have hy₀_ker : ∀ i : Fin N, f i y₀ = 0 := by
    intro i
    simp [y₀, hf, Finset.sum_ite_eq]
  have hφ₀_y₀ : φ₀ y₀ ≠ 0 := by
    have heq : φ₀ y₀ = φ₀ x₀ := by simp [y₀, hφ₀_e]
    rwa [heq]
  let v₀ : X := (φ₀ y₀)⁻¹ • y₀
  have hv₀_ker : ∀ i : Fin N, f i v₀ = 0 := fun i ↦ by simp [v₀, hy₀_ker i]
  have hv₀_val : φ₀ v₀ = 1 := by simp [v₀, inv_mul_cancel₀ hφ₀_y₀]
  have hm_exists : ∃ m : ℕ, 1 ≤ m ∧ ((2 ^ m : ℕ) : ℝ)⁻¹ * ‖v₀‖ ≤ 1 := by
    by_cases hv0 : ‖v₀‖ = 0
    · exact ⟨1, le_rfl, by simp [hv0]⟩
    · have hpos : 0 < min (1 / 2 : ℝ) (‖v₀‖⁻¹) :=
        lt_min (by norm_num) (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)))
      obtain ⟨m, hm_lt⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
      have hm1 : 1 ≤ m := by
        by_contra! hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        have hlt1 : (1 : ℝ) < 1 / 2 :=
          lt_of_le_of_lt (by norm_num) (lt_of_lt_of_le hm_lt (min_le_left _ _))
        norm_num at hlt1
      have hm_le : ((2 ^ m : ℕ) : ℝ)⁻¹ * ‖v₀‖ ≤ 1 := by
        have hpow_eq : ((2 ^ m : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) ^ m := by
          push_cast; rw [one_div, inv_pow]
        have h2 : (1 / 2 : ℝ) ^ m ≤ ‖v₀‖⁻¹ :=
          (lt_of_lt_of_le hm_lt (min_le_right _ _)).le
        rw [hpow_eq]
        calc (1 / 2 : ℝ) ^ m * ‖v₀‖
            ≤ ‖v₀‖⁻¹ * ‖v₀‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ = 1 := inv_mul_cancel₀ hv0
      exact ⟨m, hm1, hm_le⟩
  obtain ⟨m, hm1, hm_v₀⟩ := hm_exists
  have hm_α : ‖(((2 ^ m : ℕ) : 𝕜)⁻¹)‖ * ‖v₀‖ ≤ 1 := by
    rw [norm_inv, RCLike.norm_natCast]
    exact hm_v₀
  obtain ⟨d⟩ := exists_walsh_block_data hX e f hf v₀ hv₀_ker φ₀ hφ₀_e hv₀_val m
    (((2 ^ m : ℕ) : 𝕜)⁻¹) hm_α
  have hex : ∀ j : Fin (2 ^ m), ∃ h' : StrongDual 𝕜 X,
      (∀ x : d.M₀, h' x = d.h_M₀ j x) ∧ ‖h'‖ = ‖d.h_M₀ j‖ :=
    fun j ↦ exists_extension_norm_eq d.M₀ (d.h_M₀ j)
  choose h_ext hh_ext hh_norm_eq using hex
  let h_avg : StrongDual 𝕜 X := (((2 ^ m : ℕ) : 𝕜)⁻¹) • ∑ j' : Fin (2 ^ m), h_ext j'
  let f_new : Fin (2 ^ m) → StrongDual 𝕜 X := fun j ↦ φ₀ + (h_ext j - h_avg)
  have hf_norm : ∀ j, ‖f_new j‖ ≤ 5 := by
    intro j
    have havg_norm : ‖h_avg‖ ≤ 130 / 57 := by
      rw [norm_smul, norm_inv, RCLike.norm_natCast]
      calc ((2 ^ m : ℕ) : ℝ)⁻¹ * ‖∑ j' : Fin (2 ^ m), h_ext j'‖
          ≤ ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ j' : Fin (2 ^ m), ‖h_ext j'‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ _j' : Fin (2 ^ m), (130 / 57 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j' _ ↦ ?_) (by positivity)
            exact (hh_norm_eq j').le.trans (d.norm_h_M₀ j')
        _ = 130 / 57 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
            field_simp [hne]
    have hj_norm : ‖h_ext j‖ ≤ 130 / 57 := (hh_norm_eq j).le.trans (d.norm_h_M₀ j)
    have htri : ‖f_new j‖ ≤ ‖φ₀‖ + (‖h_ext j‖ + ‖h_avg‖) := by
      calc ‖f_new j‖ ≤ ‖φ₀‖ + ‖h_ext j - h_avg‖ := norm_add_le _ _
        _ ≤ ‖φ₀‖ + (‖h_ext j‖ + ‖h_avg‖) := by gcongr; exact norm_sub_le _ _
    linarith [hφ₀_norm]
  have hf_e : ∀ j i, f_new j (e i) = 0 := by
    intro j i
    have havg_e : h_avg (e i) = 0 := by
      simp only [h_avg, smul_apply, sum_apply, smul_eq_mul]
      have hterm : ∀ j', h_ext j' (e i) = 0 := fun j' ↦ by
        rw [hh_ext j' ⟨e i, d.e_mem i⟩, d.h_M₀_e j' i]
      simp [hterm]
    simp only [f_new, add_apply, sub_apply, hφ₀_e i, hh_ext j ⟨e i, d.e_mem i⟩,
      d.h_M₀_e j i, havg_e, sub_zero, add_zero]
  have hf_block : ∀ j₁ j₂, f_new j₁ (d.e_new j₂) = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have havg_e_new : h_avg (d.e_new j₂) = 0 := by
      simp only [h_avg, smul_apply, sum_apply, smul_eq_mul]
      have hsum : ∑ j' : Fin (2 ^ m), h_ext j' (d.e_new j₂) = 0 := by
        have hcongr :
            ∑ j' : Fin (2 ^ m), h_ext j' (d.e_new j₂) =
              ∑ j' : Fin (2 ^ m), d.h_M₀ j' ⟨d.e_new j₂, d.e_new_mem j₂⟩ :=
          Finset.sum_congr rfl fun j' _ ↦ hh_ext j' ⟨d.e_new j₂, d.e_new_mem j₂⟩
        rw [hcongr, d.sum_h_M₀_e_new j₂]
      rw [hsum, mul_zero]
    simp only [f_new, add_apply, sub_apply, d.φ₀_e_new j₂,
      hh_ext j₁ ⟨d.e_new j₂, d.e_new_mem j₂⟩, d.h_M₀_e_new, havg_e_new, sub_zero]
    split_ifs
    · have hne : ((2 ^ m : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      field_simp [hne]
      ring
    · simp
  have hsum_f_new : ∑ j : Fin (2 ^ m), f_new j = ((2 ^ m : ℕ) : 𝕜) • φ₀ := by
    have hsum_diff : ∑ j : Fin (2 ^ m), (h_ext j - h_avg) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul 𝕜 (2 ^ m) h_avg]
      have hne : ((2 ^ m : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      simp only [h_avg, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_self]
    simp only [f_new, Finset.sum_add_distrib, hsum_diff, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜 (2 ^ m) φ₀]
  exact ⟨m, d.e_new, f_new, hm1, fun j ↦ (d.norm_e_new j).trans (by norm_num),
    hf_norm, hf_e, d.f_e_new, hf_block, hsum_f_new⟩

/-! ### Inductive construction and main theorem -/

private structure BiorthState (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] where
  len : ℕ
  e : ℕ → X
  f : ℕ → StrongDual 𝕜 X
  biorth : ∀ i j, i < len → j < len → f i (e j) = if i = j then 1 else 0
  norm_e : ∀ i, i < len → ‖e i‖ ≤ 3
  norm_f : ∀ i, i < len → ‖f i‖ ≤ 5

private def extendBiorthState {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (st : BiorthState 𝕜 X) (m : ℕ) (e_new : Fin (2 ^ m) → X)
    (f_new : Fin (2 ^ m) → StrongDual 𝕜 X)
    (he_norm : ∀ j, ‖e_new j‖ ≤ 3)
    (hf_norm : ∀ j, ‖f_new j‖ ≤ 5)
    (hfe : ∀ j, ∀ i : Fin st.len, f_new j (st.e i) = 0)
    (hef : ∀ i : Fin st.len, ∀ j, st.f i (e_new j) = 0)
    (h_block : ∀ j₁ j₂, f_new j₁ (e_new j₂) = if j₁ = j₂ then 1 else 0) :
    BiorthState 𝕜 X where
  len := st.len + 2 ^ m
  e n := if h₁ : n < st.len then st.e n
    else if h₂ : n < st.len + 2 ^ m then e_new ⟨n - st.len, by omega⟩ else 0
  f n := if h₁ : n < st.len then st.f n
    else if h₂ : n < st.len + 2 ^ m then f_new ⟨n - st.len, by omega⟩ else 0
  biorth i j hi hj := by
    by_cases hi₁ : i < st.len <;> by_cases hj₁ : j < st.len
    · simp only [dite_eq_left hi₁, dite_eq_left hj₁]
      exact st.biorth i j hi₁ hj₁
    · have hij : i ≠ j := by omega
      simp only [dite_eq_left hi₁, dite_eq_right hj₁, dite_eq_left hj, hij, ↓reduceIte]
      exact hef ⟨i, hi₁⟩ ⟨j - st.len, by omega⟩
    · have hij : i ≠ j := by omega
      simp only [dite_eq_right hi₁, dite_eq_left hi, dite_eq_left hj₁, hij, ↓reduceIte]
      exact hfe ⟨i - st.len, by omega⟩ ⟨j, hj₁⟩
    · simp only [dite_eq_right hi₁, dite_eq_left hi, dite_eq_right hj₁, dite_eq_left hj]
      rw [h_block ⟨i - st.len, by omega⟩ ⟨j - st.len, by omega⟩]
      have hiff : (⟨i - st.len, by omega⟩ : Fin (2 ^ m)) = ⟨j - st.len, by omega⟩ ↔ i = j := by
        rw [Fin.ext_iff]
        dsimp only
        omega
      simp [hiff]
  norm_e i hi := by
    by_cases hi₁ : i < st.len
    · simp only [dite_eq_left hi₁]
      exact st.norm_e i hi₁
    · simp only [dite_eq_right hi₁, dite_eq_left hi]
      exact he_norm ⟨i - st.len, by omega⟩
  norm_f i hi := by
    by_cases hi₁ : i < st.len
    · simp only [dite_eq_left hi₁]
      exact st.norm_f i hi₁
    · simp only [dite_eq_right hi₁, dite_eq_left hi]
      exact hf_norm ⟨i - st.len, by omega⟩

private lemma extendBiorthState_e_lt {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (st : BiorthState 𝕜 X) (m : ℕ) (e_new : Fin (2 ^ m) → X)
    (f_new : Fin (2 ^ m) → StrongDual 𝕜 X)
    (he_norm : ∀ j, ‖e_new j‖ ≤ 3) (hf_norm : ∀ j, ‖f_new j‖ ≤ 5)
    (hfe : ∀ j, ∀ i : Fin st.len, f_new j (st.e i) = 0)
    (hef : ∀ i : Fin st.len, ∀ j, st.f i (e_new j) = 0)
    (h_block : ∀ j₁ j₂, f_new j₁ (e_new j₂) = if j₁ = j₂ then 1 else 0)
    {n : ℕ} (hn : n < st.len) :
    (extendBiorthState st m e_new f_new he_norm hf_norm hfe hef h_block).e n = st.e n := by
  simp [extendBiorthState, dite_eq_left hn]

private lemma extendBiorthState_f_lt {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (st : BiorthState 𝕜 X) (m : ℕ) (e_new : Fin (2 ^ m) → X)
    (f_new : Fin (2 ^ m) → StrongDual 𝕜 X)
    (he_norm : ∀ j, ‖e_new j‖ ≤ 3) (hf_norm : ∀ j, ‖f_new j‖ ≤ 5)
    (hfe : ∀ j, ∀ i : Fin st.len, f_new j (st.e i) = 0)
    (hef : ∀ i : Fin st.len, ∀ j, st.f i (e_new j) = 0)
    (h_block : ∀ j₁ j₂, f_new j₁ (e_new j₂) = if j₁ = j₂ then 1 else 0)
    {n : ℕ} (hn : n < st.len) :
    (extendBiorthState st m e_new f_new he_norm hf_norm hfe hef h_block).f n = st.f n := by
  simp [extendBiorthState, dite_eq_left hn]

private lemma extendBiorthState_e_new {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (st : BiorthState 𝕜 X) (m : ℕ) (e_new : Fin (2 ^ m) → X)
    (f_new : Fin (2 ^ m) → StrongDual 𝕜 X)
    (he_norm : ∀ j, ‖e_new j‖ ≤ 3) (hf_norm : ∀ j, ‖f_new j‖ ≤ 5)
    (hfe : ∀ j, ∀ i : Fin st.len, f_new j (st.e i) = 0)
    (hef : ∀ i : Fin st.len, ∀ j, st.f i (e_new j) = 0)
    (h_block : ∀ j₁ j₂, f_new j₁ (e_new j₂) = if j₁ = j₂ then 1 else 0)
    (j : Fin (2 ^ m)) :
    (extendBiorthState st m e_new f_new he_norm hf_norm hfe hef h_block).e (st.len + j.val) =
      e_new j := by
  have h1 : ¬ (st.len + j.val < st.len) := by omega
  have h2 : st.len + j.val < st.len + 2 ^ m := by omega
  simp only [extendBiorthState, dite_eq_right h1, dite_eq_left h2]
  congr 1
  exact Fin.ext (by dsimp only; omega)

private lemma extendBiorthState_f_new {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (st : BiorthState 𝕜 X) (m : ℕ) (e_new : Fin (2 ^ m) → X)
    (f_new : Fin (2 ^ m) → StrongDual 𝕜 X)
    (he_norm : ∀ j, ‖e_new j‖ ≤ 3) (hf_norm : ∀ j, ‖f_new j‖ ≤ 5)
    (hfe : ∀ j, ∀ i : Fin st.len, f_new j (st.e i) = 0)
    (hef : ∀ i : Fin st.len, ∀ j, st.f i (e_new j) = 0)
    (h_block : ∀ j₁ j₂, f_new j₁ (e_new j₂) = if j₁ = j₂ then 1 else 0)
    (j : Fin (2 ^ m)) :
    (extendBiorthState st m e_new f_new he_norm hf_norm hfe hef h_block).f (st.len + j.val) =
      f_new j := by
  have h1 : ¬ (st.len + j.val < st.len) := by omega
  have h2 : st.len + j.val < st.len + 2 ^ m := by omega
  simp only [extendBiorthState, dite_eq_right h1, dite_eq_left h2]
  congr 1
  exact Fin.ext (by dsimp only; omega)

private lemma stepPrimalState {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) (st : BiorthState 𝕜 X) (u : X) :
    ∃ st' : BiorthState 𝕜 X,
      st.len + 2 ≤ st'.len ∧
      (∀ n < st.len, st'.e n = st.e n ∧ st'.f n = st.f n) ∧
      u ∈ Submodule.span 𝕜 (st'.e '' {n | n < st'.len}) := by
  let N := st.len
  let eFin : Fin N → X := fun i ↦ st.e i.val
  let fFin : Fin N → StrongDual 𝕜 X := fun i ↦ st.f i.val
  have hfFin : ∀ i j : Fin N, fFin i (eFin j) = if i = j then 1 else 0 := by
    intro i j
    have h := st.biorth i.val j.val i.isLt j.isLt
    simpa [Fin.ext_iff] using h
  let p : X := ∑ i : Fin N, (fFin i u) • eFin i
  let y : X := u - p
  have hy_ker : ∀ i : Fin N, fFin i y = 0 := by
    intro i
    simp [y, p, hfFin, Finset.sum_ite_eq]
  have hv₀_ex : ∃ v₀ : X, ‖v₀‖ = 1 ∧ (∀ i : Fin N, fFin i v₀ = 0) ∧
      y ∈ Submodule.span 𝕜 {v₀} := by
    by_cases hy0 : y = 0
    · obtain ⟨w, hw_ne, hw_ker⟩ :=
        exists_nonzero_mem_iInf_ker hX (fun i : Fin N ↦ (fFin i : X →ₗ[𝕜] 𝕜))
      have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
      refine ⟨((‖w‖⁻¹ : ℝ) : 𝕜) • w, ?_, fun i ↦ ?_, ?_⟩
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hwnorm]
      · have hfi : fFin i w = 0 := hw_ker i
        rw [map_smul, hfi, smul_zero]
      · rw [hy0]
        exact Submodule.zero_mem _
    · have hynorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
      let v₀ : X := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
      refine ⟨v₀, ?_, fun i ↦ ?_, ?_⟩
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hynorm]
      · simp [v₀, hy_ker i]
      · have hy_eq : y = (‖y‖ : 𝕜) • v₀ := by
          simp only [v₀, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hynorm,
            RCLike.ofReal_one, one_smul]
        rw [hy_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))
  obtain ⟨v₀, hv₀_norm, hv₀_ker, hy_span⟩ := hv₀_ex
  obtain ⟨m, e_new, f_new, hm1, he_norm, hf_norm, hfe, hef, h_block, hsum⟩ :=
    primalBlockStep hX eFin fFin hfFin v₀ hv₀_norm hv₀_ker
  let st' := extendBiorthState st m e_new f_new he_norm hf_norm hfe hef h_block
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  refine ⟨st', by dsimp [st', extendBiorthState]; omega, fun n hn ↦ ⟨?_, ?_⟩, ?_⟩
  · exact extendBiorthState_e_lt st m e_new f_new he_norm hf_norm hfe hef h_block hn
  · exact extendBiorthState_f_lt st m e_new f_new he_norm hf_norm hfe hef h_block hn
  · let S := Submodule.span 𝕜 (st'.e '' {n | n < st'.len})
    have hp_mem : p ∈ S := by
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨i.val, by dsimp [st', extendBiorthState]; omega, ?_⟩
      exact extendBiorthState_e_lt st m e_new f_new he_norm hf_norm hfe hef h_block i.isLt
    have hv₀_mem : v₀ ∈ S := by
      have hne : ((2 ^ m : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hv₀_eq : v₀ = (((2 ^ m : ℕ) : 𝕜)⁻¹) • ∑ j : Fin (2 ^ m), e_new j := by
        rw [hsum, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [hv₀_eq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ?_)
      refine ⟨st.len + j.val, by dsimp [st', extendBiorthState]; omega, ?_⟩
      exact extendBiorthState_e_new st m e_new f_new he_norm hf_norm hfe hef h_block j
    have hy_mem : y ∈ S := by
      rw [Submodule.mem_span_singleton] at hy_span
      obtain ⟨c, hc⟩ := hy_span
      rw [← hc]
      exact Submodule.smul_mem _ _ hv₀_mem
    have hu_eq : u = p + y := by simp [y]
    rw [hu_eq]
    exact Submodule.add_mem _ hp_mem hy_mem

private lemma stepDualState {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X) (st : BiorthState 𝕜 X) (φ : StrongDual 𝕜 X) :
    ∃ st' : BiorthState 𝕜 X,
      st.len + 2 ≤ st'.len ∧
      (∀ n < st.len, st'.e n = st.e n ∧ st'.f n = st.f n) ∧
      φ ∈ Submodule.span 𝕜 (st'.f '' {n | n < st'.len}) := by
  let N := st.len
  let eFin : Fin N → X := fun i ↦ st.e i.val
  let fFin : Fin N → StrongDual 𝕜 X := fun i ↦ st.f i.val
  have hfFin : ∀ i j : Fin N, fFin i (eFin j) = if i = j then 1 else 0 := by
    intro i j
    have h := st.biorth i.val j.val i.isLt j.isLt
    simpa [Fin.ext_iff] using h
  let q : StrongDual 𝕜 X := ∑ i : Fin N, (φ (eFin i)) • fFin i
  let ψ : StrongDual 𝕜 X := φ - q
  have hψ_e : ∀ i : Fin N, ψ (eFin i) = 0 := by
    intro i
    simp [ψ, q, hfFin]
  have hφ₀_ex : ∃ φ₀ : StrongDual 𝕜 X, ‖φ₀‖ = 1 / 4 ∧ (∀ i : Fin N, φ₀ (eFin i) = 0) ∧
      ψ ∈ Submodule.span 𝕜 {φ₀} := by
    by_cases hψ0 : ψ = 0
    · obtain ⟨w, hw_ne, hw_ker⟩ :=
        exists_nonzero_mem_iInf_ker hX (fun i : Fin N ↦ (fFin i : X →ₗ[𝕜] 𝕜))
      obtain ⟨η, hη_e, hη_w⟩ := exists_dual_vanishing_on_fin eFin fFin hfFin w hw_ne hw_ker
      have hη_ne : η ≠ 0 := fun h ↦ by simp [h] at hη_w
      have hη_norm : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη_ne
      refine ⟨(((4 * ‖η‖)⁻¹ : ℝ) : 𝕜) • η, ?_, fun i ↦ ?_, ?_⟩
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        field_simp [hη_norm]
      · simp [hη_e i]
      · rw [hψ0]
        exact Submodule.zero_mem _
    · have hψ_norm : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ0
      let φ₀ : StrongDual 𝕜 X := (((4 * ‖ψ‖)⁻¹ : ℝ) : 𝕜) • ψ
      refine ⟨φ₀, ?_, fun i ↦ ?_, ?_⟩
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        field_simp [hψ_norm]
      · simp [φ₀, hψ_e i]
      · have hψ_eq : ψ = ((4 * ‖ψ‖ : ℝ) : 𝕜) • φ₀ := by
          simp only [φ₀, smul_smul, ← RCLike.ofReal_mul]
          have hmul : (4 * ‖ψ‖) * (4 * ‖ψ‖)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
          rw [hmul, RCLike.ofReal_one, one_smul]
        rw [hψ_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton φ₀))
  obtain ⟨φ₀, hφ₀_norm, hφ₀_e, hψ_span⟩ := hφ₀_ex
  obtain ⟨m, e_new, f_new, hm1, he_norm, hf_norm, hfe, hef, h_block, hsum⟩ :=
    dualBlockStep hX eFin fFin hfFin φ₀ hφ₀_norm hφ₀_e
  let st' := extendBiorthState st m e_new f_new he_norm hf_norm hfe hef h_block
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  refine ⟨st', by dsimp [st', extendBiorthState]; omega, fun n hn ↦ ⟨?_, ?_⟩, ?_⟩
  · exact extendBiorthState_e_lt st m e_new f_new he_norm hf_norm hfe hef h_block hn
  · exact extendBiorthState_f_lt st m e_new f_new he_norm hf_norm hfe hef h_block hn
  · let S := Submodule.span 𝕜 (st'.f '' {n | n < st'.len})
    have hq_mem : q ∈ S := by
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨i.val, by dsimp [st', extendBiorthState]; omega, ?_⟩
      exact extendBiorthState_f_lt st m e_new f_new he_norm hf_norm hfe hef h_block i.isLt
    have hφ₀_mem : φ₀ ∈ S := by
      have hne : ((2 ^ m : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hφ₀_eq : φ₀ = (((2 ^ m : ℕ) : 𝕜)⁻¹) • ∑ j : Fin (2 ^ m), f_new j := by
        rw [hsum, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [hφ₀_eq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ?_)
      refine ⟨st.len + j.val, by dsimp [st', extendBiorthState]; omega, ?_⟩
      exact extendBiorthState_f_new st m e_new f_new he_norm hf_norm hfe hef h_block j
    have hψ_mem : ψ ∈ S := by
      rw [Submodule.mem_span_singleton] at hψ_span
      obtain ⟨c, hc⟩ := hψ_span
      rw [← hc]
      exact Submodule.smul_mem _ _ hφ₀_mem
    have hφ_eq : φ = q + ψ := by simp [ψ]
    rw [hφ_eq]
    exact Submodule.add_mem _ hq_mem hψ_mem

/-- Every infinite-dimensional separable real or complex normed space admits a bounded Markushevich
basis `(e, f)` with `‖e n‖ ≤ 3`, `‖f n‖ ≤ 5`, biorthogonality `f i (e j) = if i = j then 1 else 0`,
dense span of `e`, and total dual `f`. -/
theorem exists_bounded_markushevich_basis
    (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] (hX : ¬ FiniteDimensional 𝕜 X) :
    ∃ (e : ℕ → X) (f : ℕ → StrongDual 𝕜 X),
      (∀ n : ℕ, ‖e n‖ ≤ 3) ∧
      (∀ n : ℕ, ‖f n‖ ≤ 5) ∧
      (∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) ∧
      Dense (Submodule.span 𝕜 (Set.range e) : Set X) ∧
      (∀ x : X, (∀ n : ℕ, f n x = 0) → x = 0) := by
  classical
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hs_ne : s.Nonempty := hs_dense.nonempty
  obtain ⟨d, hd_surj⟩ := hs_cnt.exists_surjective hs_ne
  let dSeq : ℕ → X := fun k ↦ (d k : X)
  have hd_dense : Dense (Set.range dSeq) := by
    have hrange : Set.range dSeq = s := by
      ext x
      simp only [Set.mem_range, dSeq]
      constructor
      · rintro ⟨k, rfl⟩; exact (d k).2
      · intro hx; obtain ⟨k, hk⟩ := hd_surj ⟨x, hx⟩; exact ⟨k, congrArg Subtype.val hk⟩
    rwa [hrange]
  have hφ_ex : ∀ k : ℕ, ∃ φ : StrongDual 𝕜 X, ‖φ‖ ≤ 1 ∧ φ (dSeq k) = ‖dSeq k‖ :=
    fun k ↦ exists_dual_vector'' 𝕜 (dSeq k)
  choose φSeq hφ_norm hφ_val using hφ_ex
  let st₀ : BiorthState 𝕜 X :=
    { len := 0
      e := fun _ ↦ 0
      f := fun _ ↦ 0
      biorth := fun i _ hi _ ↦ absurd hi (Nat.not_lt_zero i)
      norm_e := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      norm_f := fun i hi ↦ absurd hi (Nat.not_lt_zero i) }
  let step : ℕ → BiorthState 𝕜 X → BiorthState 𝕜 X := fun n st ↦
    if n % 2 = 0 then (stepPrimalState hX st (dSeq (n / 2))).choose
    else (stepDualState hX st (φSeq (n / 2))).choose
  have hstep_len : ∀ n st, st.len + 2 ≤ (step n st).len := by
    intro n st
    dsimp only [step]
    split_ifs
    · exact (stepPrimalState hX st (dSeq (n / 2))).choose_spec.1
    · exact (stepDualState hX st (φSeq (n / 2))).choose_spec.1
  have hstep_stab : ∀ n st m, m < st.len →
      (step n st).e m = st.e m ∧ (step n st).f m = st.f m := by
    intro n st m hm
    dsimp only [step]
    split_ifs
    · exact (stepPrimalState hX st (dSeq (n / 2))).choose_spec.2.1 m hm
    · exact (stepDualState hX st (φSeq (n / 2))).choose_spec.2.1 m hm
  let seq : ℕ → BiorthState 𝕜 X := Nat.rec st₀ step
  have hseq_mono : ∀ a b : ℕ, a ≤ b → (seq a).len ≤ (seq b).len := by
    intro a b hab
    induction b with
    | zero =>
        have ha : a = 0 := by omega
        subst ha; exact le_rfl
    | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hstep : (seq b).len + 2 ≤ (seq (b + 1)).len := hstep_len b (seq b)
          exact (ih (by omega)).trans (by omega)
  have hseq_ge : ∀ n : ℕ, 2 * n ≤ (seq n).len := by
    intro n
    induction n with
    | zero => simp [seq, st₀]
    | succ n ih =>
        have h : (seq n).len + 2 ≤ (seq (n + 1)).len := hstep_len n (seq n)
        omega
  have hseq_stab : ∀ a b m : ℕ, a ≤ b → m < (seq a).len →
      (seq b).e m = (seq a).e m ∧ (seq b).f m = (seq a).f m := by
    intro a b m hab hm
    induction b with
    | zero =>
        have ha : a = 0 := by omega
        subst ha; exact ⟨rfl, rfl⟩
    | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact ⟨rfl, rfl⟩
        · have hab' : a ≤ b := by omega
          have hm' : m < (seq b).len := lt_of_lt_of_le hm (hseq_mono a b hab')
          have hs := hstep_stab b (seq b) m hm'
          have ih' := ih hab'
          exact ⟨hs.1.trans ih'.1, hs.2.trans ih'.2⟩
  let e : ℕ → X := fun n ↦ (seq (n + 1)).e n
  let f : ℕ → StrongDual 𝕜 X := fun n ↦ (seq (n + 1)).f n
  have hn_lt : ∀ n : ℕ, n < (seq (n + 1)).len := fun n ↦ by
    have := hseq_ge (n + 1); omega
  have he_stab_all : ∀ s n : ℕ, n < (seq s).len → (seq s).e n = e n := by
    intro s n hn
    let t := max s (n + 1)
    have h1 := (hseq_stab s t n (le_max_left _ _) hn).1
    have h2 := (hseq_stab (n + 1) t n (le_max_right _ _) (hn_lt n)).1
    exact h1.symm.trans h2
  have hf_stab_all : ∀ s n : ℕ, n < (seq s).len → (seq s).f n = f n := by
    intro s n hn
    let t := max s (n + 1)
    have h1 := (hseq_stab s t n (le_max_left _ _) hn).2
    have h2 := (hseq_stab (n + 1) t n (le_max_right _ _) (hn_lt n)).2
    exact h1.symm.trans h2
  refine ⟨e, f, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (seq (n + 1)).norm_e n (hn_lt n)
  · intro n
    exact (seq (n + 1)).norm_f n (hn_lt n)
  · intro i j
    let s := max (i + 1) (j + 1)
    have hi : i < (seq s).len := lt_of_lt_of_le (hn_lt i) (hseq_mono (i + 1) s (le_max_left _ _))
    have hj : j < (seq s).len := lt_of_lt_of_le (hn_lt j) (hseq_mono (j + 1) s (le_max_right _ _))
    rw [← hf_stab_all s i hi, ← he_stab_all s j hj]
    exact (seq s).biorth i j hi hj
  · have hsub : Set.range dSeq ⊆ (Submodule.span 𝕜 (Set.range e) : Set X) := by
      rintro _ ⟨k, rfl⟩
      have hmem : dSeq k ∈
          Submodule.span 𝕜 ((seq (2 * k + 1)).e '' {n | n < (seq (2 * k + 1)).len}) := by
        have hspec := (stepPrimalState hX (seq (2 * k)) (dSeq ((2 * k) / 2))).choose_spec.2.2
        have heven : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
        have hdiv : (2 * k) / 2 = k := Nat.mul_div_cancel_left k (by norm_num)
        have hseq_eq : seq (2 * k + 1) = (stepPrimalState hX (seq (2 * k)) (dSeq k)).choose := by
          change step (2 * k) (seq (2 * k)) = _
          simp [step, heven, hdiv]
        rw [hseq_eq]
        simpa [hdiv] using hspec
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨n, hn, rfl⟩
      exact ⟨n, (he_stab_all (2 * k + 1) n hn).symm⟩
    exact hd_dense.mono hsub
  · intro x hx
    have hφ_zero : ∀ k : ℕ, φSeq k x = 0 := by
      intro k
      have hmem : φSeq k ∈
          Submodule.span 𝕜 ((seq (2 * k + 2)).f '' {n | n < (seq (2 * k + 2)).len}) := by
        have hspec :=
          (stepDualState hX (seq (2 * k + 1)) (φSeq ((2 * k + 1) / 2))).choose_spec.2.2
        have hdiv : (2 * k + 1) / 2 = k := by omega
        have hseq_eq : seq (2 * k + 2) =
            (stepDualState hX (seq (2 * k + 1)) (φSeq k)).choose := by
          change step (2 * k + 1) (seq (2 * k + 1)) = _
          simp [step, hdiv]
        rw [hseq_eq]
        simpa [hdiv] using hspec
      have himage : (seq (2 * k + 2)).f '' {n | n < (seq (2 * k + 2)).len} ⊆ Set.range f := by
        rintro _ ⟨n, hn, rfl⟩
        exact ⟨n, (hf_stab_all (2 * k + 2) n hn).symm⟩
      have hmem_range : φSeq k ∈ Submodule.span 𝕜 (Set.range f) :=
        Submodule.span_mono himage hmem
      refine Submodule.span_induction (p := fun ψ _ ↦ ψ x = 0) ?_ ?_ ?_ ?_ hmem_range
      · rintro _ ⟨n, rfl⟩; exact hx n
      · simp
      · intro ψ₁ ψ₂ _ _ h1 h2; simp [h1, h2]
      · intro c ψ _ h1; simp [h1]
    by_contra hx0
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd_dense x (‖x‖ / 3) (by linarith)
    have hdk_le : ‖dSeq k‖ ≤ ‖dSeq k - x‖ := by
      have h1 : (‖dSeq k‖ : 𝕜) = φSeq k (dSeq k - x) := by
        rw [map_sub, hφ_val k, hφ_zero k, sub_zero]
      calc ‖dSeq k‖ = ‖(‖dSeq k‖ : 𝕜)‖ := by
            rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
        _ = ‖φSeq k (dSeq k - x)‖ := by rw [h1]
        _ ≤ ‖φSeq k‖ * ‖dSeq k - x‖ := (φSeq k).le_opNorm _
        _ ≤ 1 * ‖dSeq k - x‖ := mul_le_mul_of_nonneg_right (hφ_norm k) (norm_nonneg _)
        _ = ‖dSeq k - x‖ := one_mul _
    have hdist : ‖dSeq k - x‖ < ‖x‖ / 3 := by
      rw [dist_comm, dist_eq_norm] at hk
      exact hk
    have htri : ‖x‖ ≤ ‖dSeq k - x‖ + ‖dSeq k‖ := by
      calc ‖x‖ = ‖dSeq k - (dSeq k - x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖dSeq k‖ + ‖dSeq k - x‖ := norm_sub_le _ _
        _ = ‖dSeq k - x‖ + ‖dSeq k‖ := add_comm _ _
    linarith

end Papers.arxiv_2602_11009

end
