module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaibo Hu, Jindong Wang, Jinchao Xu,
   "ReLU$^k$ Neural de Rham Complexes", arXiv:2607.22478, https://arxiv.org/abs/2607.22478.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22478.Preliminaries

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Linear Independence of Neurons and Nondegeneracy Conditions

Formalizes Section 4 (`\ref{sec:independence}`) of `arXiv:2607.22478`:

1. **Nondegeneracy assumption** (`IsNondegenerateNeurons`, Assumption 4.1
   `\ref{asm:nondegeneracy}`): normalized parameters $\theta_i = (\omega_i, b_i) \in \mathbb{S}^d$
   satisfy $\theta_i \neq \pm \theta_j$ for $i \neq j$ and each hyperplane
   $H_i = \{x \in \mathbb{R}^d : s_i(x) = 0\}$ meets $\Omega$, together with hyperplane separation
   (`IsNondegenerateNeurons.hyperplane_ne`) and the existence of separating points
   $x_i \in (\Omega \cap H_i) \setminus \bigcup_{j \neq i} H_j$
   (`IsNondegenerateNeurons.exists_mem_open_hyperplane_diff`).
2. **ReLU--polynomial symmetry** (`posPow_add_neg_eq_pow`, Remark 4.2):
   $\sigma_r(t) + (-1)^r \sigma_r(-t) = t^r$.
3. **Induction of linear independence** (`linearIndependent_ridgeActivationAE_of_le`,
   `linearIndependent_neuronActivationAE_of_le`, `linearIndependent_ridgeActivationOn_of_le`,
   `linearIndependent_neuronActivationOn_of_le`, Lemma 4.3 `\ref{lem:induction}`):
   linear independence of $\{\sigma_r(s_i)\}_{i=1}^n$ implies linear independence of
   $\{\sigma_m(s_i)\}_{i=1}^n$ for every $m \ge r$.
4. **Sufficient geometric condition** (`disjoint_linearizedSpaceOn_polySpaceOn`,
   `disjoint_linearizedSpaceAE_polySpaceAE`,
   `linearIndependent_neuronActivationOn_of_nondegenerate`,
   `linearIndependent_neuronActivationAE_of_nondegenerate`, Lemma 4.4 `\ref{lem:sufficient}`):
   under `IsNondegenerateNeurons`, $L_n^r(\Theta) \cap \mathcal{P}_r(\Omega) = \{0\}$ and
   $\{\sigma_r(s_i)\}_{i=1}^n$ is linearly independent for every $r \in \mathbb{N}_0$.

## Main declarations

* `Papers.arxiv_2607_22478.IsNondegenerateNeurons`: geometric nondegeneracy predicate.
* `Papers.arxiv_2607_22478.IsNondegenerateNeurons.neuronWeight_ne_zero`,
  `Papers.arxiv_2607_22478.IsNondegenerateNeurons.hyperplane_ne`,
  `Papers.arxiv_2607_22478.IsNondegenerateNeurons.exists_mem_open_hyperplane_diff`:
  hyperplane distinctness and separating points in $\Omega \cap H_i$.
* `Papers.arxiv_2607_22478.posPow_add_neg_eq_pow`: ReLU--polynomial identity.
* `Papers.arxiv_2607_22478.linearIndependent_ridgeActivationAE_of_le`,
  `Papers.arxiv_2607_22478.linearIndependent_neuronActivationAE_of_le`,
  `Papers.arxiv_2607_22478.linearIndependent_ridgeActivationOn_of_le`,
  `Papers.arxiv_2607_22478.linearIndependent_neuronActivationOn_of_le`: propagation of linear
  independence from order $r$ to order $m \ge r$.
* `Papers.arxiv_2607_22478.disjoint_linearizedSpaceOn_polySpaceOn`,
  `Papers.arxiv_2607_22478.disjoint_linearizedSpaceAE_polySpaceAE`,
  `Papers.arxiv_2607_22478.linearIndependent_neuronActivationOn_of_nondegenerate`,
  `Papers.arxiv_2607_22478.linearIndependent_neuronActivationAE_of_nondegenerate`:
  trivial intersection with $\mathcal{P}_r(\Omega)$ and linear independence under nondegeneracy.

## Source correspondence

Corresponds to Section 4 (`\ref{sec:independence}`, Assumption 4.1 `\ref{asm:nondegeneracy}`,
Remark 4.2, Lemma 4.3 `\ref{lem:induction}`, Lemma 4.4 `\ref{lem:sufficient}`) of
`arXiv:2607.22478`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_22478

open MeasureTheory TopologicalSpace

/-! ### Section 1: Nondegeneracy Assumption and Hyperplane Separation -/

section Nondegeneracy

/-- Geometric nondegeneracy condition (Assumption 4.1): normalized parameters
`θ i = (ω i, b i) ∈ 𝕊^d` satisfy `θ i ≠ ± θ j` for `i ≠ j` and each hyperplane
`H i = {x | s i x = 0}` intersects `Ω`. -/
def IsNondegenerateNeurons (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) : Prop :=
  (∀ i, ‖θ i‖ = 1) ∧
    (∀ i j, i ≠ j → θ i ≠ θ j ∧ θ i ≠ -θ j) ∧
    ∀ i, ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
      {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ i) x = 0}).Nonempty

theorem isNondegenerateNeurons_def (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) :
    IsNondegenerateNeurons d Ω θ ↔
      (∀ i, ‖θ i‖ = 1) ∧
        (∀ i j, i ≠ j → θ i ≠ θ j ∧ θ i ≠ -θ j) ∧
        ∀ i, ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
          {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ i) x = 0}).Nonempty :=
  Iff.rfl

@[simp, grind =]
theorem isNondegenerateNeurons_iff (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) :
    IsNondegenerateNeurons d Ω θ ↔
      (∀ i, ‖θ i‖ = 1) ∧
        (∀ i j, i ≠ j → θ i ≠ θ j ∧ θ i ≠ -θ j) ∧
        ∀ i, ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
          {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ i) x = 0}).Nonempty :=
  Iff.rfl

theorem IsNondegenerateNeurons.norm_eq_one {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) (i : Fin n) :
    ‖θ i‖ = 1 := h.1 i

theorem IsNondegenerateNeurons.ne_and_ne_neg {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) {i j : Fin n} (hij : i ≠ j) :
    θ i ≠ θ j ∧ θ i ≠ -θ j := h.2.1 i j hij

theorem IsNondegenerateNeurons.inter_hyperplane_nonempty {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) (i : Fin n) :
    ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
      {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ i) x = 0}).Nonempty := h.2.2 i

/-- Every nondegenerate neuron has a nonzero weight vector `ω i ≠ 0`. -/
theorem IsNondegenerateNeurons.neuronWeight_ne_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) (i : Fin n) :
    neuronWeight (θ i) ≠ 0 := by
  intro hw
  obtain ⟨x, _, hx⟩ := h.inter_hyperplane_nonempty i
  have hb : neuronBias (θ i) = 0 := by
    simpa [ridgeParam_apply, ridgeAffine_apply, hw] using hx
  have hnorm := norm_sq_eq_norm_neuronWeight_sq_add_neuronBias_sq (θ i)
  rw [h.norm_eq_one i, hw, hb] at hnorm
  norm_num at hnorm

private lemma exists_vector_forall_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} (s : Finset ι) (L : ι → (V →L[ℝ] ℝ)) (hL : ∀ i ∈ s, L i ≠ 0) :
    ∃ v : V, ∀ i ∈ s, L i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | insert a s ha ih =>
    obtain ⟨v₀, hv₀⟩ := ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi)
    by_cases hva : L a v₀ ≠ 0
    · refine ⟨v₀, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hva
      · exact hv₀ i his
    · push Not at hva
      have ha_ne : L a ≠ 0 := hL a (Finset.mem_insert_self a s)
      have hw : ∃ w : V, L a w ≠ 0 := by
        by_contra! hall
        exact ha_ne (ContinuousLinearMap.ext hall)
      obtain ⟨w, hw⟩ := hw
      let bad : Finset ℝ := insert 0 (s.image fun i ↦ -L i v₀ / L i w)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht0 : t ≠ 0 := fun h0 ↦ ht (Finset.mem_insert.mpr (Or.inl h0))
      refine ⟨v₀ + t • w, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp only [map_add, map_smul, hva, zero_add, smul_eq_mul]
        exact mul_ne_zero ht0 hw
      · intro hzero
        simp only [map_add, map_smul, smul_eq_mul] at hzero
        have hLiw : L i w ≠ 0 := by
          intro h0
          rw [h0, mul_zero, add_zero] at hzero
          exact hv₀ i his hzero
        have hteq : t = -L i v₀ / L i w := by
          rw [eq_div_iff hLiw]
          linarith
        exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, his, hteq.symm⟩))

private lemma inner_eq_smul_of_ker_le {d : ℕ} {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (hω₁ : ω₁ ≠ 0) (hker : ∀ u, inner ℝ ω₁ u = 0 → inner ℝ ω₂ u = 0) :
    ∃ c : ℝ, ω₂ = c • ω₁ := by
  have hnorm2 : ‖ω₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hω₁)
  refine ⟨inner ℝ ω₂ ω₁ / ‖ω₁‖ ^ 2, ?_⟩
  apply ext_inner_right ℝ
  intro y
  let u : EuclideanSpace ℝ (Fin d) := y - (inner ℝ ω₁ y / ‖ω₁‖ ^ 2) • ω₁
  have hu : inner ℝ ω₁ u = 0 := by
    simp only [u, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm2, sub_self]
  have hu2 := hker u hu
  simp only [u, inner_sub_right, real_inner_smul_right, sub_eq_zero] at hu2
  rw [inner_smul_left, RCLike.conj_to_real, hu2]
  ring

/-- Distinct nondegenerate neurons define distinct zero-locus hyperplanes `H i ≠ H j`. -/
theorem IsNondegenerateNeurons.hyperplane_ne {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) {i j : Fin n} (hij : i ≠ j) :
    {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ i) x = 0} ≠
      {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ j) x = 0} := by
  intro heq
  obtain ⟨x₀, _, hx₀i⟩ := h.inter_hyperplane_nonempty i
  have hx₀j : ridgeParam (θ j) x₀ = 0 := by
    have : x₀ ∈ {x | ridgeParam (θ i) x = 0} := hx₀i
    rw [heq] at this
    exact this
  have hker : ∀ u, inner ℝ (neuronWeight (θ i)) u = 0 → inner ℝ (neuronWeight (θ j)) u = 0 := by
    intro u hu
    have hmem : x₀ + u ∈ {x | ridgeParam (θ i) x = 0} := by
      simp only [Set.mem_ofPred_eq, ridgeParam_apply, ridgeAffine_apply, inner_add_right] at hx₀i ⊢
      linarith
    rw [heq] at hmem
    simp only [Set.mem_ofPred_eq, ridgeParam_apply, ridgeAffine_apply, inner_add_right] at hx₀j hmem
    linarith
  obtain ⟨c, hc⟩ := inner_eq_smul_of_ker_le (h.neuronWeight_ne_zero i) hker
  have hb : neuronBias (θ j) = c * neuronBias (θ i) := by
    simp only [Set.mem_ofPred_eq, ridgeParam_apply, ridgeAffine_apply] at hx₀i hx₀j
    rw [hc, real_inner_smul_left] at hx₀j
    linear_combination hx₀j - c * hx₀i
  have hθ : θ j = c • θ i := by
    apply eq_of_neuronWeight_eq_of_neuronBias_eq
    · rw [neuronWeight_smul, hc]
    · rw [neuronBias_smul, hb]
  have habs : |c| = 1 := by
    have hn := congrArg norm hθ
    rw [h.norm_eq_one j, norm_smul, h.norm_eq_one i, Real.norm_eq_abs, mul_one] at hn
    exact hn.symm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with rfl | rfl
  · rw [one_smul] at hθ
    exact (h.ne_and_ne_neg hij).1 hθ.symm
  · rw [neg_one_smul] at hθ
    exact (h.ne_and_ne_neg hij.symm).2 hθ

/-- For each nondegenerate neuron `i`, there exists a point `xᵢ ∈ Ω ∩ H i` lying outside all
other hyperplanes `H j` (`j ≠ i`). -/
theorem IsNondegenerateNeurons.exists_mem_open_hyperplane_diff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) (i : Fin n) :
    ∃ xᵢ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ridgeParam (θ i) xᵢ = 0 ∧ ∀ j, j ≠ i → ridgeParam (θ j) xᵢ ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀Ω, hx₀i⟩ := h.inter_hyperplane_nonempty i
  let H₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker (innerSL ℝ (neuronWeight (θ i))).toLinearMap
  let J₀ : Finset (Fin n) := Finset.univ.filter fun j ↦ j ≠ i ∧ ridgeParam (θ j) x₀ = 0
  let L : Fin n → (H₀ →L[ℝ] ℝ) := fun j ↦ (innerSL ℝ (neuronWeight (θ j))).comp H₀.subtypeL
  have hL : ∀ j ∈ J₀, L j ≠ 0 := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨_, hji, hx₀j⟩ := hj
    intro h0
    have hker : ∀ u, inner ℝ (neuronWeight (θ i)) u = 0 → inner ℝ (neuronWeight (θ j)) u = 0 := by
      intro u hu
      have huH : u ∈ H₀ := hu
      have := congrArg (fun f : H₀ →L[ℝ] ℝ ↦ f ⟨u, huH⟩) h0
      simpa [L] using this
    obtain ⟨c, hc⟩ := inner_eq_smul_of_ker_le (h.neuronWeight_ne_zero i) hker
    have hb : neuronBias (θ j) = c * neuronBias (θ i) := by
      simp only [Set.mem_ofPred_eq, ridgeParam_apply, ridgeAffine_apply] at hx₀i hx₀j
      rw [hc, real_inner_smul_left] at hx₀j
      linear_combination hx₀j - c * hx₀i
    apply h.hyperplane_ne hji.symm
    ext x
    simp only [Set.mem_ofPred_eq, ridgeParam_apply, ridgeAffine_apply, hc, hb,
      real_inner_smul_left]
    have hc0 : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hc
      exact h.neuronWeight_ne_zero j hc
    constructor
    · intro hx
      linear_combination c * hx
    · intro hx
      exact mul_left_cancel₀ hc0 (by linear_combination hx)
  obtain ⟨u, hu⟩ := exists_vector_forall_ne_zero J₀ L hL
  have hu_perp : inner ℝ (neuronWeight (θ i)) u.1 = 0 := u.2
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀Ω
  let δ' : ℝ := δ / (‖u.1‖ + 1)
  have hδ'pos : 0 < δ' := div_pos hδpos (by positivity)
  let roots : Finset ℝ :=
    insert 0 (Finset.univ.biUnion fun j : Fin n ↦
      if hji : j ≠ i then
        if hslope : inner ℝ (neuronWeight (θ j)) u.1 ≠ 0 then
          {-ridgeParam (θ j) x₀ / inner ℝ (neuronWeight (θ j)) u.1}
        else ∅
      else ∅)
  have hinf : (Set.Ioo (-δ') δ').Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨t, htIoo, ht_not_root⟩ := hinf.exists_notMem_finset roots
  have ht0 : t ≠ 0 := fun h0 ↦ ht_not_root (Finset.mem_insert.mpr (Or.inl h0))
  refine ⟨x₀ + t • u.1, hδball ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs]
    have habs : |t| < δ' := abs_lt.mpr htIoo
    have hlt : |t| * (‖u.1‖ + 1) < δ :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖u.1‖ + 1)).mp habs
    have hle : |t| * ‖u.1‖ ≤ |t| * (‖u.1‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
    exact hle.trans_lt hlt
  · simp only [Set.mem_ofPred_eq, ridgeParam_apply, ridgeAffine_apply, inner_add_right,
      real_inner_smul_right, hu_perp, mul_zero, add_zero] at hx₀i ⊢
    exact hx₀i
  · intro j hji
    by_cases hx₀j : ridgeParam (θ j) x₀ = 0
    · have hjJ₀ : j ∈ J₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hx₀j⟩
      have hslope : inner ℝ (neuronWeight (θ j)) u.1 ≠ 0 := hu j hjJ₀
      simp only [ridgeParam_apply, ridgeAffine_apply, inner_add_right, real_inner_smul_right]
        at hx₀j ⊢
      rw [show inner ℝ (neuronWeight (θ j)) x₀ + t * inner ℝ (neuronWeight (θ j)) u.1 +
          neuronBias (θ j) = t * inner ℝ (neuronWeight (θ j)) u.1 by linarith]
      exact mul_ne_zero ht0 hslope
    · intro hzero
      simp only [ridgeParam_apply, ridgeAffine_apply, inner_add_right, real_inner_smul_right]
        at hx₀j hzero
      by_cases hslope : inner ℝ (neuronWeight (θ j)) u.1 = 0
      · rw [hslope, mul_zero, add_zero] at hzero
        exact hx₀j hzero
      · have hteq : t = -ridgeParam (θ j) x₀ / inner ℝ (neuronWeight (θ j)) u.1 := by
          rw [eq_div_iff hslope]
          simp only [ridgeParam_apply, ridgeAffine_apply]
          linarith
        refine ht_not_root
          (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩))
        simp [hji, hslope, hteq]

end Nondegeneracy

/-! ### Section 2: ReLU--Polynomial Symmetry (Remark 4.2) -/

section Symmetry

/-- Elementary ReLU--polynomial identity (Remark 4.2):
`σ_r(t) + (-1)^r σ_r(-t) = t^r` for every `r ≥ 1` and `t ∈ ℝ`. -/
theorem posPow_add_neg_eq_pow {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    SimplexSpline.posPow r t + (-1 : ℝ) ^ r * SimplexSpline.posPow r (-t) = t ^ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rcases le_total 0 t with ht | ht
  · rw [SimplexSpline.posPow_of_nonneg ht]
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp
    · rw [SimplexSpline.posPow_of_neg (neg_lt_zero.mpr hpos), mul_zero, add_zero]
  · rw [SimplexSpline.posPow_of_nonneg (neg_nonneg.mpr ht)]
    rcases eq_or_lt_of_le ht with rfl | hneg
    · simp
    · rw [SimplexSpline.posPow_of_neg hneg, zero_add, neg_pow t (m + 1), ← mul_assoc, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Zero-order ReLU reflection identity away from `0`: `σ_0(t) + σ_0(-t) = 1` for `t ≠ 0`. -/
theorem posPow_zero_add_neg_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    SimplexSpline.posPow 0 t + SimplexSpline.posPow 0 (-t) = 1 := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · rw [SimplexSpline.posPow_of_neg hneg,
      SimplexSpline.posPow_of_nonneg (neg_nonneg.mpr hneg.le)]
    simp
  · exact (ht rfl).elim
  · rw [SimplexSpline.posPow_of_nonneg hpos.le, SimplexSpline.posPow_of_neg (neg_lt_zero.mpr hpos)]
    simp

end Symmetry

/-! ### Section 3: Induction of Linear Independence (Lemma 4.3) -/

section InductionOfLinearIndependence

private lemma hasDerivAt_posPow_ridgeAffine_line {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : ridgeAffine ω b x ≠ 0) (r : ℕ) :
    HasDerivAt
      (fun t : ℝ ↦ SimplexSpline.posPow (r + 1) (ridgeAffine ω b (x + t • v)))
      (((r + 1 : ℕ) : ℝ) * inner ℝ ω v * SimplexSpline.posPow r (ridgeAffine ω b x)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ridgeAffine ω b (x + t • v)) (inner ℝ ω v) 0 := by
    have hfun : (fun t : ℝ ↦ ridgeAffine ω b (x + t • v)) =
        fun t : ℝ ↦ ridgeAffine ω b x + t * inner ℝ ω v := by
      ext t
      simp only [ridgeAffine_apply, inner_add_right, real_inner_smul_right]
      ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ ω v)).const_add (ridgeAffine ω b x)
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : (fun t : ℝ ↦ SimplexSpline.posPow (r + 1) (ridgeAffine ω b (x + t • v))) =ᶠ[nhds 0]
        fun _ ↦ (0 : ℝ) := by
      have hcont : Continuous fun t : ℝ ↦ ridgeAffine ω b (x + t • v) :=
        (lipschitzWith_ridgeAffine ω b).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
        (by simpa using hneg)] with t ht
      exact SimplexSpline.posPow_of_neg ht
    rw [SimplexSpline.posPow_of_neg hneg, mul_zero]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  · have hev : (fun t : ℝ ↦ SimplexSpline.posPow (r + 1) (ridgeAffine ω b (x + t • v))) =ᶠ[nhds 0]
        fun t : ℝ ↦ (ridgeAffine ω b (x + t • v)) ^ (r + 1) := by
      have hcont : Continuous fun t : ℝ ↦ ridgeAffine ω b (x + t • v) :=
        (lipschitzWith_ridgeAffine ω b).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
        (by simpa using hpos)] with t ht
      exact SimplexSpline.posPow_of_nonneg (le_of_lt ht)
    rw [SimplexSpline.posPow_of_nonneg hpos.le]
    have hpow := (hlin.pow (r + 1)).congr_of_eventuallyEq hev
    simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using hpow

/-- Single-step induction of `AEEqFun` linear independence from order `r` to `r + 1`. -/
theorem linearIndependent_ridgeActivationAE_succ {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    {ω : Fin n → EuclideanSpace ℝ (Fin d)} (hω : ∀ i, ω i ≠ 0)
    (b : Fin n → ℝ) {r : ℕ}
    (hr : LinearIndependent ℝ (ridgeActivationAE Ω ω b r)) :
    LinearIndependent ℝ (ridgeActivationAE Ω ω b (r + 1)) := by
  have hL : ∀ i ∈ (Finset.univ : Finset (Fin n)), innerSL ℝ (ω i) ≠ 0 := by
    intro i _ h0
    apply hω i
    have := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ f (ω i)) h0
    simpa [inner_self_eq_zero] using this
  obtain ⟨v, hv⟩ := exists_vector_forall_ne_zero Finset.univ (fun i ↦ innerSL ℝ (ω i)) hL
  rw [Fintype.linearIndependent_iff] at hr ⊢
  intro c hc
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ i : Fin n, c i * SimplexSpline.posPow (r + 1) (ridgeAffine (ω i) (b i) x)
  have hf_cont : Continuous f := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact continuous_const.mul ((SimplexSpline.continuous_posPow_succ r).comp
      (lipschitzWith_ridgeAffine (ω i) (b i)).continuous)
  have hf_ae : f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    have h1 : (⇑(∑ i : Fin n, c i • ridgeActivationAE Ω ω b (r + 1) i)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
      refine (AEEqFun.coeFn_fun_finsetSum Finset.univ _).trans ?_
      have hterm : ∀ i : Fin n,
          (fun x ↦ (c i • ridgeActivationAE Ω ω b (r + 1) i) x) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ c i * SimplexSpline.posPow (r + 1) (ridgeAffine (ω i) (b i) x) := fun i ↦ by
        filter_upwards [AEEqFun.coeFn_smul (c i) (ridgeActivationAE Ω ω b (r + 1) i),
          ridgeActivationAE_coe_ae Ω ω b (r + 1) i] with x hx1 hx2
        simp only [Pi.smul_apply, smul_eq_mul] at hx1 ⊢
        rw [hx1, hx2]
      filter_upwards [Filter.eventually_all.mpr hterm] with x hx
      exact Finset.sum_congr rfl fun i _ ↦ hx i
    have h2 : (⇑(∑ i : Fin n, c i • ridgeActivationAE Ω ω b (r + 1) i)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      rw [hc]
      exact AEEqFun.coeFn_zero
    exact h1.symm.trans h2
  have hf_on := eqOn_zero_of_ae_restrict_eq_zero Ω hf_cont.continuousOn hf_ae
  let d' : Fin n → ℝ := fun i ↦ c i * ((r + 1 : ℕ) : ℝ) * inner ℝ (ω i) v
  have hd_zero : ∀ i : Fin n, d' i = 0 := by
    apply hr d'
    apply AEEqFun.ext
    have hsum : (⇑(∑ i : Fin n, d' i • ridgeActivationAE Ω ω b r i)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin n, d' i * SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x) := by
      refine (AEEqFun.coeFn_fun_finsetSum Finset.univ _).trans ?_
      have hterm : ∀ i : Fin n,
          (fun x ↦ (d' i • ridgeActivationAE Ω ω b r i) x) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ d' i * SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x) := fun i ↦ by
        filter_upwards [AEEqFun.coeFn_smul (d' i) (ridgeActivationAE Ω ω b r i),
          ridgeActivationAE_coe_ae Ω ω b r i] with x hx1 hx2
        simp only [Pi.smul_apply, smul_eq_mul] at hx1 ⊢
        rw [hx1, hx2]
      filter_upwards [Filter.eventually_all.mpr hterm] with x hx
      exact Finset.sum_congr rfl fun i _ ↦ hx i
    have hnull_union : ∀ᵐ x ∂volume, ∀ i : Fin n, ridgeAffine (ω i) (b i) x ≠ 0 := by
      rw [ae_all_iff]
      intro i
      have hmeas0 : volume {x : EuclideanSpace ℝ (Fin d) | ridgeAffine (ω i) (b i) x = 0} = 0 :=
        measure_ridgeAffine_eq_zero_of_ne_zero (hω i) (b i)
      exact mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hmeas0)
    have hderiv_ae :
        (fun x ↦ ∑ i : Fin n, d' i * SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
      filter_upwards [hnull_union] with x hne hxΩ
      have hderiv_f : HasDerivAt (fun t : ℝ ↦ f (x + t • v))
          (∑ i : Fin n, d' i * SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x)) 0 := by
        simpa [f, d', mul_assoc] using
          HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
            (hasDerivAt_posPow_ridgeAffine_line (hne i) r).const_mul (c i)
      have hev_f : (fun t : ℝ ↦ f (x + t • v)) =ᶠ[nhds 0] fun _ ↦ (0 : ℝ) := by
        have hcont_line : Continuous fun t : ℝ ↦ x + t • v :=
          continuous_const.add (continuous_id.smul continuous_const)
        filter_upwards [(Ω.isOpen.preimage hcont_line).mem_nhds
          (by simpa using hxΩ)] with t ht
        exact hf_on _ ht
      have hderiv0 : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_f
      exact hderiv_f.unique hderiv0
    exact hsum.trans (hderiv_ae.trans AEEqFun.coeFn_zero.symm)
  intro i
  have hdi := hd_zero i
  have hrpos : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hvi : inner ℝ (ω i) v ≠ 0 := hv i (Finset.mem_univ i)
  have h1 : c i * ((r + 1 : ℕ) : ℝ) = 0 := (mul_eq_zero.mp hdi).resolve_right hvi
  exact (mul_eq_zero.mp h1).resolve_right hrpos

/-- Induction of `AEEqFun` linear independence (Lemma 4.3): linear independence of
`{σ_r(s_i)}_{i=1}^n` on `Ω` implies linear independence of `{σ_m(s_i)}_{i=1}^n` for all `m ≥ r`. -/
theorem linearIndependent_ridgeActivationAE_of_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    {ω : Fin n → EuclideanSpace ℝ (Fin d)} (hω : ∀ i, ω i ≠ 0)
    (b : Fin n → ℝ) {r m : ℕ} (hrm : r ≤ m)
    (hr : LinearIndependent ℝ (ridgeActivationAE Ω ω b r)) :
    LinearIndependent ℝ (ridgeActivationAE Ω ω b m) := by
  induction m, hrm using Nat.le_induction with
  | base => exact hr
  | succ k _ ih => exact linearIndependent_ridgeActivationAE_succ Ω hω b ih

/-- Induction of `AEEqFun` linear independence for normalized neuron parameters `θ`. -/
theorem linearIndependent_neuronActivationAE_of_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {r m : ℕ} (hrm : r ≤ m)
    (hr : LinearIndependent ℝ (neuronActivationAE Ω θ r)) :
    LinearIndependent ℝ (neuronActivationAE Ω θ m) := by
  rw [neuronActivationAE_def] at hr ⊢
  exact linearIndependent_ridgeActivationAE_of_le Ω hω _ hrm hr

/-- Pointwise induction of linear independence on `Ω` for orders `1 ≤ r ≤ m`. -/
theorem linearIndependent_ridgeActivationOn_of_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    {ω : Fin n → EuclideanSpace ℝ (Fin d)} (hω : ∀ i, ω i ≠ 0)
    (b : Fin n → ℝ) {r m : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (hr : LinearIndependent ℝ (ridgeActivationOn Ω ω b r)) :
    LinearIndependent ℝ (ridgeActivationOn Ω ω b m) :=
  linearIndependent_ridgeActivationOn_of_ae Ω ω b m
    (linearIndependent_ridgeActivationAE_of_le Ω hω b hrm
      ((linearIndependent_ridgeActivationAE_iff_on Ω ω b hr1).mpr hr))

/-- Pointwise induction of linear independence for normalized neuron parameters `θ`
(`1 ≤ r ≤ m`). -/
theorem linearIndependent_neuronActivationOn_of_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {r m : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (hr : LinearIndependent ℝ (neuronActivationOn Ω θ r)) :
    LinearIndependent ℝ (neuronActivationOn Ω θ m) := by
  rw [neuronActivationOn_def] at hr ⊢
  exact linearIndependent_ridgeActivationOn_of_le Ω hω _ hr1 hrm hr

end InductionOfLinearIndependence

/-! ### Section 4: Sufficient Geometric Condition (Lemma 4.4) -/

section SufficientGeometricCondition

open Polynomial in
private lemma exists_poly_eval_eq_polyScalar_line {d : ℕ} (x₀ v : EuclideanSpace ℝ (Fin d))
    {r : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r) :
    ∃ P : ℝ[X], ∀ t : ℝ, P.eval t = f (x₀ + t • v) := by
  obtain ⟨c, hc_mem, rfl⟩ := ExteriorCalculus.exists_homog_decomp_of_mem_polyScalar x₀ hf
  refine ⟨∑ p : Fin (r + 1), Polynomial.C (c p (x₀ + v)) * Polynomial.X ^ p.val, fun t ↦ ?_⟩
  rw [Polynomial.eval_finsetSum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ExteriorCalculus.eval_add_smul_of_mem_homogPolyScalarAt (hc_mem p) v t, mul_comm]

open Polynomial in
private lemma coeff_eq_zero_of_eqOn_sdiff_hyperplanes {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) (r : ℕ) (c : Fin n → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r)
    (hzero_U₀ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) \
        ⋃ j : Fin n, {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ j) x = 0},
      (∑ j : Fin n, c j * SimplexSpline.posPow r (ridgeParam (θ j) x)) + p x = 0) :
    ∀ i : Fin n, c i = 0 := by
  classical
  intro i
  obtain ⟨xᵢ, hxᵢΩ, hxᵢ_zero, hxᵢ_ne⟩ := h.exists_mem_open_hyperplane_diff i
  let ωᵢ := neuronWeight (θ i)
  have hωᵢ : ωᵢ ≠ 0 := h.neuronWeight_ne_zero i
  have hnorm2 : 0 < ‖ωᵢ‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hωᵢ)
  let U : Set ℝ :=
    {t : ℝ | xᵢ + t • ωᵢ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ j ∈ Finset.univ.erase i,
        0 < ridgeParam (θ j) xᵢ * ridgeParam (θ j) (xᵢ + t • ωᵢ)}
  have hU_open : IsOpen U := by
    have hline : Continuous fun t : ℝ ↦ xᵢ + t • ωᵢ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h2 : IsOpen (⋂ j ∈ Finset.univ.erase i,
        {t : ℝ | 0 < ridgeParam (θ j) xᵢ * ridgeParam (θ j) (xᵢ + t • ωᵢ)}) := by
      refine isOpen_biInter_finset fun j _ ↦ ?_
      have hcont_j : Continuous fun t : ℝ ↦
          ridgeParam (θ j) xᵢ * ridgeParam (θ j) (xᵢ + t • ωᵢ) := by
        rw [ridgeParam_def]
        exact continuous_const.mul ((lipschitzWith_ridgeAffine _ _).continuous.comp hline)
      exact isOpen_lt continuous_const hcont_j
    convert (Ω.isOpen.preimage hline).inter h2 using 1
    ext t
    simp [U]
  have h0U : (0 : ℝ) ∈ U := by
    refine ⟨by simpa using hxᵢΩ, fun j hj ↦ ?_⟩
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simpa using mul_self_pos.mpr (hxᵢ_ne j hji)
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  obtain ⟨P_line, hP_line⟩ := exists_poly_eval_eq_polyScalar_line xᵢ ωᵢ hp
  let P_j : Fin n → ℝ[X] := fun j ↦
    if 0 < ridgeParam (θ j) xᵢ then
      (Polynomial.C (ridgeParam (θ j) xᵢ) +
        Polynomial.C (inner ℝ (neuronWeight (θ j)) ωᵢ) * Polynomial.X) ^ r
    else 0
  let Q : ℝ[X] :=
    -(P_line + ∑ j ∈ Finset.univ.erase i, Polynomial.C (c j) * P_j j)
  have hQ_eq : ∀ t ∈ Metric.ball (0 : ℝ) δ, t ≠ 0 →
      c i * (‖ωᵢ‖ ^ 2) ^ r * SimplexSpline.posPow r t = Q.eval t := by
    intro t ht ht0
    obtain ⟨htΩ, htsign⟩ := hδball ht
    have ht_off : xᵢ + t • ωᵢ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) \
        ⋃ j : Fin n, {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ j) x = 0} := by
      refine ⟨htΩ, fun hmem ↦ ?_⟩
      rw [Set.mem_iUnion] at hmem
      obtain ⟨j, hj⟩ := hmem
      by_cases hji : j = i
      · subst hji
        simp only [Set.mem_ofPred_eq, ridgeParam_apply, ridgeAffine_apply, inner_add_right,
          real_inner_smul_right] at hxᵢ_zero hj
        have hlin : ‖ωᵢ‖ ^ 2 * t = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          linarith
        exact (mul_eq_zero.mp hlin).elim (fun h0 ↦ hnorm2.ne' h0) ht0
      · have hprod := htsign j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        have hj0 : ridgeParam (θ j) (xᵢ + t • ωᵢ) = 0 := hj
        rw [hj0, mul_zero] at hprod
        exact lt_irrefl 0 hprod
    have hsum_t := hzero_U₀ (xᵢ + t • ωᵢ) ht_off
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum_t
    have hi_term :
        SimplexSpline.posPow r (ridgeParam (θ i) (xᵢ + t • ωᵢ)) =
          (‖ωᵢ‖ ^ 2) ^ r * SimplexSpline.posPow r t := by
      have hri : ridgeParam (θ i) (xᵢ + t • ωᵢ) = ‖ωᵢ‖ ^ 2 * t := by
        simp only [ridgeParam_apply, ridgeAffine_apply, inner_add_right,
          real_inner_smul_right] at hxᵢ_zero ⊢
        rw [← real_inner_self_eq_norm_sq]
        linarith
      rw [hri, posPow_mul_of_pos hnorm2 t]
    have hj_term : ∀ j ∈ Finset.univ.erase i,
        c j * SimplexSpline.posPow r (ridgeParam (θ j) (xᵢ + t • ωᵢ)) =
          (Polynomial.C (c j) * P_j j).eval t := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hprod := htsign j hj
      simp only [P_j, Polynomial.eval_mul, Polynomial.eval_C]
      split_ifs with hpos
      · have ht_pos : 0 < ridgeParam (θ j) (xᵢ + t • ωᵢ) := by nlinarith
        rw [SimplexSpline.posPow_of_nonneg ht_pos.le]
        simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, ridgeParam_apply, ridgeAffine_apply,
          inner_add_right, real_inner_smul_right]
        ring
      · have hneg : ridgeParam (θ j) xᵢ < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hxᵢ_ne j hji)
        have ht_neg : ridgeParam (θ j) (xᵢ + t • ωᵢ) < 0 := by nlinarith
        rw [SimplexSpline.posPow_of_neg ht_neg, mul_zero, Polynomial.eval_zero, mul_zero]
    rw [hi_term] at hsum_t
    have herase :
        ∑ j ∈ Finset.univ.erase i, c j * SimplexSpline.posPow r (ridgeParam (θ j) (xᵢ + t • ωᵢ)) =
          ∑ j ∈ Finset.univ.erase i, (Polynomial.C (c j) * P_j j).eval t :=
      Finset.sum_congr rfl hj_term
    rw [herase] at hsum_t
    have hQ_eval : Q.eval t =
        -(p (xᵢ + t • ωᵢ) + ∑ j ∈ Finset.univ.erase i, (Polynomial.C (c j) * P_j j).eval t) := by
      simp only [Q, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_finsetSum, hP_line]
    linarith
  have hQ_zero : Q = 0 := by
    by_contra hQne
    have hfin : {t : ℝ | Polynomial.IsRoot Q t}.Finite := by
      refine (Q.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot] at ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne]
      exact ht
    have hsub : Set.Ioo (-δ) 0 ⊆ {t : ℝ | Polynomial.IsRoot Q t} := by
      intro t ht
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot]
      have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨ht.1, ht.2.trans hδpos⟩
      have h0 := hQ_eq t ht_ball ht.2.ne
      rw [SimplexSpline.posPow_of_neg ht.2, mul_zero] at h0
      exact h0.symm
    exact (Set.Ioo_infinite (by linarith : -δ < 0)) (hfin.subset hsub)
  have hhalf_ball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδpos)]
    linarith
  have hhalf := hQ_eq (δ / 2) hhalf_ball (half_pos hδpos).ne'
  rw [hQ_zero, Polynomial.eval_zero, SimplexSpline.posPow_of_nonneg (half_pos hδpos).le] at hhalf
  have hpow_ne : (‖ωᵢ‖ ^ 2) ^ r ≠ 0 := pow_ne_zero r hnorm2.ne'
  have hhalf_ne : (δ / 2) ^ r ≠ 0 := pow_ne_zero r (half_pos hδpos).ne'
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp hhalf).resolve_right hhalf_ne)).resolve_right hpow_ne)

private lemma coeff_eq_zero_of_ae_posPow_add_poly_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) (r : ℕ) (c : Fin n → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r)
    (hae_sum :
      (fun x ↦ (∑ j : Fin n, c j * SimplexSpline.posPow r (ridgeParam (θ j) x)) + p x)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0) :
    ∀ i : Fin n, c i = 0 := by
  have hU₀_open : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ j : Fin n, {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ j) x = 0}) :=
    Ω.isOpen.sdiff (isClosed_iUnion_of_finite fun j ↦ by
      simpa [ridgeParam_def] using
        isClosed_ridgeAffine_eq_zero (neuronWeight (θ j)) (neuronBias (θ j)))
  have hcont_off : ContinuousOn
      (fun x ↦ (∑ j : Fin n, c j * SimplexSpline.posPow r (ridgeParam (θ j) x)) + p x)
      ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
        ⋃ j : Fin n, {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ j) x = 0}) := by
    refine ContinuousOn.add ?_
      (ExteriorCalculus.contDiff_of_mem_polyScalar hp).continuous.continuousOn
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.mul ?_
    intro x hx
    have hcont_j : Continuous (ridgeParam (θ j)) := by
      rw [ridgeParam_def]
      exact (lipschitzWith_ridgeAffine _ _).continuous
    have hne_j : ridgeParam (θ j) x ≠ 0 := fun h0 ↦ hx.2 (Set.mem_iUnion.mpr ⟨j, h0⟩)
    rcases lt_or_gt_of_ne hne_j with hneg | hpos
    · have hev : (fun y ↦ SimplexSpline.posPow r (ridgeParam (θ j) y)) =ᶠ[nhds x]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt hcont_j continuous_const).mem_nhds hneg] with y hy
        exact SimplexSpline.posPow_of_neg hy
      exact continuousWithinAt_const.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
        (SimplexSpline.posPow_of_neg hneg)
    · have hev : (fun y ↦ SimplexSpline.posPow r (ridgeParam (θ j) y)) =ᶠ[nhds x]
          fun y ↦ (ridgeParam (θ j) y) ^ r := by
        filter_upwards [(isOpen_lt continuous_const hcont_j).mem_nhds hpos] with y hy
        exact SimplexSpline.posPow_of_nonneg (le_of_lt hy)
      exact ((hcont_j.pow r).continuousWithinAt).congr_of_eventuallyEq
        (hev.filter_mono nhdsWithin_le_nhds) (SimplexSpline.posPow_of_nonneg hpos.le)
  have hae_U₀ :
      (fun x ↦ (∑ j : Fin n, c j * SimplexSpline.posPow r (ridgeParam (θ j) x)) + p x) =ᵐ[
        volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
          ⋃ j : Fin n, {x : EuclideanSpace ℝ (Fin d) | ridgeParam (θ j) x = 0})] 0 :=
    ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hae_sum
  exact coeff_eq_zero_of_eqOn_sdiff_hyperplanes h r c hp
    (Measure.eqOn_open_of_ae_eq hae_U₀ hU₀_open hcont_off continuousOn_const)

/-- Trivial intersection of linearized neural space and polynomials on `Ω` (Lemma 4.4):
`L_n^r(Θ) ∩ 𝒫_r(Ω) = {0}` under `IsNondegenerateNeurons`. -/
theorem disjoint_linearizedSpaceOn_polySpaceOn {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) (r : ℕ) :
    Disjoint (linearizedSpaceOn Ω θ r) (polySpaceOn Ω r) := by
  rw [Submodule.disjoint_def]
  intro g hgL hgP
  rw [linearizedSpaceOn_def, Submodule.mem_span_range_iff_exists_fun] at hgL
  obtain ⟨c, rfl⟩ := hgL
  rw [mem_polySpaceOn_iff] at hgP
  obtain ⟨p, hp, hgp⟩ := hgP
  have heq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (∑ j : Fin n, c j * SimplexSpline.posPow r (ridgeParam (θ j) x)) + (-p) x = 0 := by
    intro x hx
    have hpt := congrArg (fun u : Ω → ℝ ↦ u ⟨x, hx⟩) hgp
    simp only [Finset.sum_apply, Pi.smul_apply, neuronActivationOn_apply, smul_eq_mul,
      Pi.neg_apply] at hpt ⊢
    linarith
  have hc := coeff_eq_zero_of_eqOn_sdiff_hyperplanes h r c (Submodule.neg_mem _ hp)
    fun x hx ↦ heq x hx.1
  simp [hc]

/-- Trivial intersection of `AEEqFun` linearized neural space and polynomials on `Ω` (Lemma 4.4). -/
theorem disjoint_linearizedSpaceAE_polySpaceAE {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) (r : ℕ) :
    Disjoint (linearizedSpaceAE Ω θ r) (polySpaceAE Ω r) := by
  rw [Submodule.disjoint_def]
  intro u huL huP
  rw [linearizedSpaceAE_def, Submodule.mem_span_range_iff_exists_fun] at huL
  obtain ⟨c, huc⟩ := huL
  rw [mem_polySpaceAE_iff] at huP
  obtain ⟨p, hp, hmeas, hup⟩ := huP
  have h1 : (⇑(∑ j : Fin n, c j • neuronActivationAE Ω θ r j)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ j : Fin n, c j * SimplexSpline.posPow r (ridgeParam (θ j) x) := by
    refine (AEEqFun.coeFn_fun_finsetSum Finset.univ _).trans ?_
    have hterm : ∀ j : Fin n,
        (fun x ↦ (c j • neuronActivationAE Ω θ r j) x) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ c j * SimplexSpline.posPow r (ridgeParam (θ j) x) := fun j ↦ by
      filter_upwards [AEEqFun.coeFn_smul (c j) (neuronActivationAE Ω θ r j),
        neuronActivationAE_coe_ae Ω θ r j] with x hx1 hx2
      simp only [Pi.smul_apply, smul_eq_mul] at hx1 ⊢
      rw [hx1, hx2]
    filter_upwards [Filter.eventually_all.mpr hterm] with x hx
    exact Finset.sum_congr rfl fun j _ ↦ hx j
  have h2 : (⇑u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] p := by
    rw [hup]
    exact AEEqFun.coeFn_mk p hmeas
  have hae_sum :
      (fun x ↦ (∑ j : Fin n, c j * SimplexSpline.posPow r (ridgeParam (θ j) x)) + (-p) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    filter_upwards [h1, h2] with x hx1 hx2
    rw [← huc] at hx2
    simp only [Pi.zero_apply, Pi.neg_apply]
    linarith
  have hc_zero := coeff_eq_zero_of_ae_posPow_add_poly_eq_zero h r c (Submodule.neg_mem _ hp) hae_sum
  rw [← huc]
  simp [hc_zero]

/-- Pointwise linear independence of `{σ_r(s_i)}_{i=1}^n` on `Ω` under `IsNondegenerateNeurons`
(Lemma 4.4). -/
theorem linearIndependent_neuronActivationOn_of_nondegenerate {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) (r : ℕ) :
    LinearIndependent ℝ (neuronActivationOn Ω θ r) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (∑ j : Fin n, c j * SimplexSpline.posPow r (ridgeParam (θ j) x)) +
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    intro x hx
    have hpt := congrArg (fun u : Ω → ℝ ↦ u ⟨x, hx⟩) hc
    simpa [Finset.sum_apply, Pi.smul_apply, neuronActivationOn_apply, smul_eq_mul] using hpt
  exact coeff_eq_zero_of_eqOn_sdiff_hyperplanes h r c (Submodule.zero_mem _)
    fun x hx ↦ heq x hx.1

/-- `AEEqFun` linear independence of `{σ_r(s_i)}_{i=1}^n` on `Ω` under `IsNondegenerateNeurons`
(Lemma 4.4). -/
theorem linearIndependent_neuronActivationAE_of_nondegenerate {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) (r : ℕ) :
    LinearIndependent ℝ (neuronActivationAE Ω θ r) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : (⇑(∑ j : Fin n, c j • neuronActivationAE Ω θ r j)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ j : Fin n, c j * SimplexSpline.posPow r (ridgeParam (θ j) x) := by
    refine (AEEqFun.coeFn_fun_finsetSum Finset.univ _).trans ?_
    have hterm : ∀ j : Fin n,
        (fun x ↦ (c j • neuronActivationAE Ω θ r j) x) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ c j * SimplexSpline.posPow r (ridgeParam (θ j) x) := fun j ↦ by
      filter_upwards [AEEqFun.coeFn_smul (c j) (neuronActivationAE Ω θ r j),
        neuronActivationAE_coe_ae Ω θ r j] with x hx1 hx2
      simp only [Pi.smul_apply, smul_eq_mul] at hx1 ⊢
      rw [hx1, hx2]
    filter_upwards [Filter.eventually_all.mpr hterm] with x hx
    exact Finset.sum_congr rfl fun j _ ↦ hx j
  have hae_sum :
      (fun x ↦ (∑ j : Fin n, c j * SimplexSpline.posPow r (ridgeParam (θ j) x)) +
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    filter_upwards [h1,
      AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin d)) (β := ℝ)
        (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 h0
    rw [hc] at hx1
    simp only [Pi.zero_apply, add_zero] at hx1 h0 ⊢
    exact hx1.symm.trans h0
  exact coeff_eq_zero_of_ae_posPow_add_poly_eq_zero h r c (Submodule.zero_mem _) hae_sum

/-- Non-vacuity witness: on the open unit ball in `ℝ^2`, the coordinate-axis unit neurons
`(1, 0, 0)` and `(0, 1, 0)` satisfy `IsNondegenerateNeurons` and yield linearly independent
activations for every order `r`. -/
theorem exists_nondegenerateNeurons_unitBall_two :
    ∃ θ : Fin 2 → EuclideanSpace ℝ (Fin 3),
      IsNondegenerateNeurons 2 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ θ ∧
        ∀ r : ℕ, LinearIndependent ℝ
          (neuronActivationAE ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ θ r) := by
  let θ : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  have hnondeg : IsNondegenerateNeurons 2 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ θ := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [θ]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · constructor
        · intro heq
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
          simp [θ] at h0
        · intro heq
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
          simp [θ] at h0
      · constructor
        · intro heq
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
          simp [θ] at h1
        · intro heq
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
          simp [θ] at h1
    · intro i
      refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
      fin_cases i <;> simp [θ, ridgeParam_apply, ridgeAffine_apply, neuronBias_def]
  exact ⟨θ, hnondeg, fun r ↦ linearIndependent_neuronActivationAE_of_nondegenerate hnondeg r⟩

end SufficientGeometricCondition

end Papers.arxiv_2607_22478
