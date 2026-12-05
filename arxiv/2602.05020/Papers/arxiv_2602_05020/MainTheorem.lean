module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lars Grüne and Mario Sperl,
"Decaying Sensitivity of the Zero Solution for a Class of Nonlinear Optimal Control Problems",
arXiv:2602.05020 (v2), https://arxiv.org/abs/2602.05020.
Original paper copyright (c) 2026 Lars Grüne and Mario Sperl, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2602.05020/README.md.
-/

public import Papers.arxiv_2602_05020.ReducedOCP

/-!
# Main Result: Exponential Spatial Decay of Sensitivity of the Zero Solution

This module formalizes Section 3 (`\label{sec:main_result}`, Theorem 1 `\label{thm:main}`,
`\eqref{eq:main_inequ}`, the singleton case $\mathcal{W} = \{j\}$, and Remark 1
`\label{rem:dimension_independent}`) and Section 4.3 (`\label{subsec:proof_main}`,
`\eqref{eq:vk}`, `\eqref{eq:indasm}`, `\eqref{eq:W_k_star}`) of Grüne and Sperl
(`arXiv:2602.05020v2`):

1. **Dimension-independent decay constants (`\label{thm:main}`,
   `\label{rem:dimension_independent}`)**: `initDecayConst` ($C_{\mathrm{init}}$),
   `propDecayConst` ($C_{\mathrm{prop}}$), `halfSensitivityScale` ($\widehat{S}$),
   `sensitivityScale` ($S$), `sensitivityBlockStep` ($q = \lceil S \rceil^2 \ge 1$), and
   `sensitivityRate` ($\rho = 2^{-1/q} \in (0, 1)$), depending solely on
   $(C, \sigma, \mu, M_Q, M_R)$ and independently of the subsystem count $s$ and state/control
   dimensions $n_i, m_i$.
2. **Distance level sets (`\label{subsec:proof_main}`)**: `distGeSet` ($V_k$) and `distEqSet`
   ($W_k$), monotonicity, boundary separation, and finite-graph level decomposition.
3. **Block-step induction (`\eqref{eq:vk}`, `\eqref{eq:indasm}`, `\eqref{eq:W_k_star}`)**:
   pigeonhole selection `exists_mem_Ico_le_of_sum_le` and inductive $L_2$-norm decay
   `l2SubvecNorm_distGeSet_block_le` across blocks of size $q$.
4. **Main exponential spatial decay theorem and singleton corollary (`\eqref{eq:main_inequ}`)**:
   `decaying_sensitivity_zero_solution` for arbitrary target subsets $\mathcal{W} \subseteq
   \mathcal{V}$ and `decaying_sensitivity_singleton` for $\mathcal{W} = \{j\}$.

## Main declarations

* `Papers.«arxiv-2602.05020».initDecayConst`, `Papers.«arxiv-2602.05020».propDecayConst`,
  `Papers.«arxiv-2602.05020».halfSensitivityScale`, `Papers.«arxiv-2602.05020».sensitivityScale`,
  `Papers.«arxiv-2602.05020».sensitivityBlockStep`, `Papers.«arxiv-2602.05020».sensitivityRate`.
* `Papers.«arxiv-2602.05020».distGeSet`, `Papers.«arxiv-2602.05020».distEqSet`,
  `Papers.«arxiv-2602.05020».distGeSet_zero`, `Papers.«arxiv-2602.05020».distGeSet_antitone`,
  `Papers.«arxiv-2602.05020».subset_distGeSet_of_graphDistToSet`,
  `Papers.«arxiv-2602.05020».disjoint_distGeSet_succ_distEqSet`,
  `Papers.«arxiv-2602.05020».mem_distEqSet_of_graphDistToSet_distGeSet_succ_eq_one`,
  `Papers.«arxiv-2602.05020».distGeSet_eq_biUnion_distEqSet`.
* `Papers.«arxiv-2602.05020».exists_mem_Ico_le_of_sum_le`,
  `Papers.«arxiv-2602.05020».l2SubvecNorm_distGeSet_block_le`.
* `Papers.«arxiv-2602.05020».decaying_sensitivity_zero_solution`,
  `Papers.«arxiv-2602.05020».decaying_sensitivity_singleton`.

## Source correspondence

* Section 3, Theorem 1 (`\label{thm:main}`, `\eqref{eq:main_inequ}`) and Remark 1
  (`\label{rem:dimension_independent}`): `initDecayConst`, `propDecayConst`, `sensitivityScale`,
  `sensitivityBlockStep`, `sensitivityRate`, `decaying_sensitivity_zero_solution`.
* Section 3, Singleton corollary ($\mathcal{W} = \{j\}$): `decaying_sensitivity_singleton`.
* Section 4, Subsection 4.3 (`\label{subsec:proof_main}`, `\eqref{eq:vk}`, `\eqref{eq:indasm}`,
  `\eqref{eq:W_k_star}`): `distGeSet`, `distEqSet`, `exists_mem_Ico_le_of_sum_le`,
  `l2SubvecNorm_distGeSet_block_le`.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2602_05020

/-! ### 1. Sensitivity Constants and Decay Rate -/

section Constants

/-- Initial-perturbation gain $C_{\mathrm{init}} = \sqrt{(M_Q + M_R) / (2 \sigma \mu)} \, C$. -/
noncomputable def initDecayConst (C sigma mu M_Q M_R : ℝ) : ℝ :=
  Real.sqrt ((M_Q + M_R) / (2 * sigma * mu)) * C

/-- Boundary-propagation gain $C_{\mathrm{prop}} = 2 M_Q / \mu$. -/
noncomputable def propDecayConst (mu M_Q : ℝ) : ℝ :=
  2 * M_Q / mu

/-- Half sensitivity prefactor $\widehat{S} = \max\{C_{\mathrm{init}}, C_{\mathrm{prop}}\}$. -/
noncomputable def halfSensitivityScale (C sigma mu M_Q M_R : ℝ) : ℝ :=
  max (initDecayConst C sigma mu M_Q M_R) (propDecayConst mu M_Q)

/-- Sensitivity prefactor $S = 2 \max\{C_{\mathrm{init}}, C_{\mathrm{prop}}\}$. -/
noncomputable def sensitivityScale (C sigma mu M_Q M_R : ℝ) : ℝ :=
  2 * max (initDecayConst C sigma mu M_Q M_R) (propDecayConst mu M_Q)

/-- Graph-distance block step $q = \lceil S \rceil^2$. -/
noncomputable def sensitivityBlockStep (C sigma mu M_Q M_R : ℝ) : ℕ :=
  (Nat.ceil (sensitivityScale C sigma mu M_Q M_R)) ^ 2

/-- Spatial exponential decay base $\rho = 2^{-1 / q}$. -/
noncomputable def sensitivityRate (C sigma mu M_Q M_R : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 : ℝ) / (sensitivityBlockStep C sigma mu M_Q M_R : ℝ))

theorem initDecayConst_def (C sigma mu M_Q M_R : ℝ) :
    initDecayConst C sigma mu M_Q M_R = Real.sqrt ((M_Q + M_R) / (2 * sigma * mu)) * C := rfl

theorem propDecayConst_def (mu M_Q : ℝ) :
    propDecayConst mu M_Q = 2 * M_Q / mu := rfl

theorem halfSensitivityScale_def (C sigma mu M_Q M_R : ℝ) :
    halfSensitivityScale C sigma mu M_Q M_R =
      max (initDecayConst C sigma mu M_Q M_R) (propDecayConst mu M_Q) := rfl

theorem sensitivityScale_def (C sigma mu M_Q M_R : ℝ) :
    sensitivityScale C sigma mu M_Q M_R =
      2 * max (initDecayConst C sigma mu M_Q M_R) (propDecayConst mu M_Q) := rfl

theorem sensitivityScale_eq_two_mul_halfSensitivityScale (C sigma mu M_Q M_R : ℝ) :
    sensitivityScale C sigma mu M_Q M_R = 2 * halfSensitivityScale C sigma mu M_Q M_R := rfl

theorem sensitivityBlockStep_def (C sigma mu M_Q M_R : ℝ) :
    sensitivityBlockStep C sigma mu M_Q M_R =
      (Nat.ceil (sensitivityScale C sigma mu M_Q M_R)) ^ 2 := rfl

theorem sensitivityRate_def (C sigma mu M_Q M_R : ℝ) :
    sensitivityRate C sigma mu M_Q M_R =
      (2 : ℝ) ^ (-(1 : ℝ) / (sensitivityBlockStep C sigma mu M_Q M_R : ℝ)) := rfl

theorem initDecayConst_pos {C sigma mu M_Q M_R : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 < M_Q) (hMR : 0 < M_R) :
    0 < initDecayConst C sigma mu M_Q M_R := by
  rw [initDecayConst_def]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hC

theorem propDecayConst_pos {mu M_Q : ℝ} (hmu : 0 < mu) (hMQ : 0 < M_Q) :
    0 < propDecayConst mu M_Q := by
  rw [propDecayConst_def]; positivity

theorem halfSensitivityScale_pos {C sigma mu M_Q M_R : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 < M_Q) (hMR : 0 < M_R) :
    0 < halfSensitivityScale C sigma mu M_Q M_R :=
  lt_max_of_lt_left (initDecayConst_pos hC hsigma hmu hMQ hMR)

theorem sensitivityScale_pos {C sigma mu M_Q M_R : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 < M_Q) (hMR : 0 < M_R) :
    0 < sensitivityScale C sigma mu M_Q M_R := by
  rw [sensitivityScale_eq_two_mul_halfSensitivityScale]
  exact mul_pos zero_lt_two (halfSensitivityScale_pos hC hsigma hmu hMQ hMR)

theorem one_le_sensitivityBlockStep {C sigma mu M_Q M_R : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 < M_Q) (hMR : 0 < M_R) :
    1 ≤ sensitivityBlockStep C sigma mu M_Q M_R := by
  rw [sensitivityBlockStep_def]
  have hceil : 1 ≤ Nat.ceil (sensitivityScale C sigma mu M_Q M_R) :=
    Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (sensitivityScale_pos hC hsigma hmu hMQ hMR)).ne'
  exact one_le_pow₀ hceil

theorem four_mul_halfSensitivityScale_sq_le_sensitivityBlockStep {C sigma mu M_Q M_R : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 < M_Q) (hMR : 0 < M_R) :
    4 * (halfSensitivityScale C sigma mu M_Q M_R) ^ 2 ≤
      (sensitivityBlockStep C sigma mu M_Q M_R : ℝ) := by
  have hS_pos := sensitivityScale_pos hC hsigma hmu hMQ hMR
  have hS_le : sensitivityScale C sigma mu M_Q M_R ≤
      (Nat.ceil (sensitivityScale C sigma mu M_Q M_R) : ℝ) := Nat.le_ceil _
  calc
    4 * (halfSensitivityScale C sigma mu M_Q M_R) ^ 2
      = (sensitivityScale C sigma mu M_Q M_R) ^ 2 := by
        rw [sensitivityScale_eq_two_mul_halfSensitivityScale]; ring
    _ ≤ ((Nat.ceil (sensitivityScale C sigma mu M_Q M_R) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hS_pos.le hS_le 2
    _ = (sensitivityBlockStep C sigma mu M_Q M_R : ℝ) := by
        rw [sensitivityBlockStep_def, Nat.cast_pow]

theorem sensitivityRate_pos (C sigma mu M_Q M_R : ℝ) :
    0 < sensitivityRate C sigma mu M_Q M_R := by
  rw [sensitivityRate_def]
  exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _

theorem sensitivityRate_lt_one {C sigma mu M_Q M_R : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 < M_Q) (hMR : 0 < M_R) :
    sensitivityRate C sigma mu M_Q M_R < 1 := by
  rw [sensitivityRate_def]
  have hq : (0 : ℝ) < (sensitivityBlockStep C sigma mu M_Q M_R : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
      (one_le_sensitivityBlockStep hC hsigma hmu hMQ hMR))
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hq)

theorem sensitivityRate_pow_sensitivityBlockStep {C sigma mu M_Q M_R : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 < M_Q) (hMR : 0 < M_R) :
    (sensitivityRate C sigma mu M_Q M_R) ^ (sensitivityBlockStep C sigma mu M_Q M_R) = 1 / 2 := by
  let q := sensitivityBlockStep C sigma mu M_Q M_R
  have hq_ne : (q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one
      (one_le_sensitivityBlockStep hC hsigma hmu hMQ hMR)))
  calc
    (sensitivityRate C sigma mu M_Q M_R) ^ q
      = ((2 : ℝ) ^ (-(1 : ℝ) / (q : ℝ))) ^ (q : ℝ) := by
        rw [sensitivityRate_def, Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((-(1 : ℝ) / (q : ℝ)) * (q : ℝ)) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    _ = (2 : ℝ) ^ (-1 : ℝ) := by
        congr 1; field_simp [hq_ne]
    _ = 1 / 2 := by norm_num

end Constants

/-! ### 2. Graph-Distance Level Sets $V_k$ and $W_k$ -/

section LevelSets

variable {s : ℕ} {n : Fin s → ℕ}

/-- Superlevel set $V_k = \{i \in \mathcal{V} \mid \mathrm{d}_{\mathcal{G}}(i, i^*) \ge k\}$. -/
noncomputable def distGeSet
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i_star : Fin s) (k : ℕ) : Finset (Fin s) :=
  Finset.univ.filter fun i ↦ (k : ℕ∞) ≤ graphDist Q i i_star

/-- Level sphere $W_k = \{i \in \mathcal{V} \mid \mathrm{d}_{\mathcal{G}}(i, i^*) = k\}$. -/
noncomputable def distEqSet
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i_star : Fin s) (k : ℕ) : Finset (Fin s) :=
  Finset.univ.filter fun i ↦ graphDist Q i i_star = (k : ℕ∞)

/-- Disconnected node set
$U_\infty = \{i \in \mathcal{V} \mid \mathrm{d}_{\mathcal{G}}(i, i^*) = \top\}$. -/
noncomputable def distTopSet
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i_star : Fin s) : Finset (Fin s) :=
  Finset.univ.filter fun i ↦ graphDist Q i i_star = ⊤

theorem distGeSet_def (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i_star : Fin s) (k : ℕ) :
    distGeSet Q i_star k = Finset.univ.filter fun i ↦ (k : ℕ∞) ≤ graphDist Q i i_star := rfl

theorem distEqSet_def (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i_star : Fin s) (k : ℕ) :
    distEqSet Q i_star k = Finset.univ.filter fun i ↦ graphDist Q i i_star = (k : ℕ∞) := rfl

@[simp, grind =] theorem mem_distGeSet
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {i_star i : Fin s} {k : ℕ} :
    i ∈ distGeSet Q i_star k ↔ (k : ℕ∞) ≤ graphDist Q i i_star := by
  simp [distGeSet]

@[simp, grind =] theorem mem_distEqSet
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {i_star i : Fin s} {k : ℕ} :
    i ∈ distEqSet Q i_star k ↔ graphDist Q i i_star = (k : ℕ∞) := by
  simp [distEqSet]

@[simp, grind =] theorem mem_distTopSet
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {i_star i : Fin s} :
    i ∈ distTopSet Q i_star ↔ graphDist Q i i_star = ⊤ := by
  simp [distTopSet]

@[simp, grind =] theorem distGeSet_zero
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ) (i_star : Fin s) :
    distGeSet Q i_star 0 = Finset.univ := by
  ext i; simp

theorem distGeSet_antitone
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ) (i_star : Fin s) :
    Antitone (distGeSet Q i_star) := by
  intro k₁ k₂ hk i hi
  rw [mem_distGeSet] at hi ⊢
  exact (Nat.cast_le.mpr hk).trans hi

theorem subset_distGeSet_of_graphDistToSet
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {i_star : Fin s} {W : Finset (Fin s)} {k : ℕ}
    (hk : (k : ℕ∞) ≤ graphDistToSet Q i_star W) :
    W ⊆ distGeSet Q i_star k := by
  intro j hj
  rw [mem_distGeSet, graphDist_comm]
  exact (le_graphDistToSet_iff Q i_star W (k : ℕ∞)).mp hk j hj

theorem disjoint_distGeSet_succ_distEqSet
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i_star : Fin s) (k : ℕ) :
    Disjoint (distGeSet Q i_star (k + 1)) (distEqSet Q i_star k) := by
  refine Finset.disjoint_left.mpr fun i hi_ge hi_eq ↦ ?_
  rw [mem_distGeSet] at hi_ge
  rw [mem_distEqSet] at hi_eq
  rw [hi_eq] at hi_ge
  exact absurd (Nat.cast_le.mp hi_ge) (by omega)

theorem mem_distEqSet_of_graphDistToSet_distGeSet_succ_eq_one
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i_star : Fin s) (k : ℕ) :
    ∀ j : Fin s, graphDistToSet Q j (distGeSet Q i_star (k + 1)) = 1 →
      j ∈ distEqSet Q i_star k := by
  intro j hj1
  obtain ⟨hj_not_ge, u, hu_ge, hadj⟩ :=
    (graphDistToSet_eq_one_iff Q j (distGeSet Q i_star (k + 1))).mp hj1
  rw [mem_distGeSet] at hj_not_ge hu_ge
  have hju : graphDist Q u j = 1 := by
    rw [graphDist_comm, graphDist_eq_one_iff]; exact hadj
  have htri : ((k + 1 : ℕ) : ℕ∞) ≤ 1 + graphDist Q j i_star := by
    calc
      ((k + 1 : ℕ) : ℕ∞) ≤ graphDist Q u i_star := hu_ge
      _ ≤ graphDist Q u j + graphDist Q j i_star := graphDist_triangle Q u j i_star
      _ = 1 + graphDist Q j i_star := by rw [hju]
  rw [mem_distEqSet]
  generalize hd : graphDist Q j i_star = d at hj_not_ge htri
  induction d using ENat.recTopCoe with
  | top => exact absurd le_top hj_not_ge
  | coe m =>
    have hlt : ¬ k + 1 ≤ m := fun hle ↦ hj_not_ge (Nat.cast_le.mpr hle)
    have hge : k + 1 ≤ 1 + m := by exact_mod_cast htri
    exact congrArg Nat.cast (by omega : m = k)

theorem pairwiseDisjoint_distEqSet
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ) (i_star : Fin s) :
    (Set.univ : Set ℕ).PairwiseDisjoint (distEqSet Q i_star) := by
  intro k₁ _ k₂ _ hne
  refine Finset.disjoint_left.mpr fun i h1 h2 ↦ hne ?_
  rw [mem_distEqSet] at h1 h2
  rw [h1] at h2
  exact Nat.cast_injective h2

theorem graphDist_lt_card_of_ne_top
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {i j : Fin s} (hne : graphDist Q i j ≠ ⊤) :
    graphDist Q i j < (s : ℕ∞) := by
  have hreach : (couplingGraph Q).Reachable i j :=
    SimpleGraph.edist_ne_top_iff_reachable.mp hne
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hlen : p.length < s := by simpa using hp.length_lt
  exact lt_of_le_of_lt (SimpleGraph.edist_le p) (Nat.cast_lt.mpr hlen)

theorem distEqSet_eq_empty_of_le
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i_star : Fin s) {k : ℕ} (hk : s ≤ k) :
    distEqSet Q i_star k = ∅ := by
  ext i
  simp only [mem_distEqSet, Finset.notMem_empty, iff_false]
  intro heq
  have hlt := graphDist_lt_card_of_ne_top (Q := Q) (i := i) (j := i_star) (by simp [heq])
  rw [heq] at hlt
  exact absurd (Nat.cast_lt.mp hlt) (by omega)

theorem distGeSet_eq_distTopSet_union_biUnion_distEqSet
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i_star : Fin s) (m : ℕ) :
    distGeSet Q i_star m =
      distTopSet Q i_star ∪
        ((Finset.range (s + 1)).filter (fun k' ↦ m ≤ k')).biUnion (distEqSet Q i_star) := by
  ext i
  simp only [mem_distGeSet, Finset.mem_union, mem_distTopSet, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_range, mem_distEqSet]
  constructor
  · intro hm
    generalize hd : graphDist Q i i_star = d at hm ⊢
    induction d using ENat.recTopCoe with
    | top => exact Or.inl rfl
    | coe k' =>
      refine Or.inr ⟨k', ⟨?_, Nat.cast_le.mp hm⟩, rfl⟩
      have hlt := graphDist_lt_card_of_ne_top (Q := Q) (i := i) (j := i_star) (by simp [hd])
      rw [hd] at hlt
      exact Nat.lt_succ_of_lt (Nat.cast_lt.mp hlt)
  · rintro (htop | ⟨k', ⟨_, hmk'⟩, hdk'⟩)
    · rw [htop]; exact le_top
    · rw [hdk']; exact Nat.cast_le.mpr hmk'

theorem distGeSet_eq_biUnion_distEqSet
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {i_star : Fin s} (hconn : ∀ i : Fin s, graphDist Q i i_star ≠ ⊤) (m : ℕ) :
    distGeSet Q i_star m =
      ((Finset.range (s + 1)).filter (fun k' ↦ m ≤ k')).biUnion (distEqSet Q i_star) := by
  have htop_empty : distTopSet Q i_star = ∅ := by
    ext i; simp [hconn i]
  rw [distGeSet_eq_distTopSet_union_biUnion_distEqSet, htop_empty, Finset.empty_union]

end LevelSets

/-! ### 3. Pigeonhole Selection and Block-Step Induction -/

section BlockInduction

/-- Pigeonhole selection `\eqref{eq:W_k_star}`: if the sum of `q` nonnegative terms over
`Finset.Ico (q * k) (q * k + q)` is bounded by `(S_hat * (1 / 2) ^ k * x0_norm) ^ 2` with
`4 * S_hat ^ 2 ≤ q`, then at least one term is bounded by `((1 / 2) ^ (k + 1) * x0_norm) ^ 2`. -/
theorem exists_mem_Ico_le_of_sum_le {a : ℕ → ℝ} {q k : ℕ} {S_hat x0_norm : ℝ}
    (hq : 0 < q) (hSq : 4 * S_hat ^ 2 ≤ (q : ℝ))
    (hsum : ∑ k' ∈ Finset.Ico (q * k) (q * k + q), a k' ≤
      (S_hat * (1 / 2 : ℝ) ^ k * x0_norm) ^ 2) :
    ∃ k_star ∈ Finset.Ico (q * k) (q * k + q),
      a k_star ≤ ((1 / 2 : ℝ) ^ (k + 1) * x0_norm) ^ 2 := by
  by_contra! hall
  have hne : (Finset.Ico (q * k) (q * k + q)).Nonempty :=
    Finset.nonempty_Ico.mpr (by omega)
  have hlt := Finset.sum_lt_sum_of_nonempty hne hall
  have hcard : (Finset.Ico (q * k) (q * k + q)).card = q := by
    rw [Nat.card_Ico]; omega
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hlt
  have hbound :
      (S_hat * (1 / 2 : ℝ) ^ k * x0_norm) ^ 2 ≤
        (q : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * x0_norm) ^ 2 := by
    have hid :
        (S_hat * (1 / 2 : ℝ) ^ k * x0_norm) ^ 2 =
          (4 * S_hat ^ 2) * ((1 / 2 : ℝ) ^ (k + 1) * x0_norm) ^ 2 := by
      rw [pow_succ]; ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
  linarith

private lemma l2SubvecNorm_distTopSet_eq_zero {s : ℕ} {n m : Fin s → ℕ}
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {mu M_Q : ℝ} (hmu : 0 < mu) (hMQ : 0 < M_Q)
    (hf : ∀ i : Fin s, f i 0 0 = 0)
    (hU : ∀ i : Fin s, (0 : Fin (m i) → ℝ) ∈ U i)
    (hQ_psd : Q.PosSemidef)
    (hQ_low : ∀ x, mu * (aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x) ^ 2 ≤ stateCost Q x)
    (hQ_op : ∀ x,
      aggNorm (fun i ↦ euclideanSubsysNorm (n i)) ((flatEquiv n).symm (Q *ᵥ flatEquiv n x)) ≤
        M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x)
    (hR_psd : ∀ k : Fin s, (R k).PosSemidef)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ} {i_star : Fin s}
    (hx₀_supp : ∀ i : Fin s, i ≠ i_star → x₀ i = 0)
    {x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ} {u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hopt : IsOptimalProcess f U Q R x₀ x_star u_star)
    (htraj_fin : trajCost Q R x_star u_star ≠ ⊤)
    (hl2_fin : l2AggENNormSq (fun i ↦ euclideanSubsysNorm (n i)) x_star ≠ ⊤) :
    l2SubvecNorm (fun i ↦ euclideanSubsysNorm (n i)) (distTopSet Q i_star) x_star = 0 := by
  let normX := fun i : Fin s ↦ euclideanSubsysNorm (n i)
  have hconn_top : ∀ j : Fin s, graphDistToSet Q j (distTopSet Q i_star) = 1 →
      j ∈ (∅ : Finset (Fin s)) := by
    intro j hj1
    obtain ⟨hj_not_top, u, hu_top, hadj⟩ :=
      (graphDistToSet_eq_one_iff Q j (distTopSet Q i_star)).mp hj1
    rw [mem_distTopSet] at hj_not_top hu_top
    have hju : graphDist Q u j = 1 := by
      rw [graphDist_comm, graphDist_eq_one_iff]; exact hadj
    have htri : (⊤ : ℕ∞) ≤ 1 + graphDist Q j i_star := by
      calc
        (⊤ : ℕ∞) = graphDist Q u i_star := hu_top.symm
        _ ≤ graphDist Q u j + graphDist Q j i_star := graphDist_triangle Q u j i_star
        _ = 1 + graphDist Q j i_star := by rw [hju]
    generalize hd : graphDist Q j i_star = d at hj_not_top htri
    induction d using ENat.recTopCoe with
    | top => exact absurd rfl hj_not_top
    | coe d' =>
      have : ((1 + d' : ℕ) : ℕ∞) < ⊤ := ENat.natCast_lt_top (1 + d')
      exact absurd (lt_of_le_of_lt htri this) (lt_irrefl _)
  have hred := isReducedOptimalProcess_of_isOptimalProcess hMQ.le hQ_psd hQ_op hR_psd
    (Finset.disjoint_empty_right _) hconn_top hopt htraj_fin hl2_fin
  have hx₀_top : ∀ i ∈ distTopSet Q i_star, x₀ i = 0 := by
    intro i hi
    rw [mem_distTopSet] at hi
    refine hx₀_supp i fun h_eq ↦ ?_
    subst h_eq; simp at hi
  have hle := (l2SubvecNorm_le_of_isReducedOptimalProcess hmu hMQ
    (fun i _ ↦ hf i) (fun i _ ↦ hU i) hQ_low hQ_op (fun k _ ↦ hR_psd k) hx₀_top
    (fun _ hj ↦ absurd hj (Finset.notMem_empty _)) (by simp) hred).2
  rw [l2SubvecNorm_empty, mul_zero] at hle
  exact le_antisymm hle (l2SubvecNorm_nonneg normX _ _)

private lemma l2SubvecNorm_sq_union {s : ℕ} {d : Fin s → ℕ}
    (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ))
    {A B : Finset (Fin s)} (hAB : Disjoint A B)
    {x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ}
    (hmeas : ∀ i ∈ A ∪ B, MeasureTheory.AEStronglyMeasurable (fun t ↦ x t i)
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hfin : l2SubvecENNormSq normF (A ∪ B) x ≠ ⊤) :
    (l2SubvecNorm normF (A ∪ B) x) ^ 2 =
      (l2SubvecNorm normF A x) ^ 2 + (l2SubvecNorm normF B x) ^ 2 := by
  let S : Finset Bool := {true, false}
  let g : Bool → Finset (Fin s) := fun b ↦ if b then A else B
  have hbi : S.biUnion g = A ∪ B := by ext i; simp [S, g]
  have hdisj : (S : Set Bool).PairwiseDisjoint g := by
    intro b₁ _ b₂ _ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact hAB.symm
    · exact hAB
    · exact absurd rfl hne
  have h := l2SubvecNorm_sq_biUnion normF hdisj
    (by simpa [hbi] using hmeas) (by simpa [hbi] using hfin)
  rw [hbi] at h
  simpa [S, g, add_comm] using h

/-- Inductive block-step decay `\eqref{eq:vk}`: for every $k \in \mathbb{N}$,
$\|x^\star_{V_{qk}}\|_{L_2} \le \widehat{S} (1/2)^k |x_{0, i^*}|$. -/
theorem l2SubvecNorm_distGeSet_block_le {s : ℕ} {n m : Fin s → ℕ}
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)} {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {C sigma mu M_Q M_R : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 < M_Q) (hMR : 0 < M_R)
    (hf : ∀ i : Fin s, f i 0 0 = 0)
    (hU : ∀ i : Fin s, (0 : Fin (m i) → ℝ) ∈ U i)
    (hQ_psd : Q.PosSemidef)
    (hQ_low : ∀ x, mu * (aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x) ^ 2 ≤ stateCost Q x)
    (hQ_op : ∀ x,
      aggNorm (fun i ↦ euclideanSubsysNorm (n i)) ((flatEquiv n).symm (Q *ᵥ flatEquiv n x)) ≤
        M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x)
    (hR_psd : ∀ k : Fin s, (R k).PosSemidef)
    (hR_op : ∀ u,
      aggNorm (fun k ↦ euclideanSubsysNorm (m k))
          ((flatEquiv m).symm (Matrix.blockDiagonal' R *ᵥ flatEquiv m u)) ≤
        M_R * aggNorm (fun k ↦ euclideanSubsysNorm (m k)) u)
    (hctrl : IsAsymptoticallyControllable f Ω U
      (fun i ↦ euclideanSubsysNorm (n i)) (fun k ↦ euclideanSubsysNorm (m k)) C sigma)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ} (hx₀ : x₀ ∈ Ω)
    {i_star : Fin s} (hx₀_supp : ∀ i : Fin s, i ≠ i_star → x₀ i = 0)
    {x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ} {u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hopt : IsOptimalProcess f U Q R x₀ x_star u_star) (k : ℕ) :
    l2SubvecNorm (fun i ↦ euclideanSubsysNorm (n i))
        (distGeSet Q i_star (sensitivityBlockStep C sigma mu M_Q M_R * k)) x_star ≤
      halfSensitivityScale C sigma mu M_Q M_R * (1 / 2 : ℝ) ^ k *
        euclideanSubsysNorm (n i_star) (x₀ i_star) := by
  set normX := fun i : Fin s ↦ euclideanSubsysNorm (n i)
  set S_hat := halfSensitivityScale C sigma mu M_Q M_R
  set q := sensitivityBlockStep C sigma mu M_Q M_R
  obtain ⟨htraj_fin, hl2_fin, hinit_bound⟩ :=
    l2AggNorm_le_of_single_perturbation_euclidean hC.le hsigma hmu hMQ.le hMR.le
      hQ_low hQ_op hR_psd hR_op hctrl hx₀ hx₀_supp hopt
  have hS_hat_pos := halfSensitivityScale_pos hC hsigma hmu hMQ hMR
  have hq_pos : 0 < q :=
    lt_of_lt_of_le Nat.zero_lt_one (one_le_sensitivityBlockStep hC hsigma hmu hMQ hMR)
  have hSq := four_mul_halfSensitivityScale_sq_le_sensitivityBlockStep hC hsigma hmu hMQ hMR
  have hx0_nonneg : 0 ≤ normX i_star (x₀ i_star) := apply_nonneg _ _
  have htop_zero := l2SubvecNorm_distTopSet_eq_zero hmu hMQ hf hU hQ_psd hQ_low hQ_op
    hR_psd hx₀_supp hopt htraj_fin hl2_fin
  have hx_meas : ∀ i : Fin s, MeasureTheory.AEStronglyMeasurable (fun t ↦ x_star t i)
      (MeasureTheory.volume.restrict (Set.Ici 0)) :=
    fun i ↦ (hopt.2.1 i).aestronglyMeasurable
  induction k with
  | zero =>
    simp only [Nat.mul_zero, distGeSet_zero, pow_zero, mul_one, ← l2AggNorm_eq_subvecNorm_univ]
    exact hinit_bound.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0_nonneg)
  | succ k ih =>
    let F := (Finset.range (s + 1)).filter (fun k' ↦ q * k ≤ k')
    have hdisj_top : Disjoint (distTopSet Q i_star) (F.biUnion (distEqSet Q i_star)) := by
      refine Finset.disjoint_left.mpr fun i hi_top hi_bi ↦ ?_
      rw [mem_distTopSet] at hi_top
      obtain ⟨k', _, hi_eq⟩ := Finset.mem_biUnion.mp hi_bi
      rw [mem_distEqSet, hi_top] at hi_eq
      exact absurd hi_eq (ENat.top_ne_natCast k')
    have hsum_tail :
        (∑ k' ∈ F, (l2SubvecNorm normX (distEqSet Q i_star k') x_star) ^ 2) =
          (l2SubvecNorm normX (distGeSet Q i_star (q * k)) x_star) ^ 2 := by
      have h_pair : (F : Set ℕ).PairwiseDisjoint (distEqSet Q i_star) :=
        (pairwiseDisjoint_distEqSet Q i_star).subset (Set.subset_univ _)
      have h_bi :
          (l2SubvecNorm normX (F.biUnion (distEqSet Q i_star)) x_star) ^ 2 =
            ∑ k' ∈ F, (l2SubvecNorm normX (distEqSet Q i_star k') x_star) ^ 2 :=
        l2SubvecNorm_sq_biUnion normX h_pair (fun i _ ↦ hx_meas i)
          (l2SubvecENNormSq_ne_top_of_subset normX (Finset.subset_univ _) hl2_fin)
      have h_union :
          (l2SubvecNorm normX (distGeSet Q i_star (q * k)) x_star) ^ 2 =
            (l2SubvecNorm normX (distTopSet Q i_star) x_star) ^ 2 +
              (l2SubvecNorm normX (F.biUnion (distEqSet Q i_star)) x_star) ^ 2 := by
        rw [distGeSet_eq_distTopSet_union_biUnion_distEqSet]
        exact l2SubvecNorm_sq_union normX hdisj_top (fun i _ ↦ hx_meas i)
          (l2SubvecENNormSq_ne_top_of_subset normX (Finset.subset_univ _) hl2_fin)
      rw [h_union, htop_zero, h_bi]; ring
    have hsum_Ico :
        (∑ k' ∈ Finset.Ico (q * k) (q * k + q),
          (l2SubvecNorm normX (distEqSet Q i_star k') x_star) ^ 2) ≤
            (S_hat * (1 / 2 : ℝ) ^ k * normX i_star (x₀ i_star)) ^ 2 := by
      have h_inter_eq :
          (∑ k' ∈ Finset.Ico (q * k) (q * k + q),
            (l2SubvecNorm normX (distEqSet Q i_star k') x_star) ^ 2) =
          ∑ k' ∈ Finset.Ico (q * k) (q * k + q) ∩ F,
            (l2SubvecNorm normX (distEqSet Q i_star k') x_star) ^ 2 := by
        rw [← Finset.sum_subset Finset.inter_subset_left]
        intro k' hk'_ico hk'_not_inter
        have hk'_not_F : k' ∉ F := fun hF ↦
          hk'_not_inter (Finset.mem_inter.mpr ⟨hk'_ico, hF⟩)
        have hge_qk : q * k ≤ k' := (Finset.mem_Ico.mp hk'_ico).1
        have hs_le : s ≤ k' := by
          simp only [F, Finset.mem_filter, Finset.mem_range, not_and] at hk'_not_F
          by_contra hlt
          exact absurd (Nat.lt_succ_of_lt (not_le.mp hlt)) (fun hr ↦ hk'_not_F hr hge_qk)
        rw [distEqSet_eq_empty_of_le Q i_star hs_le, l2SubvecNorm_empty]; norm_num
      calc
        (∑ k' ∈ Finset.Ico (q * k) (q * k + q),
            (l2SubvecNorm normX (distEqSet Q i_star k') x_star) ^ 2)
          = ∑ k' ∈ Finset.Ico (q * k) (q * k + q) ∩ F,
              (l2SubvecNorm normX (distEqSet Q i_star k') x_star) ^ 2 := h_inter_eq
        _ ≤ ∑ k' ∈ F, (l2SubvecNorm normX (distEqSet Q i_star k') x_star) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ ↦ sq_nonneg _)
        _ = (l2SubvecNorm normX (distGeSet Q i_star (q * k)) x_star) ^ 2 := hsum_tail
        _ ≤ (S_hat * (1 / 2 : ℝ) ^ k * normX i_star (x₀ i_star)) ^ 2 :=
            pow_le_pow_left₀ (l2SubvecNorm_nonneg normX _ _) ih 2
    obtain ⟨k_star, hk_star_mem, hk_star_sq⟩ :=
      exists_mem_Ico_le_of_sum_le hq_pos hSq hsum_Ico
    have hk_star_norm :
        l2SubvecNorm normX (distEqSet Q i_star k_star) x_star ≤
          (1 / 2 : ℝ) ^ (k + 1) * normX i_star (x₀ i_star) := by
      have hrhs_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) * normX i_star (x₀ i_star) := by positivity
      nlinarith [l2SubvecNorm_nonneg normX (distEqSet Q i_star k_star) x_star]
    have hred := isReducedOptimalProcess_of_isOptimalProcess hMQ.le hQ_psd hQ_op hR_psd
      (disjoint_distGeSet_succ_distEqSet Q i_star k_star)
      (mem_distEqSet_of_graphDistToSet_distGeSet_succ_eq_one Q i_star k_star)
      hopt htraj_fin hl2_fin
    have hx₀_ge : ∀ i ∈ distGeSet Q i_star (k_star + 1), x₀ i = 0 := by
      intro i hi
      rw [mem_distGeSet] at hi
      refine hx₀_supp i fun h_eq ↦ ?_
      subst h_eq; simp at hi
    have hprop := (l2SubvecNorm_le_of_isReducedOptimalProcess hmu hMQ
      (fun i _ ↦ hf i) (fun i _ ↦ hU i) hQ_low hQ_op (fun k _ ↦ hR_psd k) hx₀_ge
      (fun i _ ↦ hx_meas i)
      (l2SubvecENNormSq_ne_top_of_subset normX (Finset.subset_univ _) hl2_fin) hred).2
    have hstep_le : k_star + 1 ≤ q * (k + 1) := by
      have hlt := (Finset.mem_Ico.mp hk_star_mem).2
      rw [Nat.mul_add, mul_one]; omega
    calc
      l2SubvecNorm normX (distGeSet Q i_star (q * (k + 1))) x_star
        ≤ l2SubvecNorm normX (distGeSet Q i_star (k_star + 1)) x_star :=
          l2SubvecNorm_mono normX (distGeSet_antitone Q i_star hstep_le)
            (l2SubvecENNormSq_ne_top_of_subset normX (Finset.subset_univ _) hl2_fin)
      _ ≤ propDecayConst mu M_Q *
            l2SubvecNorm normX (distEqSet Q i_star k_star) x_star := hprop
      _ ≤ propDecayConst mu M_Q *
            ((1 / 2 : ℝ) ^ (k + 1) * normX i_star (x₀ i_star)) :=
          mul_le_mul_of_nonneg_left hk_star_norm (propDecayConst_pos hmu hMQ).le
      _ ≤ S_hat * (1 / 2 : ℝ) ^ (k + 1) * normX i_star (x₀ i_star) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1))) hx0_nonneg

end BlockInduction

/-! ### 4. Main Exponential Spatial Decay Theorem and Singleton Corollary -/

section MainTheorem

/-- **Exponential spatial decay of sensitivity of the zero solution (`\label{thm:main}`,
`\eqref{eq:main_inequ}`)**: under asymptotic controllability with constants `C, σ > 0` and
quadratic cost bounds `μ, M_Q, M_R > 0`, a localized initial perturbation `x₀ ∈ Ω` supported at
subsystem `i_star` induces an optimal trajectory `x_star` with finite $L_2$-norm on every
subsystem subset `W` satisfying
`‖x_star_W‖_{L_2} ≤ S * ρ ^ d_G(i_star, W) * |x_{0, i_star}|`,
with constants `S` and `ρ ∈ (0, 1)` independent of the state-space dimensions
(`\label{rem:dimension_independent}`). -/
theorem decaying_sensitivity_zero_solution {s : ℕ} {n m : Fin s → ℕ}
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)} {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {C sigma mu M_Q M_R : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 < M_Q) (hMR : 0 < M_R)
    (hf : ∀ i : Fin s, f i 0 0 = 0)
    (hU : ∀ i : Fin s, (0 : Fin (m i) → ℝ) ∈ U i)
    (hQ_psd : Q.PosSemidef)
    (hQ_low : ∀ x, mu * (aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x) ^ 2 ≤ stateCost Q x)
    (hQ_op : ∀ x,
      aggNorm (fun i ↦ euclideanSubsysNorm (n i)) ((flatEquiv n).symm (Q *ᵥ flatEquiv n x)) ≤
        M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x)
    (hR_psd : ∀ k : Fin s, (R k).PosSemidef)
    (hR_op : ∀ u,
      aggNorm (fun k ↦ euclideanSubsysNorm (m k))
          ((flatEquiv m).symm (Matrix.blockDiagonal' R *ᵥ flatEquiv m u)) ≤
        M_R * aggNorm (fun k ↦ euclideanSubsysNorm (m k)) u)
    (hctrl : IsAsymptoticallyControllable f Ω U
      (fun i ↦ euclideanSubsysNorm (n i)) (fun k ↦ euclideanSubsysNorm (m k)) C sigma)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ} (hx₀ : x₀ ∈ Ω)
    {i_star : Fin s} (hx₀_supp : ∀ i : Fin s, i ≠ i_star → x₀ i = 0)
    {x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ} {u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hopt : IsOptimalProcess f U Q R x₀ x_star u_star)
    (W : Finset (Fin s)) :
    l2SubvecENNormSq (fun i ↦ euclideanSubsysNorm (n i)) W x_star ≠ ⊤ ∧
      l2SubvecNorm (fun i ↦ euclideanSubsysNorm (n i)) W x_star ≤
        sensitivityScale C sigma mu M_Q M_R *
          enatPow (sensitivityRate C sigma mu M_Q M_R) (graphDistToSet Q i_star W) *
          euclideanSubsysNorm (n i_star) (x₀ i_star) := by
  set normX := fun i : Fin s ↦ euclideanSubsysNorm (n i)
  set S_hat := halfSensitivityScale C sigma mu M_Q M_R
  set S := sensitivityScale C sigma mu M_Q M_R
  set q := sensitivityBlockStep C sigma mu M_Q M_R
  set rho := sensitivityRate C sigma mu M_Q M_R
  obtain ⟨htraj_fin, hl2_fin, _⟩ :=
    l2AggNorm_le_of_single_perturbation_euclidean hC.le hsigma hmu hMQ.le hMR.le
      hQ_low hQ_op hR_psd hR_op hctrl hx₀ hx₀_supp hopt
  have hl2_W_fin : l2SubvecENNormSq normX W x_star ≠ ⊤ :=
    l2SubvecENNormSq_ne_top_of_subset normX (Finset.subset_univ W) hl2_fin
  refine ⟨hl2_W_fin, ?_⟩
  generalize hd : graphDistToSet Q i_star W = d
  induction d using ENat.recTopCoe with
  | top =>
    rw [enatPow_top, mul_zero, zero_mul]
    have hW_sub : W ⊆ distTopSet Q i_star := by
      intro j hj
      rw [mem_distTopSet, graphDist_comm]
      exact top_le_iff.mp (hd ▸ graphDistToSet_le_of_mem Q i_star hj)
    have htop_zero := l2SubvecNorm_distTopSet_eq_zero hmu hMQ hf hU hQ_psd hQ_low hQ_op
      hR_psd hx₀_supp hopt htraj_fin hl2_fin
    exact (l2SubvecNorm_mono normX hW_sub
      (l2SubvecENNormSq_ne_top_of_subset normX (Finset.subset_univ _) hl2_fin)).trans
      htop_zero.le
  | coe k =>
    rw [enatPow_coe]
    have hq_pos : 0 < q :=
      lt_of_lt_of_le Nat.zero_lt_one (one_le_sensitivityBlockStep hC hsigma hmu hMQ hMR)
    let m_blk := k / q
    let p := q * m_blk
    have hp_le_k : p ≤ k := Nat.mul_div_le k q
    have hk_sub_p_le : k - p ≤ q := le_of_lt (by
      have hmod : k % q < q := Nat.mod_lt k hq_pos
      have hdiv_mod : p + k % q = k := Nat.div_add_mod k q
      omega)
    have hW_sub : W ⊆ distGeSet Q i_star k :=
      subset_distGeSet_of_graphDistToSet (hd ▸ le_rfl)
    have hblk := l2SubvecNorm_distGeSet_block_le hC hsigma hmu hMQ hMR hf hU hQ_psd
      hQ_low hQ_op hR_psd hR_op hctrl hx₀ hx₀_supp hopt m_blk
    have hrho_pos : 0 < rho := sensitivityRate_pos C sigma mu M_Q M_R
    have hrho_lt_one : rho < 1 := sensitivityRate_lt_one hC hsigma hmu hMQ hMR
    have hrho_pow_q : rho ^ q = 1 / 2 :=
      sensitivityRate_pow_sensitivityBlockStep hC hsigma hmu hMQ hMR
    have hhalf_eq : (1 / 2 : ℝ) ^ m_blk = rho ^ p := by
      rw [← hrho_pow_q, ← pow_mul]
    have hrho_p_le : rho ^ p ≤ 2 * rho ^ k := by
      have h1 : (1 / 2 : ℝ) ≤ rho ^ (k - p) := by
        rw [← hrho_pow_q]
        exact pow_le_pow_of_le_one hrho_pos.le hrho_lt_one.le hk_sub_p_le
      have h2 : rho ^ p * (1 / 2 : ℝ) ≤ rho ^ p * rho ^ (k - p) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hrho_pos.le p)
      rw [← pow_add, Nat.add_sub_of_le hp_le_k] at h2
      linarith
    have hS_hat_pos := halfSensitivityScale_pos hC hsigma hmu hMQ hMR
    have hx0_nonneg : 0 ≤ normX i_star (x₀ i_star) := apply_nonneg _ _
    calc
      l2SubvecNorm normX W x_star
        ≤ l2SubvecNorm normX (distGeSet Q i_star k) x_star :=
          l2SubvecNorm_mono normX hW_sub
            (l2SubvecENNormSq_ne_top_of_subset normX (Finset.subset_univ _) hl2_fin)
      _ ≤ l2SubvecNorm normX (distGeSet Q i_star p) x_star :=
          l2SubvecNorm_mono normX (distGeSet_antitone Q i_star hp_le_k)
            (l2SubvecENNormSq_ne_top_of_subset normX (Finset.subset_univ _) hl2_fin)
      _ ≤ S_hat * (1 / 2 : ℝ) ^ m_blk * normX i_star (x₀ i_star) := hblk
      _ = S_hat * rho ^ p * normX i_star (x₀ i_star) := by rw [hhalf_eq]
      _ ≤ S_hat * (2 * rho ^ k) * normX i_star (x₀ i_star) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrho_p_le hS_hat_pos.le) hx0_nonneg
      _ = S * rho ^ k * normX i_star (x₀ i_star) := by
          dsimp [S, S_hat]; rw [sensitivityScale_eq_two_mul_halfSensitivityScale]; ring

/-- **Singleton specialization (`\mathcal{W} = \{j\}`)**: for any target subsystem `j : Fin s`,
`x_star` has finite $L_2$-norm on `{j}` and satisfies
`‖x_star_j‖_{L_2} ≤ S * ρ ^ d_G(i_star, j) * |x_{0, i_star}|`. -/
theorem decaying_sensitivity_singleton {s : ℕ} {n m : Fin s → ℕ}
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)} {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {C sigma mu M_Q M_R : ℝ}
    (hC : 0 < C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 < M_Q) (hMR : 0 < M_R)
    (hf : ∀ i : Fin s, f i 0 0 = 0)
    (hU : ∀ i : Fin s, (0 : Fin (m i) → ℝ) ∈ U i)
    (hQ_psd : Q.PosSemidef)
    (hQ_low : ∀ x, mu * (aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x) ^ 2 ≤ stateCost Q x)
    (hQ_op : ∀ x,
      aggNorm (fun i ↦ euclideanSubsysNorm (n i)) ((flatEquiv n).symm (Q *ᵥ flatEquiv n x)) ≤
        M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x)
    (hR_psd : ∀ k : Fin s, (R k).PosSemidef)
    (hR_op : ∀ u,
      aggNorm (fun k ↦ euclideanSubsysNorm (m k))
          ((flatEquiv m).symm (Matrix.blockDiagonal' R *ᵥ flatEquiv m u)) ≤
        M_R * aggNorm (fun k ↦ euclideanSubsysNorm (m k)) u)
    (hctrl : IsAsymptoticallyControllable f Ω U
      (fun i ↦ euclideanSubsysNorm (n i)) (fun k ↦ euclideanSubsysNorm (m k)) C sigma)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ} (hx₀ : x₀ ∈ Ω)
    {i_star : Fin s} (hx₀_supp : ∀ i : Fin s, i ≠ i_star → x₀ i = 0)
    {x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ} {u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hopt : IsOptimalProcess f U Q R x₀ x_star u_star)
    (j : Fin s) :
    l2SubvecENNormSq (fun i ↦ euclideanSubsysNorm (n i)) {j} x_star ≠ ⊤ ∧
      l2SubvecNorm (fun i ↦ euclideanSubsysNorm (n i)) {j} x_star ≤
        sensitivityScale C sigma mu M_Q M_R *
          enatPow (sensitivityRate C sigma mu M_Q M_R) (graphDist Q i_star j) *
          euclideanSubsysNorm (n i_star) (x₀ i_star) := by
  have h := decaying_sensitivity_zero_solution hC hsigma hmu hMQ hMR hf hU hQ_psd
    hQ_low hQ_op hR_psd hR_op hctrl hx₀ hx₀_supp hopt {j}
  rwa [graphDistToSet_singleton] at h

end MainTheorem

end Papers.arxiv_2602_05020
